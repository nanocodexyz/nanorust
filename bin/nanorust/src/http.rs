use nanorust::remote::Object;
use nanorust::sha256::{BLOCK_BYTES, Sha256, digest};
use std::io::{self, BufRead, BufReader, IoSlice, Read, Write};
use std::net::{IpAddr, SocketAddr, TcpListener, TcpStream, ToSocketAddrs};
use std::os::unix::io::{AsRawFd, RawFd};
use std::os::unix::net::{UnixListener, UnixStream};
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Mutex, OnceLock};
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

pub const HEADER_BYTES_MAX: usize = 16 * 1024;
pub const HTTP_READ_BUF_BYTES: usize = 64 * 1024;
pub const HTTP_HEAD_BUF_BYTES_INITIAL: usize = 512;
pub const CONNECT_TIMEOUT: Duration = Duration::from_secs(2);
pub const IO_TIMEOUT: Duration = Duration::from_secs(60);
pub const REUSE_IDLE_MAX: Duration = Duration::from_secs(30);
pub const RESPONSE_BYTES_MAX: u64 = 1 << 31;
pub const UNIX_PREFIX: &str = "unix:";
pub const UNIX_PATH_BYTES_MAX: usize = 104;
pub const REMOTE_IDLE_CONNECTIONS_MAX: usize = 64;
pub const S3_IDLE_CONNECTIONS_MAX: usize = 64;
pub const S3_LIST_PAGES_MAX: usize = 64;
pub const LISTEN_BACKLOG_MAX: i32 = 2048;

#[cfg(target_os = "linux")]
unsafe extern "C" {
    fn listen(sockfd: i32, backlog: i32) -> i32;
}

pub enum Stream {
    Tcp(TcpStream),
    Unix(UnixStream),
}

impl Stream {
    pub fn set_timeouts(&self, read: Duration, write: Duration) -> io::Result<()> {
        match self {
            Stream::Tcp(stream) => {
                stream.set_read_timeout(Some(read))?;
                stream.set_write_timeout(Some(write))?;
                stream.set_nodelay(true)
            }
            Stream::Unix(stream) => {
                stream.set_read_timeout(Some(read))?;
                stream.set_write_timeout(Some(write))
            }
        }
    }

    pub fn raw_fd(&self) -> RawFd {
        match self {
            Stream::Tcp(stream) => stream.as_raw_fd(),
            Stream::Unix(stream) => stream.as_raw_fd(),
        }
    }
}

impl Read for Stream {
    fn read(&mut self, buffer: &mut [u8]) -> io::Result<usize> {
        match self {
            Stream::Tcp(stream) => stream.read(buffer),
            Stream::Unix(stream) => stream.read(buffer),
        }
    }
}

impl Write for Stream {
    fn write(&mut self, buffer: &[u8]) -> io::Result<usize> {
        match self {
            Stream::Tcp(stream) => stream.write(buffer),
            Stream::Unix(stream) => stream.write(buffer),
        }
    }

    fn write_vectored(&mut self, bufs: &[IoSlice<'_>]) -> io::Result<usize> {
        match self {
            Stream::Tcp(stream) => stream.write_vectored(bufs),
            Stream::Unix(stream) => stream.write_vectored(bufs),
        }
    }

    fn flush(&mut self) -> io::Result<()> {
        match self {
            Stream::Tcp(stream) => stream.flush(),
            Stream::Unix(stream) => stream.flush(),
        }
    }
}

pub fn write_all_vectored(stream: &mut impl Write, head: &[u8], body: &[u8]) -> io::Result<()> {
    if body.is_empty() {
        return stream.write_all(head);
    }
    if head.is_empty() {
        return stream.write_all(body);
    }
    let mut head_off = 0usize;
    let mut body_off = 0usize;
    while head_off < head.len() || body_off < body.len() {
        let written = if head_off < head.len() {
            let bufs = [IoSlice::new(&head[head_off..]), IoSlice::new(&body[body_off..])];
            stream.write_vectored(&bufs)
        } else {
            stream.write(&body[body_off..])
        };
        match written {
            Ok(0) => return Err(io::Error::new(io::ErrorKind::WriteZero, "failed to write whole buffer")),
            Ok(n) => {
                let head_left = head.len() - head_off;
                if n <= head_left {
                    head_off += n;
                } else {
                    head_off = head.len();
                    body_off += n - head_left;
                }
            }
            Err(error) if error.kind() == io::ErrorKind::Interrupted => continue,
            Err(error) => return Err(error),
        }
    }
    Ok(())
}

pub enum Listener {
    Tcp(TcpListener),
    Unix(UnixListener),
}

impl Listener {
    pub fn accept(&self) -> io::Result<Stream> {
        match self {
            Listener::Tcp(listener) => listener.accept().map(|(stream, _)| {
                let _ = stream.set_nodelay(true);
                Stream::Tcp(stream)
            }),
            Listener::Unix(listener) => listener.accept().map(|(stream, _)| Stream::Unix(stream)),
        }
    }

    pub fn display_addr(&self, fallback: &str) -> String {
        match self {
            Listener::Tcp(listener) => listener.local_addr().map_or_else(|_| fallback.to_string(), |addr| addr.to_string()),
            Listener::Unix(_) => fallback.to_string(),
        }
    }
}

pub struct Response {
    pub status: u16,
    pub body: Vec<u8>,
}

struct Connection {
    reader: BufReader<Stream>,
    head_buf: Vec<u8>,
    line_scratch: Vec<u8>,
    idle_since: Instant,
}

impl Connection {
    fn new(stream: Stream) -> Self {
        Connection {
            reader: BufReader::with_capacity(HTTP_READ_BUF_BYTES, stream),
            head_buf: Vec::with_capacity(HTTP_HEAD_BUF_BYTES_INITIAL),
            line_scratch: Vec::with_capacity(HTTP_HEAD_BUF_BYTES_INITIAL),
            idle_since: Instant::now(),
        }
    }
}

pub struct Remote {
    pub host: String,
    pub port: u16,
    pub socket: Option<PathBuf>,
    pub token: Option<String>,
    token_source: Option<crate::config::TokenSource>,
    resolved: OnceLock<Vec<SocketAddr>>,
    pool: Mutex<Vec<Connection>>,
    pub requests: AtomicU64,
    pub connects: AtomicU64,
}

impl Remote {
    pub fn parse(url: &str, token_source: Option<crate::config::TokenSource>) -> Result<Remote, String> {
        let token = token_source.as_ref().and_then(crate::config::TokenSource::current);
        if let Some(path) = url.strip_prefix(UNIX_PREFIX) {
            if !path.starts_with('/') || path.len() > UNIX_PATH_BYTES_MAX {
                return Err(format!(
                    "{url}: a unix remote is unix:/absolute/path of at most {UNIX_PATH_BYTES_MAX} bytes"
                ));
            }
            return Ok(Remote {
                host: "localhost".to_string(),
                port: 0,
                socket: Some(PathBuf::from(path)),
                token,
                token_source,
                resolved: OnceLock::new(),
                pool: Mutex::new(Vec::new()),
                requests: AtomicU64::new(0),
                connects: AtomicU64::new(0),
            });
        }
        let rest = url
            .strip_prefix("http://")
            .ok_or_else(|| format!("{url}: only http:// remotes are supported"))?;
        let authority = rest.trim_end_matches('/');
        if authority.contains('/') {
            return Err(format!("{url}: a remote is http://host:port with no path"));
        }
        let (host, port) = match authority.rsplit_once(':') {
            Some((host, port)) => (host, port.parse::<u16>().map_err(|_| format!("{url}: bad port"))?),
            None => (authority, 80),
        };
        if host.is_empty() {
            return Err(format!("{url}: no host"));
        }
        Ok(Remote {
            host: host.to_string(),
            port,
            socket: None,
            token,
            token_source,
            resolved: OnceLock::new(),
            pool: Mutex::new(Vec::new()),
            requests: AtomicU64::new(0),
            connects: AtomicU64::new(0),
        })
    }

    fn bearer_token(&self) -> Option<String> {
        match &self.token_source {
            Some(source) => source.current(),
            None => self.token.clone(),
        }
    }

    fn resolve_addrs(&self) -> io::Result<Vec<SocketAddr>> {
        if let Some(cached) = self.resolved.get() {
            return Ok(cached.clone());
        }
        let addrs: Vec<SocketAddr> = if let Ok(ip) = self.host.parse::<IpAddr>() {
            vec![SocketAddr::new(ip, self.port)]
        } else {
            (self.host.as_str(), self.port).to_socket_addrs()?.collect()
        };
        if !addrs.is_empty() {
            let _ = self.resolved.set(addrs.clone());
        }
        Ok(addrs)
    }

    fn connect(&self) -> io::Result<Stream> {
        if let Some(path) = &self.socket {
            let stream = Stream::Unix(UnixStream::connect(path)?);
            stream.set_timeouts(IO_TIMEOUT, IO_TIMEOUT)?;
            self.connects.fetch_add(1, Ordering::Relaxed);
            return Ok(stream);
        }
        let mut last = io::Error::new(io::ErrorKind::NotFound, "no address");
        for address in self.resolve_addrs()? {
            match TcpStream::connect_timeout(&address, CONNECT_TIMEOUT) {
                Ok(stream) => {
                    let stream = Stream::Tcp(stream);
                    stream.set_timeouts(IO_TIMEOUT, IO_TIMEOUT)?;
                    self.connects.fetch_add(1, Ordering::Relaxed);
                    return Ok(stream);
                }
                Err(error) => last = error,
            }
        }
        Err(last)
    }

    fn take_pooled(&self) -> Option<Connection> {
        let mut pool = self.pool.lock().unwrap_or_else(|poisoned| poisoned.into_inner());
        while let Some(conn) = pool.pop() {
            if conn.idle_since.elapsed() < REUSE_IDLE_MAX {
                return Some(conn);
            }
        }
        None
    }

    fn put_pooled(&self, mut conn: Connection) {
        conn.idle_since = Instant::now();
        let mut pool = self.pool.lock().unwrap_or_else(|poisoned| poisoned.into_inner());
        if pool.len() < REMOTE_IDLE_CONNECTIONS_MAX {
            pool.push(conn);
        }
    }

    pub fn request(&self, method: &str, path: &str, body: &[u8]) -> io::Result<Response> {
        self.requests.fetch_add(1, Ordering::Relaxed);
        if let Some(mut conn) = self.take_pooled()
            && let Ok((response, keep)) = self.exchange(&mut conn, method, path, body)
        {
            if keep {
                self.put_pooled(conn);
            }
            return Ok(response);
        }
        let mut conn = Connection::new(self.connect()?);
        let (response, keep) = self.exchange(&mut conn, method, path, body)?;
        if keep {
            self.put_pooled(conn);
        }
        Ok(response)
    }

    fn exchange(&self, conn: &mut Connection, method: &str, path: &str, body: &[u8]) -> io::Result<(Response, bool)> {
        conn.head_buf.clear();
        let _ = write!(
            conn.head_buf,
            "{method} {path} HTTP/1.1\r\nHost: {}:{}\r\nContent-Length: {}\r\n",
            self.host,
            self.port,
            body.len()
        );
        if let Some(token) = self.bearer_token() {
            let _ = write!(conn.head_buf, "Authorization: Bearer {token}\r\n");
        }
        conn.head_buf.extend_from_slice(b"\r\n");
        let stream = conn.reader.get_mut();
        write_all_vectored(stream, &conn.head_buf, body)?;
        stream.flush()?;
        read_response_with(&mut conn.reader, method, &mut conn.line_scratch)
    }
}

fn invalid(what: &str) -> io::Error {
    io::Error::new(io::ErrorKind::InvalidData, format!("bad HTTP {what}"))
}

fn read_line_into(reader: &mut impl BufRead, total: &mut usize, line: &mut Vec<u8>) -> io::Result<()> {
    line.clear();
    reader
        .by_ref()
        .take((HEADER_BYTES_MAX - *total) as u64 + 1)
        .read_until(b'\n', line)?;
    *total += line.len();
    if line.is_empty() {
        return Err(io::Error::new(io::ErrorKind::UnexpectedEof, "connection closed"));
    }
    if *total > HEADER_BYTES_MAX || !line.ends_with(b"\n") {
        return Err(invalid("header"));
    }
    while matches!(line.last(), Some(b'\r' | b'\n')) {
        line.pop();
    }
    Ok(())
}

struct Head {
    status: u16,
    length: Option<u64>,
    chunked: bool,
    close: bool,
}

fn read_head_with(reader: &mut impl BufRead, response: bool, scratch: &mut Vec<u8>) -> io::Result<Head> {
    let mut total = 0usize;
    read_line_into(reader, &mut total, scratch)?;
    let status = if response {
        let first = std::str::from_utf8(scratch).map_err(|_| invalid("header"))?;
        first
            .split(' ')
            .nth(1)
            .and_then(|code| code.parse::<u16>().ok())
            .ok_or_else(|| invalid("status"))?
    } else {
        0
    };
    let mut length = None;
    let mut chunked = false;
    let mut close = false;
    loop {
        read_line_into(reader, &mut total, scratch)?;
        if scratch.is_empty() {
            break;
        }
        let line = std::str::from_utf8(scratch).map_err(|_| invalid("header"))?;
        if let Some((name, value)) = line.split_once(':') {
            if name.eq_ignore_ascii_case("content-length") {
                length = Some(value.trim().parse::<u64>().map_err(|_| invalid("length"))?);
            } else if name.eq_ignore_ascii_case("transfer-encoding") {
                chunked = contains_ascii_case_insensitive(value.as_bytes(), b"chunked");
            } else if name.eq_ignore_ascii_case("connection") {
                close = value.trim().eq_ignore_ascii_case("close");
            }
        }
    }
    Ok(Head {
        status,
        length,
        chunked,
        close,
    })
}

fn contains_ascii_case_insensitive(haystack: &[u8], needle: &[u8]) -> bool {
    if needle.is_empty() || haystack.len() < needle.len() {
        return needle.is_empty();
    }
    haystack.windows(needle.len()).any(|window| window.eq_ignore_ascii_case(needle))
}

fn read_chunked_body_with(reader: &mut impl BufRead, out: &mut Vec<u8>, scratch: &mut Vec<u8>) -> io::Result<()> {
    let mut total_bytes = 0u64;
    loop {
        let mut line_total = 0usize;
        read_line_into(reader, &mut line_total, scratch)?;
        let line = std::str::from_utf8(scratch).map_err(|_| invalid("chunk size"))?;
        let size_hex = line.split(';').next().unwrap_or("").trim();
        let chunk_len = u64::from_str_radix(size_hex, 16).map_err(|_| invalid("chunk size"))?;
        if chunk_len == 0 {
            loop {
                let mut trailer_total = 0usize;
                read_line_into(reader, &mut trailer_total, scratch)?;
                if scratch.is_empty() {
                    break;
                }
            }
            return Ok(());
        }
        total_bytes = total_bytes.saturating_add(chunk_len);
        if total_bytes > RESPONSE_BYTES_MAX {
            return Err(invalid("chunk length"));
        }
        let len = usize::try_from(chunk_len).map_err(|_| invalid("chunk length"))?;
        let start = out.len();
        out.resize(start + len, 0);
        reader.read_exact(&mut out[start..start + len])?;
        let mut crlf = [0u8; 2];
        reader.read_exact(&mut crlf)?;
        if crlf != *b"\r\n" {
            return Err(invalid("chunk trailer"));
        }
    }
}

fn read_response_with(reader: &mut impl BufRead, method: &str, scratch: &mut Vec<u8>) -> io::Result<(Response, bool)> {
    let head = read_head_with(reader, true, scratch)?;
    let mut body = Vec::new();
    let mut keep = !head.close;
    if method != "HEAD" && head.status != 204 && head.status != 304 {
        if head.chunked {
            read_chunked_body_with(reader, &mut body, scratch)?;
        } else {
            match head.length {
                Some(length) => {
                    if length > RESPONSE_BYTES_MAX {
                        return Err(invalid("length"));
                    }
                    body.resize(usize::try_from(length).map_err(|_| invalid("length"))?, 0);
                    reader.read_exact(&mut body)?;
                }
                None => {
                    reader.by_ref().take(RESPONSE_BYTES_MAX).read_to_end(&mut body)?;
                    keep = false;
                }
            }
        }
    }
    Ok((Response { status: head.status, body }, keep))
}

pub struct RequestBuffers {
    pub method: String,
    pub path: String,
    token_buf: String,
    has_token: bool,
    pub close: bool,
    pub body: Vec<u8>,
    pub line_scratch: Vec<u8>,
}

impl RequestBuffers {
    pub fn with_capacity(body_bytes: usize) -> Self {
        RequestBuffers {
            method: String::with_capacity(8),
            path: String::with_capacity(256),
            token_buf: String::with_capacity(128),
            has_token: false,
            close: false,
            body: Vec::with_capacity(body_bytes),
            line_scratch: Vec::with_capacity(512),
        }
    }

    pub fn token(&self) -> Option<&str> {
        self.has_token.then_some(self.token_buf.as_str())
    }

    pub fn trim_to(&mut self, retain_bytes_max: usize) {
        self.body.clear();
        if self.body.capacity() > retain_bytes_max {
            self.body.shrink_to(retain_bytes_max);
        }
        self.line_scratch.clear();
        if self.line_scratch.capacity() > HEADER_BYTES_MAX {
            self.line_scratch.shrink_to(HEADER_BYTES_MAX);
        }
        self.token_buf.clear();
        self.has_token = false;
    }
}

pub fn read_request_into(reader: &mut impl BufRead, body_max: u64, req: &mut RequestBuffers) -> io::Result<()> {
    req.method.clear();
    req.path.clear();
    req.token_buf.clear();
    req.has_token = false;
    req.body.clear();
    let mut total = 0usize;
    read_line_into(reader, &mut total, &mut req.line_scratch)?;
    {
        let first = std::str::from_utf8(&req.line_scratch).map_err(|_| invalid("request line"))?;
        let mut parts = first.split(' ');
        let (Some(method), Some(path), version) = (parts.next(), parts.next(), parts.next()) else {
            return Err(invalid("request line"));
        };
        req.method.push_str(method);
        req.path.push_str(path);
        req.close = version != Some("HTTP/1.1");
    }
    let mut length = 0u64;
    loop {
        read_line_into(reader, &mut total, &mut req.line_scratch)?;
        if req.line_scratch.is_empty() {
            break;
        }
        let line = std::str::from_utf8(&req.line_scratch).map_err(|_| invalid("header"))?;
        let Some((name, value)) = line.split_once(':') else { continue };
        if name.eq_ignore_ascii_case("content-length") {
            length = value.trim().parse::<u64>().map_err(|_| invalid("length"))?;
        } else if name.eq_ignore_ascii_case("authorization") {
            req.token_buf.clear();
            if let Some(tok) = value.trim().strip_prefix("Bearer ") {
                req.token_buf.push_str(tok);
                req.has_token = true;
            } else {
                req.has_token = false;
            }
        } else if name.eq_ignore_ascii_case("connection") {
            req.close = value.trim().eq_ignore_ascii_case("close");
        }
    }
    if length > body_max {
        return Err(invalid("body length"));
    }
    let len = usize::try_from(length).map_err(|_| invalid("length"))?;
    req.body.resize(len, 0);
    if len > 0 {
        reader.read_exact(&mut req.body)?;
    }
    Ok(())
}

fn status_reason(status: u16) -> &'static str {
    match status {
        200 => "OK",
        201 => "Created",
        400 => "Bad Request",
        401 => "Unauthorized",
        403 => "Forbidden",
        404 => "Not Found",
        405 => "Method Not Allowed",
        409 => "Conflict",
        410 => "Gone",
        503 => "Service Unavailable",
        _ => "Error",
    }
}

pub fn respond_into(
    stream: &mut impl Write,
    head_buf: &mut Vec<u8>,
    status: u16,
    content_type: Option<&str>,
    body: &[u8],
    keep: bool,
) -> io::Result<()> {
    head_buf.clear();
    let reason = status_reason(status);
    let _ = write!(
        head_buf,
        "HTTP/1.1 {status} {reason}\r\nContent-Length: {}\r\nConnection: {}\r\n",
        body.len(),
        if keep { "keep-alive" } else { "close" }
    );
    if let Some(content_type) = content_type {
        let _ = write!(head_buf, "Content-Type: {content_type}\r\n");
    }
    head_buf.extend_from_slice(b"\r\n");
    write_all_vectored(stream, head_buf, body)?;
    stream.flush()
}

pub fn respond(stream: &mut impl Write, status: u16, body: &[u8], keep: bool) -> io::Result<()> {
    respond_with_content_type(stream, status, None, body, keep)
}

pub fn respond_with_content_type(
    stream: &mut impl Write,
    status: u16,
    content_type: Option<&str>,
    body: &[u8],
    keep: bool,
) -> io::Result<()> {
    let mut head_buf = Vec::with_capacity(256);
    respond_into(stream, &mut head_buf, status, content_type, body, keep)
}

pub fn bind(address: &str) -> io::Result<Listener> {
    let listener = match address.strip_prefix(UNIX_PREFIX) {
        Some(path) => UnixListener::bind(path).map(Listener::Unix)?,
        None => TcpListener::bind(address).map(Listener::Tcp)?,
    };
    #[cfg(target_os = "linux")]
    {
        let fd = match &listener {
            Listener::Tcp(tcp) => tcp.as_raw_fd(),
            Listener::Unix(unix) => unix.as_raw_fd(),
        };
        unsafe {
            let _ = listen(fd, LISTEN_BACKLOG_MAX);
        }
    }
    Ok(listener)
}

pub fn hmac_sha256(key: &[u8], data: &[u8]) -> [u8; 32] {
    let mut key_block = [0u8; BLOCK_BYTES];
    if key.len() > BLOCK_BYTES {
        let hashed = digest(key);
        key_block[..32].copy_from_slice(&hashed.0);
    } else {
        key_block[..key.len()].copy_from_slice(key);
    }
    let mut ipad = [0x36u8; BLOCK_BYTES];
    let mut opad = [0x5cu8; BLOCK_BYTES];
    for index in 0..BLOCK_BYTES {
        ipad[index] ^= key_block[index];
        opad[index] ^= key_block[index];
    }
    let mut inner = Sha256::new();
    inner.update(&ipad);
    inner.update(data);
    let inner_digest = inner.finish();
    let mut outer = Sha256::new();
    outer.update(&opad);
    outer.update(&inner_digest.0);
    outer.finish().0
}

fn hex_lower(bytes: &[u8]) -> String {
    const DIGITS: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::with_capacity(bytes.len() * 2);
    for &byte in bytes {
        out.push(DIGITS[usize::from(byte >> 4)] as char);
        out.push(DIGITS[usize::from(byte & 0x0f)] as char);
    }
    out
}

fn uri_encode(input: &str, encode_slash: bool) -> String {
    const HEX: &[u8; 16] = b"0123456789ABCDEF";
    let mut out = String::with_capacity(input.len());
    for byte in input.bytes() {
        let unreserved = byte.is_ascii_alphanumeric() || matches!(byte, b'-' | b'_' | b'.' | b'~') || (!encode_slash && byte == b'/');
        if unreserved {
            out.push(byte as char);
        } else {
            out.push('%');
            out.push(HEX[usize::from(byte >> 4)] as char);
            out.push(HEX[usize::from(byte & 0x0f)] as char);
        }
    }
    out
}

pub fn format_sigv4_timestamps(unix_secs: u64) -> (String, String) {
    let days = (unix_secs / 86_400) as i64;
    let rem = unix_secs % 86_400;
    let hour = rem / 3600;
    let minute = (rem % 3600) / 60;
    let second = rem % 60;
    let z = days + 719_468;
    let era = if z >= 0 { z } else { z - 146_096 } / 146_097;
    let doe = (z - era * 146_097) as u64;
    let yoe = (doe - doe / 1460 + doe / 36_524 - doe / 146_096) / 365;
    let y = (yoe as i64) + era * 400;
    let doy = doe - (365 * yoe + yoe / 4 - yoe / 100);
    let mp = (5 * doy + 2) / 153;
    let day = doy - (153 * mp + 2) / 5 + 1;
    let month = if mp < 10 { mp + 3 } else { mp - 9 };
    let year = if month <= 2 { y + 1 } else { y };
    let date_stamp = format!("{year:04}{month:02}{day:02}");
    let amz_date = format!("{date_stamp}T{hour:02}{minute:02}{second:02}Z");
    (amz_date, date_stamp)
}

#[allow(clippy::too_many_arguments)]
pub fn sigv4_authorization(
    method: &str,
    canonical_uri: &str,
    canonical_query: &str,
    host_header: &str,
    payload_hex: &str,
    amz_date: &str,
    date_stamp: &str,
    region: &str,
    access_key: &str,
    secret_key: &str,
) -> String {
    let canonical_headers = format!("host:{host_header}\nx-amz-content-sha256:{payload_hex}\nx-amz-date:{amz_date}\n");
    let signed_headers = "host;x-amz-content-sha256;x-amz-date";
    let canonical_request = format!("{method}\n{canonical_uri}\n{canonical_query}\n{canonical_headers}\n{signed_headers}\n{payload_hex}");
    let canonical_hash = digest(canonical_request.as_bytes()).hex();
    let credential_scope = format!("{date_stamp}/{region}/s3/aws4_request");
    let string_to_sign = format!("AWS4-HMAC-SHA256\n{amz_date}\n{credential_scope}\n{canonical_hash}");
    let mut secret_prefixed = Vec::with_capacity(4 + secret_key.len());
    secret_prefixed.extend_from_slice(b"AWS4");
    secret_prefixed.extend_from_slice(secret_key.as_bytes());
    let k_date = hmac_sha256(&secret_prefixed, date_stamp.as_bytes());
    let k_region = hmac_sha256(&k_date, region.as_bytes());
    let k_service = hmac_sha256(&k_region, b"s3");
    let k_signing = hmac_sha256(&k_service, b"aws4_request");
    let signature = hex_lower(&hmac_sha256(&k_signing, string_to_sign.as_bytes()));
    format!("AWS4-HMAC-SHA256 Credential={access_key}/{credential_scope}, SignedHeaders={signed_headers}, Signature={signature}")
}

#[derive(Clone, Debug)]
pub struct S3Config {
    pub endpoint: String,
    pub bucket: String,
    pub region: String,
    pub access_key: Option<String>,
    pub secret_key: Option<String>,
}

pub struct S3Client {
    host: String,
    port: u16,
    host_header: String,
    base_path: String,
    bucket: String,
    region: String,
    access_key: Option<String>,
    secret_key: Option<String>,
    resolved: OnceLock<Vec<SocketAddr>>,
    pool: Mutex<Vec<Connection>>,
    pub requests: AtomicU64,
    pub connects: AtomicU64,
}

pub fn s3_object_key(object: &Object) -> String {
    match object {
        Object::Blob(digest) => {
            let hex = digest.hex();
            format!("blobs/{}/{hex}", &hex[..2])
        }
        Object::Action(key) => {
            let hex = key.hex();
            format!("actions/{}/{hex}", &hex[..2])
        }
        Object::Manifest(pre_key, manifest) => {
            let pk = pre_key.hex();
            format!("manifests/{}/{pk}/{}", &pk[..2], manifest.hex())
        }
        Object::Manifests(pre_key) => s3_manifest_prefix(pre_key),
        Object::Incremental(lineage) => {
            let hex = lineage.hex();
            format!("incremental/{}/{hex}", &hex[..2])
        }
    }
}

pub fn s3_manifest_prefix(pre_key: &nanorust::sha256::Digest) -> String {
    let pk = pre_key.hex();
    format!("manifests/{}/{pk}/", &pk[..2])
}

impl S3Client {
    pub fn new(config: S3Config) -> Result<S3Client, String> {
        if config.bucket.is_empty() || config.bucket.contains('/') {
            return Err(format!("invalid S3 bucket {:?}", config.bucket));
        }
        let rest = config
            .endpoint
            .strip_prefix("http://")
            .ok_or_else(|| format!("{}: only http:// S3 endpoints are supported", config.endpoint))?;
        let (authority, path_part) = match rest.split_once('/') {
            Some((authority, path)) => (authority, path.trim_matches('/')),
            None => (rest, ""),
        };
        let (host, port) = match authority.rsplit_once(':') {
            Some((host, port)) => (host, port.parse::<u16>().map_err(|_| format!("{}: bad port", config.endpoint))?),
            None => (authority, 80),
        };
        if host.is_empty() {
            return Err(format!("{}: no host", config.endpoint));
        }
        let host_header = if port == 80 { host.to_string() } else { format!("{host}:{port}") };
        let base_path = if path_part.is_empty() {
            String::new()
        } else {
            format!("/{path_part}")
        };
        let region = if config.region.is_empty() {
            "us-east-1".to_string()
        } else {
            config.region
        };
        Ok(S3Client {
            host: host.to_string(),
            port,
            host_header,
            base_path,
            bucket: config.bucket,
            region,
            access_key: config.access_key.filter(|value| !value.is_empty()),
            secret_key: config.secret_key.filter(|value| !value.is_empty()),
            resolved: OnceLock::new(),
            pool: Mutex::new(Vec::new()),
            requests: AtomicU64::new(0),
            connects: AtomicU64::new(0),
        })
    }

    pub fn display_target(&self) -> String {
        format!("http://{}{}/{}", self.host_header, self.base_path, self.bucket)
    }

    fn resolve_addrs(&self) -> io::Result<Vec<SocketAddr>> {
        if let Some(cached) = self.resolved.get() {
            return Ok(cached.clone());
        }
        let addrs: Vec<SocketAddr> = if let Ok(ip) = self.host.parse::<IpAddr>() {
            vec![SocketAddr::new(ip, self.port)]
        } else {
            (self.host.as_str(), self.port).to_socket_addrs()?.collect()
        };
        if !addrs.is_empty() {
            let _ = self.resolved.set(addrs.clone());
        }
        Ok(addrs)
    }

    fn connect(&self) -> io::Result<Stream> {
        let mut last = io::Error::new(io::ErrorKind::NotFound, "no address");
        for address in self.resolve_addrs()? {
            match TcpStream::connect_timeout(&address, CONNECT_TIMEOUT) {
                Ok(stream) => {
                    let stream = Stream::Tcp(stream);
                    stream.set_timeouts(IO_TIMEOUT, IO_TIMEOUT)?;
                    self.connects.fetch_add(1, Ordering::Relaxed);
                    return Ok(stream);
                }
                Err(error) => last = error,
            }
        }
        Err(last)
    }

    fn take_pooled(&self) -> Option<Connection> {
        let mut pool = self.pool.lock().unwrap_or_else(|poisoned| poisoned.into_inner());
        while let Some(conn) = pool.pop() {
            if conn.idle_since.elapsed() < REUSE_IDLE_MAX {
                return Some(conn);
            }
        }
        None
    }

    fn put_pooled(&self, mut conn: Connection) {
        conn.idle_since = Instant::now();
        let mut pool = self.pool.lock().unwrap_or_else(|poisoned| poisoned.into_inner());
        if pool.len() < S3_IDLE_CONNECTIONS_MAX {
            pool.push(conn);
        }
    }

    fn exchange(
        &self,
        conn: &mut Connection,
        method: &str,
        canonical_uri: &str,
        canonical_query: &str,
        body: &[u8],
    ) -> io::Result<(Response, bool)> {
        let unix_secs = SystemTime::now().duration_since(UNIX_EPOCH).map_or(0, |elapsed| elapsed.as_secs());
        let (amz_date, date_stamp) = format_sigv4_timestamps(unix_secs);
        let payload_hex = digest(body).hex();
        conn.head_buf.clear();
        if canonical_query.is_empty() {
            let _ = write!(
                conn.head_buf,
                "{method} {canonical_uri} HTTP/1.1\r\nHost: {}\r\nContent-Length: {}\r\nx-amz-content-sha256: {payload_hex}\r\nx-amz-date: {amz_date}\r\n",
                self.host_header,
                body.len()
            );
        } else {
            let _ = write!(
                conn.head_buf,
                "{method} {canonical_uri}?{canonical_query} HTTP/1.1\r\nHost: {}\r\nContent-Length: {}\r\nx-amz-content-sha256: {payload_hex}\r\nx-amz-date: {amz_date}\r\n",
                self.host_header,
                body.len()
            );
        }
        if let (Some(access_key), Some(secret_key)) = (&self.access_key, &self.secret_key) {
            let auth = sigv4_authorization(
                method,
                canonical_uri,
                canonical_query,
                &self.host_header,
                &payload_hex,
                &amz_date,
                &date_stamp,
                &self.region,
                access_key,
                secret_key,
            );
            let _ = write!(conn.head_buf, "Authorization: {auth}\r\n");
        }
        conn.head_buf.extend_from_slice(b"\r\n");
        let stream = conn.reader.get_mut();
        write_all_vectored(stream, &conn.head_buf, body)?;
        stream.flush()?;
        read_response_with(&mut conn.reader, method, &mut conn.line_scratch)
    }

    fn request(&self, method: &str, canonical_uri: &str, canonical_query: &str, body: &[u8]) -> Result<Response, String> {
        self.requests.fetch_add(1, Ordering::Relaxed);
        if let Some(mut conn) = self.take_pooled()
            && let Ok((response, keep)) = self.exchange(&mut conn, method, canonical_uri, canonical_query, body)
        {
            if keep {
                self.put_pooled(conn);
            }
            return Ok(response);
        }
        let stream = self.connect().map_err(|error| format!("s3 connect: {error}"))?;
        let mut conn = Connection::new(stream);
        let (response, keep) = self
            .exchange(&mut conn, method, canonical_uri, canonical_query, body)
            .map_err(|error| format!("s3 {method} {canonical_uri}: {error}"))?;
        if keep {
            self.put_pooled(conn);
        }
        Ok(response)
    }

    fn object_uri(&self, key: &str) -> String {
        let encoded_bucket = uri_encode(&self.bucket, true);
        let encoded_key = uri_encode(key.trim_start_matches('/'), false);
        format!("{}/{encoded_bucket}/{encoded_key}", self.base_path)
    }

    fn bucket_uri(&self) -> String {
        let encoded_bucket = uri_encode(&self.bucket, true);
        format!("{}/{encoded_bucket}", self.base_path)
    }

    pub fn get_object(&self, key: &str) -> Result<Option<Vec<u8>>, String> {
        let response = self.request("GET", &self.object_uri(key), "", &[])?;
        match response.status {
            200 => Ok(Some(response.body)),
            404 => Ok(None),
            status => Err(format!("s3 GET {key} returned {status}")),
        }
    }

    pub fn put_object(&self, key: &str, bytes: &[u8]) -> Result<(), String> {
        let response = self.request("PUT", &self.object_uri(key), "", bytes)?;
        match response.status {
            200 | 201 | 204 => Ok(()),
            status => Err(format!("s3 PUT {key} returned {status}")),
        }
    }

    pub fn head_object(&self, key: &str) -> Result<bool, String> {
        let response = self.request("HEAD", &self.object_uri(key), "", &[])?;
        match response.status {
            200 => Ok(true),
            404 => Ok(false),
            status => Err(format!("s3 HEAD {key} returned {status}")),
        }
    }

    pub fn list_prefix(&self, prefix: &str) -> Result<Vec<String>, String> {
        let mut keys = Vec::new();
        let mut continuation: Option<String> = None;
        for _ in 0..S3_LIST_PAGES_MAX {
            let query = match &continuation {
                Some(token) => format!(
                    "continuation-token={}&list-type=2&prefix={}",
                    uri_encode(token, true),
                    uri_encode(prefix, true)
                ),
                None => format!("list-type=2&prefix={}", uri_encode(prefix, true)),
            };
            let response = self.request("GET", &self.bucket_uri(), &query, &[])?;
            match response.status {
                200 => {}
                404 => return Ok(keys),
                status => return Err(format!("s3 LIST {prefix} returned {status}")),
            }
            let xml = String::from_utf8_lossy(&response.body);
            extract_xml_tags(&xml, "Key", &mut keys);
            let mut next_tokens = Vec::new();
            extract_xml_tags(&xml, "NextContinuationToken", &mut next_tokens);
            let mut truncated = Vec::new();
            extract_xml_tags(&xml, "IsTruncated", &mut truncated);
            let is_truncated = truncated.first().is_some_and(|value| value == "true");
            if is_truncated && let Some(next) = next_tokens.into_iter().next() {
                continuation = Some(next);
            } else {
                break;
            }
        }
        keys.sort();
        keys.dedup();
        Ok(keys)
    }
}

fn xml_unescape(text: &str) -> String {
    text.replace("&amp;", "&")
        .replace("&lt;", "<")
        .replace("&gt;", ">")
        .replace("&quot;", "\"")
        .replace("&apos;", "'")
}

fn extract_xml_tags(xml: &str, tag: &str, out: &mut Vec<String>) {
    let open = format!("<{tag}>");
    let close = format!("</{tag}>");
    let mut rest = xml;
    while let Some(start) = rest.find(&open) {
        let after_open = &rest[start + open.len()..];
        let Some(end) = after_open.find(&close) else { break };
        out.push(xml_unescape(&after_open[..end]));
        rest = &after_open[end + close.len()..];
    }
}

pub const DOWN_BACKOFF: Duration = Duration::from_secs(60);
pub const REMOTE_ENDPOINTS_MAX: usize = 256;
pub const REMOTE_FILE: &str = "remote";

static SHARED_REMOTES: Mutex<std::collections::BTreeMap<(String, String), std::sync::Arc<Remote>>> =
    Mutex::new(std::collections::BTreeMap::new());

fn shared_remote(url: &str, token: Option<crate::config::TokenSource>) -> Result<std::sync::Arc<Remote>, String> {
    let key = (
        url.to_string(),
        token.as_ref().map(crate::config::TokenSource::set_key).unwrap_or_default(),
    );
    {
        let map = SHARED_REMOTES.lock().unwrap_or_else(|poisoned| poisoned.into_inner());
        if let Some(existing) = map.get(&key) {
            return Ok(existing.clone());
        }
    }
    let created = std::sync::Arc::new(Remote::parse(url, token)?);
    let mut map = SHARED_REMOTES.lock().unwrap_or_else(|poisoned| poisoned.into_inner());
    if let Some(existing) = map.get(&key) {
        return Ok(existing.clone());
    }
    if map.len() >= REMOTE_ENDPOINTS_MAX {
        map.clear();
    }
    map.insert(key, created.clone());
    Ok(created)
}

pub struct Shard {
    pub url: String,
    pub remote: std::sync::Arc<Remote>,
    meet: std::sync::atomic::AtomicBool,
}

pub struct Mirror {
    pub shards: Vec<Shard>,
    urls: Vec<String>,
    down_marker: Option<PathBuf>,
}

pub fn remote_url(home: &std::path::Path) -> Option<String> {
    if let Ok(url) = std::env::var("NANORUST_REMOTE") {
        return Some(url).filter(|url| !url.is_empty() && url != "off");
    }
    let shared = crate::config::home_dir().join(".nanorust").join(REMOTE_FILE);
    [home.join(REMOTE_FILE), shared]
        .iter()
        .find_map(|path| std::fs::read_to_string(path).ok())
        .and_then(|text| text.lines().next().map(|line| line.trim().to_string()))
        .filter(|url| !url.is_empty() && url != "off")
}

pub fn direct_from_env(home: &std::path::Path) -> Option<Mirror> {
    let url = remote_url(home)?;
    let token = crate::config::TokenSource::from_env();
    let mirror = match Mirror::new(&url, token, Some(home.join("remote-down"))) {
        Ok(mirror) => mirror,
        Err(error) => {
            eprintln!("nanorust: warning: NANORUST_REMOTE ignored: {error}");
            return None;
        }
    };
    (!mirror.recently_down()).then_some(mirror)
}

pub fn object_path(store: &crate::store::Store, object: &Object) -> PathBuf {
    match object {
        Object::Blob(digest) => store.layout.blob(digest),
        Object::Action(key) => store.layout.action(key),
        Object::Manifests(pre_key) => store.layout.manifest_dir(pre_key),
        Object::Manifest(pre_key, manifest) => store.layout.manifest(pre_key, manifest),
        Object::Incremental(lineage) => {
            let hex = lineage.hex();
            store.layout.root.join("incremental").join(&hex[..2]).join(hex)
        }
    }
}

pub fn store_object_verified(store: &crate::store::Store, object: &Object, bytes: &[u8]) -> Result<bool, String> {
    let path = object_path(store, object);
    if path.is_file() {
        return Ok(false);
    }
    crate::store::write_atomic(&path, bytes, 0o444).map_err(|error| error.to_string())?;
    Ok(true)
}

fn store_object(store: &crate::store::Store, object: &Object, bytes: &[u8]) -> Result<bool, String> {
    nanorust::remote::check_upload(object, bytes).map_err(|error| format!("remote sent a bad object: {error}"))?;
    store_object_verified(store, object, bytes)
}

impl Mirror {
    pub fn new(list: &str, token: Option<crate::config::TokenSource>, down_marker: Option<PathBuf>) -> Result<Mirror, String> {
        let urls = nanorust::shard::parse_list(list);
        if urls.is_empty() {
            return Err(format!("{list}: no server"));
        }
        if urls.len() > nanorust::shard::SHARDS_MAX {
            return Err(format!("{} servers is over the {} limit", urls.len(), nanorust::shard::SHARDS_MAX));
        }
        let shards = urls
            .iter()
            .map(|url| {
                Ok(Shard {
                    url: url.clone(),
                    remote: shared_remote(url, token.clone())?,
                    meet: std::sync::atomic::AtomicBool::new(true),
                })
            })
            .collect::<Result<Vec<Shard>, String>>()?;
        Ok(Mirror { shards, urls, down_marker })
    }

    pub fn connects(&self) -> u64 {
        self.shards.iter().map(|shard| shard.remote.connects.load(Ordering::Relaxed)).sum()
    }

    pub fn shard(&self, key: &nanorust::sha256::Digest) -> &Shard {
        &self.shards[nanorust::shard::owner(key, &self.urls)]
    }

    pub fn meet(
        &self,
        pre_key: &nanorust::sha256::Digest,
        key: &nanorust::sha256::Digest,
        ask: &nanorust::meet::Ask,
    ) -> Result<Option<nanorust::meet::Answer>, String> {
        let shard = self.shard(pre_key);
        if !shard.meet.load(Ordering::Relaxed) {
            return Ok(None);
        }
        let response = self.call(shard, "POST", &nanorust::meet::path(pre_key, key), ask.encode().as_bytes())?;
        if response.status == 404 {
            shard.meet.store(false, Ordering::Relaxed);
            return Ok(None);
        }
        nanorust::meet::Answer::decode(response.status, &response.body)
            .map(Some)
            .ok_or_else(|| format!("remote answered {} to a lease {}", response.status, ask.verb.name()))
    }

    pub fn recently_down(&self) -> bool {
        let Some(marker) = &self.down_marker else { return false };
        std::fs::metadata(marker)
            .and_then(|metadata| metadata.modified())
            .ok()
            .and_then(|modified| SystemTime::now().duration_since(modified).ok())
            .is_some_and(|age| age < DOWN_BACKOFF)
    }

    fn call(&self, shard: &Shard, method: &str, path: &str, body: &[u8]) -> Result<Response, String> {
        shard.remote.request(method, path, body).map_err(|error| {
            if matches!(
                error.kind(),
                io::ErrorKind::ConnectionRefused | io::ErrorKind::TimedOut | io::ErrorKind::NotFound
            ) && let Some(marker) = &self.down_marker
            {
                let _ = crate::store::write_atomic(
                    marker,
                    format!(
                        "{} {error}
",
                        shard.url
                    )
                    .as_bytes(),
                    0o644,
                );
            }
            format!("remote {}: {error}", shard.url)
        })
    }

    fn batch_call(
        &self,
        shard: &Shard,
        route: nanorust::batch::Route,
        key: &nanorust::sha256::Digest,
        body: &[u8],
    ) -> Result<Vec<u8>, String> {
        let path = nanorust::batch::route_path(route, key);
        let method = if route == nanorust::batch::Route::Lookup { "GET" } else { "POST" };
        let response = self.call(shard, method, &path, body)?;
        match response.status {
            200 | 201 => Ok(response.body),
            status => Err(format!(
                "remote answered {status} for {path}: {}",
                String::from_utf8_lossy(&response.body).trim()
            )),
        }
    }

    fn get(&self, shard: &Shard, object: &Object) -> Result<Option<Vec<u8>>, String> {
        let response = self.call(shard, "GET", &nanorust::remote::path_of(object), &[])?;
        match response.status {
            200 => Ok(Some(response.body)),
            404 => Ok(None),
            status => Err(format!("remote answered {status} for {}", nanorust::remote::path_of(object))),
        }
    }

    fn fetch_into(&self, shard: &Shard, store: &crate::store::Store, object: &Object) -> Result<bool, String> {
        if object_path(store, object).is_file() {
            return Ok(true);
        }
        let Some(bytes) = self.get(shard, object)? else { return Ok(false) };
        store_object(store, object, &bytes)?;
        Ok(true)
    }

    pub fn prepare_action(
        &self,
        pre_key: &nanorust::sha256::Digest,
        req: &nanorust::batch::PrepareRequest,
    ) -> Result<nanorust::batch::PrepareResponse, String> {
        let shard = self.shard(pre_key);
        let body = req.encode_json();
        let raw = self.batch_call(shard, nanorust::batch::Route::Prepare, pre_key, body.as_bytes())?;
        nanorust::batch::PrepareResponse::decode_json(&raw)
    }

    pub fn verify_and_pin(
        &self,
        route_key: &nanorust::sha256::Digest,
        req: &nanorust::batch::VerifyAndPinRequest,
    ) -> Result<nanorust::batch::VerifyAndPinResponse, String> {
        let shard = self.shard(route_key);
        let body = req.encode_json();
        let response = self.call(shard, "POST", nanorust::batch::VERIFY_AND_PIN_PATH, body.as_bytes())?;
        match response.status {
            200 => nanorust::batch::VerifyAndPinResponse::decode_json(&response.body),
            status => Err(format!(
                "remote answered {status} for {}: {}",
                nanorust::batch::VERIFY_AND_PIN_PATH,
                String::from_utf8_lossy(&response.body).trim()
            )),
        }
    }

    pub fn purge_cache(&self, route_key: &nanorust::sha256::Digest, namespace: &str) -> Result<String, String> {
        let shard = self.shard(route_key);
        let body = format!("{{\"namespace\":\"{namespace}\"}}");
        let response = self.call(shard, "POST", nanorust::batch::PURGE_PATH, body.as_bytes())?;
        match response.status {
            200 => Ok(String::from_utf8_lossy(&response.body).into_owned()),
            status => Err(format!(
                "remote answered {status} for {}: {}",
                nanorust::batch::PURGE_PATH,
                String::from_utf8_lossy(&response.body).trim()
            )),
        }
    }

    pub fn fetch_any(&self, store: &crate::store::Store, object: &Object) -> Result<bool, String> {
        let first = nanorust::shard::owner(&nanorust::shard::key_of(object), &self.urls);
        let order = std::iter::once(first).chain((0..self.shards.len()).filter(|index| *index != first));
        let mut failure = None;
        for index in order {
            match self.fetch_into(&self.shards[index], store, object) {
                Ok(true) => return Ok(true),
                Ok(false) => {}
                Err(error) => failure = Some(error),
            }
        }
        failure.map_or(Ok(false), Err)
    }

    pub fn pull_manifests(&self, store: &crate::store::Store, pre_key: &nanorust::sha256::Digest) -> Result<usize, String> {
        let shard = self.shard(pre_key);
        let body = self.batch_call(shard, nanorust::batch::Route::Lookup, pre_key, &[])?;
        let mut records: Vec<nanorust::batch::BorrowedRecord<'_>> = Vec::new();
        nanorust::batch::decode_records_borrowed(&body, &mut records).map_err(|error| format!("remote sent a bad lookup: {error}"))?;
        let mut manifests: std::collections::BTreeSet<nanorust::sha256::Digest> = std::collections::BTreeSet::new();
        for record in &records {
            match &record.object {
                Object::Manifest(key, manifest) if key == pre_key => {
                    manifests.insert(*manifest);
                }
                Object::Action(_) => {}
                other => return Err(format!("remote answered a lookup with {other:?}")),
            }
        }
        let actions: std::collections::BTreeSet<nanorust::sha256::Digest> = manifests
            .iter()
            .map(|manifest| nanorust::key::action_key(pre_key, manifest))
            .collect();
        for record in &records {
            if let Object::Action(action) = &record.object
                && !actions.contains(action)
            {
                return Err(format!("remote answered a lookup with an unasked action {action}"));
            }
            match record.status {
                nanorust::batch::BorrowedStatus::Present(bytes) => {
                    store_object(store, &record.object, bytes)?;
                }
                nanorust::batch::BorrowedStatus::Missing => {}
                nanorust::batch::BorrowedStatus::Deferred | nanorust::batch::BorrowedStatus::Large => {
                    self.fetch_into(shard, store, &record.object)?;
                }
            }
        }
        Ok(manifests
            .iter()
            .filter(|manifest| {
                store.layout.manifest(pre_key, manifest).is_file()
                    && store.layout.action(&nanorust::key::action_key(pre_key, manifest)).is_file()
            })
            .count())
    }

    pub fn fetch_objects(&self, store: &crate::store::Store, family: &nanorust::sha256::Digest, objects: &[Object]) -> Result<(), String> {
        let shard = self.shard(family);
        let mut queue: Vec<Object> = objects
            .iter()
            .filter(|object| !object_path(store, object).is_file())
            .cloned()
            .collect();
        let mut wants_buf = Vec::new();
        while !queue.is_empty() {
            let take = queue.len().min(nanorust::batch::BATCH_RECORDS_MAX);
            let chunk: Vec<Object> = queue.drain(..take).collect();
            nanorust::batch::encode_wants_into(&chunk, &mut wants_buf);
            let body = self.batch_call(shard, nanorust::batch::Route::Fetch, family, &wants_buf)?;
            let mut records: Vec<nanorust::batch::BorrowedRecord<'_>> = Vec::new();
            nanorust::batch::decode_records_borrowed(&body, &mut records).map_err(|error| format!("remote sent a bad batch: {error}"))?;
            if !nanorust::batch::answers_borrowed(&chunk, &records) {
                return Err("remote answered a batch with other objects".to_string());
            }
            let mut deferred: Vec<Object> = Vec::new();
            let mut progressed = false;
            for record in records {
                match record.status {
                    nanorust::batch::BorrowedStatus::Present(bytes) => {
                        store_object(store, &record.object, bytes)?;
                        progressed = true;
                    }
                    nanorust::batch::BorrowedStatus::Missing => {}
                    nanorust::batch::BorrowedStatus::Deferred => deferred.push(record.object),
                    nanorust::batch::BorrowedStatus::Large => {
                        self.fetch_into(shard, store, &record.object)?;
                        progressed = true;
                    }
                }
            }
            if !deferred.is_empty() && !progressed {
                return Err("remote deferred every object of a batch".to_string());
            }
            queue.splice(0..0, deferred);
        }
        Ok(())
    }

    fn put_file(&self, shard: &Shard, object: &Object, bytes: &[u8]) -> Result<(), String> {
        let path = nanorust::remote::path_of(object);
        let response = self.call(shard, "PUT", &path, bytes)?;
        match response.status {
            200 | 201 => Ok(()),
            status => Err(format!(
                "remote answered {status} for PUT {path}: {}",
                String::from_utf8_lossy(&response.body).trim()
            )),
        }
    }

    fn lacking(
        &self,
        shard: &Shard,
        family: &nanorust::sha256::Digest,
        objects: &[Object],
    ) -> Result<std::collections::BTreeSet<Object>, String> {
        let mut out = std::collections::BTreeSet::new();
        let mut wants_buf = Vec::new();
        let mut missing = Vec::new();
        for chunk in objects.chunks(nanorust::batch::BATCH_RECORDS_MAX) {
            nanorust::batch::encode_wants_into(chunk, &mut wants_buf);
            let body = self.batch_call(shard, nanorust::batch::Route::Missing, family, &wants_buf)?;
            nanorust::batch::decode_wants_into(&body, &mut missing).map_err(|error| format!("remote sent a bad batch: {error}"))?;
            let asked: std::collections::BTreeSet<&Object> = chunk.iter().collect();
            if missing.iter().any(|object| !asked.contains(object)) {
                return Err("remote lacks objects it was not asked about".to_string());
            }
            out.extend(missing.drain(..));
        }
        Ok(out)
    }

    fn send_frame(
        &self,
        shard: &Shard,
        family: &nanorust::sha256::Digest,
        frame: &mut Vec<nanorust::batch::Record>,
        encode_buf: &mut Vec<u8>,
    ) -> Result<(), String> {
        if frame.is_empty() {
            return Ok(());
        }
        nanorust::batch::encode_records_into(frame, encode_buf);
        frame.clear();
        let _ = self.batch_call(shard, nanorust::batch::Route::Upload, family, encode_buf)?;
        Ok(())
    }

    fn upload(
        &self,
        shard: &Shard,
        store: &crate::store::Store,
        family: &nanorust::sha256::Digest,
        objects: &[Object],
    ) -> Result<usize, String> {
        let mut frame: Vec<nanorust::batch::Record> = Vec::new();
        let mut encode_buf: Vec<u8> = Vec::new();
        let mut frame_bytes = 0u64;
        for object in objects {
            let bytes = std::fs::read(object_path(store, object)).map_err(|error| format!("{object:?}: {error}"))?;
            let length = bytes.len() as u64;
            if length > nanorust::batch::BATCH_INLINE_BYTES_MAX {
                self.send_frame(shard, family, &mut frame, &mut encode_buf)?;
                frame_bytes = 0;
                self.put_file(shard, object, &bytes)?;
                continue;
            }
            if frame.len() == nanorust::batch::BATCH_RECORDS_MAX || frame_bytes + length > nanorust::batch::BATCH_BYTES_MAX {
                self.send_frame(shard, family, &mut frame, &mut encode_buf)?;
                frame_bytes = 0;
            }
            frame_bytes += length;
            frame.push(nanorust::batch::Record {
                object: object.clone(),
                status: nanorust::batch::Status::Present(bytes),
            });
        }
        self.send_frame(shard, family, &mut frame, &mut encode_buf)?;
        Ok(objects.len())
    }

    pub fn push_objects(
        &self,
        store: &crate::store::Store,
        family: &nanorust::sha256::Digest,
        objects: &[Object],
        gate: Option<&Object>,
    ) -> Result<usize, String> {
        let shard = self.shard(family);
        let lacking = self.lacking(shard, family, objects)?;
        if gate.is_some_and(|gate| !lacking.contains(gate)) {
            return Ok(0);
        }
        let send: Vec<Object> = objects.iter().filter(|object| lacking.contains(object)).cloned().collect();
        self.upload(shard, store, family, &send)
    }

    pub fn push(
        &self,
        store: &crate::store::Store,
        pre_key: &nanorust::sha256::Digest,
        manifest: &nanorust::sha256::Digest,
    ) -> Result<usize, String> {
        let action = Object::Action(nanorust::key::action_key(pre_key, manifest));
        let action_bytes = std::fs::read(object_path(store, &action)).map_err(|error| error.to_string())?;
        let manifest_object = Object::Manifest(*pre_key, *manifest);
        let mut digests = nanorust::key::action_blobs(&action_bytes).unwrap_or_default();
        digests.sort();
        digests.dedup();
        let mut objects: Vec<Object> = digests.into_iter().map(Object::Blob).collect();
        objects.push(action);
        objects.push(manifest_object.clone());
        self.push_objects(store, pre_key, &objects, Some(&manifest_object))
    }
}
