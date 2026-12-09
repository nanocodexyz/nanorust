use std::io::{self, BufRead, BufReader, Read, Write};
use std::net::{TcpListener, TcpStream, ToSocketAddrs};
use std::os::unix::net::{UnixListener, UnixStream};
use std::path::PathBuf;
use std::sync::Mutex;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{Duration, Instant};

pub const HEADER_BYTES_MAX: usize = 16 * 1024;
pub const CONNECT_TIMEOUT: Duration = Duration::from_secs(2);
pub const IO_TIMEOUT: Duration = Duration::from_secs(60);
pub const REUSE_IDLE_MAX: Duration = Duration::from_secs(4);
pub const RESPONSE_BYTES_MAX: u64 = 1 << 31;
pub const UNIX_PREFIX: &str = "unix:";
pub const UNIX_PATH_BYTES_MAX: usize = 104;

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

    pub fn try_clone(&self) -> io::Result<Stream> {
        match self {
            Stream::Tcp(stream) => stream.try_clone().map(Stream::Tcp),
            Stream::Unix(stream) => stream.try_clone().map(Stream::Unix),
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

    fn flush(&mut self) -> io::Result<()> {
        match self {
            Stream::Tcp(stream) => stream.flush(),
            Stream::Unix(stream) => stream.flush(),
        }
    }
}

pub enum Listener {
    Tcp(TcpListener),
    Unix(UnixListener),
}

impl Listener {
    pub fn accept(&self) -> io::Result<Stream> {
        match self {
            Listener::Tcp(listener) => listener.accept().map(|(stream, _)| Stream::Tcp(stream)),
            Listener::Unix(listener) => listener.accept().map(|(stream, _)| Stream::Unix(stream)),
        }
    }
}

pub struct Response {
    pub status: u16,
    pub body: Vec<u8>,
}

struct Connection {
    reader: BufReader<Stream>,
    idle_since: Instant,
}

pub struct Remote {
    pub host: String,
    pub port: u16,
    pub socket: Option<PathBuf>,
    pub token: Option<String>,
    connection: Mutex<Option<Connection>>,
    pub requests: AtomicU64,
    pub connects: AtomicU64,
}

impl Remote {
    pub fn parse(url: &str, token: Option<String>) -> Result<Remote, String> {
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
                connection: Mutex::new(None),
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
            connection: Mutex::new(None),
            requests: AtomicU64::new(0),
            connects: AtomicU64::new(0),
        })
    }

    fn connect(&self) -> io::Result<Stream> {
        if let Some(path) = &self.socket {
            let stream = Stream::Unix(UnixStream::connect(path)?);
            stream.set_timeouts(IO_TIMEOUT, IO_TIMEOUT)?;
            self.connects.fetch_add(1, Ordering::Relaxed);
            return Ok(stream);
        }
        let mut last = io::Error::new(io::ErrorKind::NotFound, "no address");
        for address in (self.host.as_str(), self.port).to_socket_addrs()? {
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

    pub fn request(&self, method: &str, path: &str, body: &[u8]) -> io::Result<Response> {
        self.requests.fetch_add(1, Ordering::Relaxed);
        let mut slot = self.connection.lock().unwrap_or_else(|poisoned| poisoned.into_inner());
        if let Some(connection) = slot.take()
            && connection.idle_since.elapsed() < REUSE_IDLE_MAX
        {
            let mut reader = connection.reader;
            if let Ok((response, keep)) = self.exchange(&mut reader, method, path, body) {
                if keep {
                    *slot = Some(Connection {
                        reader,
                        idle_since: Instant::now(),
                    });
                }
                return Ok(response);
            }
        }
        let mut reader = BufReader::new(self.connect()?);
        let (response, keep) = self.exchange(&mut reader, method, path, body)?;
        if keep {
            *slot = Some(Connection {
                reader,
                idle_since: Instant::now(),
            });
        }
        Ok(response)
    }

    pub fn probe(&self, path: &str, timeout: Duration) -> io::Result<Response> {
        self.requests.fetch_add(1, Ordering::Relaxed);
        let mut slot = self.connection.lock().unwrap_or_else(|poisoned| poisoned.into_inner());
        let stream = self.connect()?;
        stream.set_timeouts(timeout, timeout)?;
        let mut reader = BufReader::new(stream);
        let (response, keep) = self.exchange(&mut reader, "GET", path, &[])?;
        reader.get_ref().set_timeouts(IO_TIMEOUT, IO_TIMEOUT)?;
        if keep {
            *slot = Some(Connection {
                reader,
                idle_since: Instant::now(),
            });
        }
        Ok(response)
    }

    fn exchange(&self, reader: &mut BufReader<Stream>, method: &str, path: &str, body: &[u8]) -> io::Result<(Response, bool)> {
        let mut head = format!(
            "{method} {path} HTTP/1.1\r\nHost: {}:{}\r\nContent-Length: {}\r\n",
            self.host,
            self.port,
            body.len()
        );
        if let Some(token) = &self.token {
            head.push_str(&format!("Authorization: Bearer {token}\r\n"));
        }
        head.push_str("\r\n");
        let stream = reader.get_mut();
        stream.write_all(head.as_bytes())?;
        stream.write_all(body)?;
        stream.flush()?;
        let head = read_head(reader, true)?;
        let mut body = Vec::new();
        let mut keep = !head.close;
        if method != "HEAD" {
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
        Ok((Response { status: head.status, body }, keep))
    }
}

fn invalid(what: &str) -> io::Error {
    io::Error::new(io::ErrorKind::InvalidData, format!("bad HTTP {what}"))
}

fn read_line(reader: &mut impl BufRead, total: &mut usize) -> io::Result<String> {
    let mut line = Vec::new();
    reader
        .by_ref()
        .take((HEADER_BYTES_MAX - *total) as u64 + 1)
        .read_until(b'\n', &mut line)?;
    *total += line.len();
    if line.is_empty() {
        return Err(io::Error::new(io::ErrorKind::UnexpectedEof, "connection closed"));
    }
    if *total > HEADER_BYTES_MAX || !line.ends_with(b"\n") {
        return Err(invalid("header"));
    }
    String::from_utf8(line)
        .map(|text| text.trim_end().to_string())
        .map_err(|_| invalid("header"))
}

struct Head {
    status: u16,
    length: Option<u64>,
    close: bool,
}

fn read_head(reader: &mut impl BufRead, response: bool) -> io::Result<Head> {
    let mut total = 0usize;
    let first = read_line(reader, &mut total)?;
    let status = if response {
        first
            .split(' ')
            .nth(1)
            .and_then(|code| code.parse::<u16>().ok())
            .ok_or_else(|| invalid("status"))?
    } else {
        0
    };
    let mut length = None;
    let mut close = false;
    loop {
        let line = read_line(reader, &mut total)?;
        if line.is_empty() {
            break;
        }
        if let Some((name, value)) = line.split_once(':') {
            if name.eq_ignore_ascii_case("content-length") {
                length = Some(value.trim().parse::<u64>().map_err(|_| invalid("length"))?);
            } else if name.eq_ignore_ascii_case("connection") {
                close = value.trim().eq_ignore_ascii_case("close");
            }
        }
    }
    Ok(Head { status, length, close })
}

pub struct Request {
    pub method: String,
    pub path: String,
    pub token: Option<String>,
    pub close: bool,
    pub body: Vec<u8>,
}

pub fn read_request(reader: &mut impl BufRead, body_max: u64) -> io::Result<Request> {
    let mut total = 0usize;
    let first = read_line(reader, &mut total)?;
    let mut parts = first.split(' ');
    let (Some(method), Some(path), version) = (parts.next(), parts.next(), parts.next()) else {
        return Err(invalid("request line"));
    };
    let mut length = 0u64;
    let mut token = None;
    let mut close = version != Some("HTTP/1.1");
    loop {
        let line = read_line(reader, &mut total)?;
        if line.is_empty() {
            break;
        }
        let Some((name, value)) = line.split_once(':') else { continue };
        if name.eq_ignore_ascii_case("content-length") {
            length = value.trim().parse::<u64>().map_err(|_| invalid("length"))?;
        } else if name.eq_ignore_ascii_case("authorization") {
            token = value.trim().strip_prefix("Bearer ").map(str::to_string);
        } else if name.eq_ignore_ascii_case("connection") {
            close = value.trim().eq_ignore_ascii_case("close");
        }
    }
    if length > body_max {
        return Err(invalid("body length"));
    }
    let mut body = vec![0u8; usize::try_from(length).map_err(|_| invalid("length"))?];
    reader.read_exact(&mut body)?;
    Ok(Request {
        method: method.to_string(),
        path: path.to_string(),
        token,
        close,
        body,
    })
}

pub fn respond(stream: &mut impl Write, status: u16, body: &[u8], keep: bool) -> io::Result<()> {
    let reason = match status {
        200 => "OK",
        201 => "Created",
        400 => "Bad Request",
        401 => "Unauthorized",
        403 => "Forbidden",
        404 => "Not Found",
        405 => "Method Not Allowed",
        503 => "Service Unavailable",
        _ => "Error",
    };
    let head = format!(
        "HTTP/1.1 {status} {reason}\r\nContent-Length: {}\r\nConnection: {}\r\n\r\n",
        body.len(),
        if keep { "keep-alive" } else { "close" }
    );
    stream.write_all(head.as_bytes())?;
    stream.write_all(body)?;
    stream.flush()
}

pub fn bind(address: &str) -> io::Result<Listener> {
    match address.strip_prefix(UNIX_PREFIX) {
        Some(path) => UnixListener::bind(path).map(Listener::Unix),
        None => TcpListener::bind(address).map(Listener::Tcp),
    }
}
