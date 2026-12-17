use std::fmt;

pub const ROOT_BYTES_MIN: usize = 2;
pub const ROOT_BYTES_MAX: usize = 1024;

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum Root {
    Ws,
    Target,
    CargoHome,
    Sysroot,
    Home,
}

impl Root {
    pub const COUNT: usize = 5;
    pub const ALL: [Root; Root::COUNT] = [Root::Ws, Root::Target, Root::CargoHome, Root::Sysroot, Root::Home];

    pub fn placeholder(self) -> &'static str {
        match self {
            Root::Ws => "<<WS>>",
            Root::Target => "<<TARGET>>",
            Root::CargoHome => "<<CARGO_HOME>>",
            Root::Sysroot => "<<SYSROOT>>",
            Root::Home => "<<NANORUST_HOME>>",
        }
    }

    pub fn name(self) -> &'static str {
        match self {
            Root::Ws => "ws",
            Root::Target => "target",
            Root::CargoHome => "cargo-home",
            Root::Sysroot => "sysroot",
            Root::Home => "nanorust-home",
        }
    }

    pub fn parse(name: &str) -> Option<Root> {
        Root::ALL.into_iter().find(|root| root.name() == name)
    }
}

impl fmt::Display for Root {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str(self.name())
    }
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub enum RootError {
    NotAbsolute(Root, String),
    Length(Root, usize),
    Spelling(Root, String),
}

impl fmt::Display for RootError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            RootError::NotAbsolute(root, path) => write!(formatter, "{root} directory {path:?} is not absolute"),
            RootError::Length(root, bytes) => write!(formatter, "{root} directory is {bytes} bytes long"),
            RootError::Spelling(root, path) => write!(formatter, "{root} directory {path:?} has characters outside [A-Za-z0-9/._-]"),
        }
    }
}

#[derive(Clone, PartialEq, Eq, Debug, Default)]
pub struct Roots {
    entries: Vec<(Root, String)>,
}

pub fn plain(path: &str) -> String {
    let mut out = String::with_capacity(path.len());
    for part in path.split('/') {
        if part.is_empty() || part == "." {
            continue;
        }
        out.push('/');
        out.push_str(part);
    }
    if out.is_empty() {
        out.push('/');
    }
    out
}

pub fn spelled_one_way(path: &str) -> bool {
    path.bytes()
        .all(|byte| byte.is_ascii_alphanumeric() || matches!(byte, b'/' | b'.' | b'_' | b'-'))
}

pub fn path_byte(byte: u8) -> bool {
    byte.is_ascii_alphanumeric() || matches!(byte, b'/' | b'.' | b'_' | b'-' | b'+' | b'@' | b'~')
}

impl Roots {
    pub fn new(given: &[(Root, String)]) -> Result<Roots, RootError> {
        let mut entries = Vec::with_capacity(given.len());
        for (root, path) in given {
            if !path.starts_with('/') || path.split('/').any(|part| part == "..") {
                return Err(RootError::NotAbsolute(*root, path.clone()));
            }
            let path = plain(path);
            if path.len() < ROOT_BYTES_MIN || path.len() > ROOT_BYTES_MAX {
                return Err(RootError::Length(*root, path.len()));
            }
            if !spelled_one_way(&path) {
                return Err(RootError::Spelling(*root, path));
            }
            assert!(!entries.iter().any(|(seen, _)| seen == root));
            entries.push((*root, path));
        }
        entries.sort_by(|left: &(Root, String), right: &(Root, String)| right.1.len().cmp(&left.1.len()).then(left.0.cmp(&right.0)));
        Ok(Roots { entries })
    }

    pub fn get(&self, root: Root) -> Option<&str> {
        self.entries.iter().find(|(seen, _)| *seen == root).map(|(_, path)| path.as_str())
    }

    pub fn entries(&self) -> &[(Root, String)] {
        &self.entries
    }

    pub fn normalize(&self, text: &str) -> String {
        let bytes = text.as_bytes();
        let mut out = String::with_capacity(text.len());
        let mut index = 0usize;
        let mut copied = 0usize;
        while index < bytes.len() {
            if bytes[index] == b'/'
                && (index == 0 || !path_byte(bytes[index - 1]) || option_prefix(bytes, index))
                && let Some((root, path)) = self.entries.iter().find(|(_, path)| at_root(bytes, index, path))
            {
                out.push_str(&text[copied..index]);
                out.push_str(root.placeholder());
                index += path.len();
                copied = index;
                continue;
            }
            index += 1;
        }
        out.push_str(&text[copied..]);
        out
    }

    pub fn expand(&self, text: &str) -> Result<String, Root> {
        let mut out = text.to_string();
        for root in Root::ALL {
            if out.contains(root.placeholder()) {
                let path = self.get(root).ok_or(root)?;
                out = out.replace(root.placeholder(), path);
            }
        }
        Ok(out)
    }

    pub fn held_in(&self, bytes: &[u8], held: &mut [bool; Root::COUNT]) {
        let skip_home = nanorust_sim_core::armed(nanorust_sim_core::Canary::RootsHeldSkipsHome);
        for (root, path) in &self.entries {
            if (skip_home && *root == Root::Home) || held[*root as usize] {
                continue;
            }
            if contains_bmh(bytes, path.as_bytes()) {
                held[*root as usize] = true;
            }
        }
    }
}

pub fn at_root(bytes: &[u8], index: usize, path: &str) -> bool {
    let end = index + path.len();
    if !bytes[index..].starts_with(path.as_bytes()) {
        return false;
    }
    if nanorust_sim_core::armed(nanorust_sim_core::Canary::RootPrefixOfLongerDir) {
        return true;
    }
    end == bytes.len() || !path_byte(bytes[end]) || bytes[end] == b'/'
}

fn contains_bmh(haystack: &[u8], needle: &[u8]) -> bool {
    let nlen = needle.len();
    if nlen == 0 {
        return true;
    }
    if haystack.len() < nlen {
        return false;
    }
    if nlen == 1 {
        return haystack.contains(&needle[0]);
    }
    let last = nlen - 1;
    let last_byte = needle[last];
    let mut skip = [nlen; 256];
    for (idx, &byte) in needle[..last].iter().enumerate() {
        skip[usize::from(byte)] = last - idx;
    }
    let mut pos = 0usize;
    let limit = haystack.len() - nlen;
    while pos <= limit {
        let tail = haystack[pos + last];
        if tail == last_byte && haystack[pos..pos + last] == needle[..last] {
            return true;
        }
        pos += skip[usize::from(tail)];
    }
    false
}

pub fn option_prefix(bytes: &[u8], index: usize) -> bool {
    index >= 2 && bytes[index - 2] == b'-' && bytes[index - 1].is_ascii_alphabetic() && (index == 2 || !path_byte(bytes[index - 3]))
}
