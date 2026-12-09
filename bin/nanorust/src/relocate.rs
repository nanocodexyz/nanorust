use crate::roots::{Root, RootError, Roots, at_root, option_prefix, path_byte, plain};
use std::fmt;

pub const OUT_DIR_TOKEN: &str = "<<OUT_DIR>>";
pub const ABSOLUTE_TOKEN: &str = "<<ABSOLUTE>>";
pub const TOKENS_COUNT: usize = Root::COUNT + 2;
pub const ANCHORS_MAX: usize = Root::COUNT + 1;

pub fn tokens() -> [&'static str; TOKENS_COUNT] {
    [
        Root::Ws.placeholder(),
        Root::Target.placeholder(),
        Root::CargoHome.placeholder(),
        Root::Sysroot.placeholder(),
        Root::Home.placeholder(),
        OUT_DIR_TOKEN,
        ABSOLUTE_TOKEN,
    ]
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Refusal {
    HoldsToken(&'static str),
    Unresolved(&'static str),
    Unrelocatable,
}

impl fmt::Display for Refusal {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Refusal::HoldsToken(token) => write!(formatter, "text holds the token {token}"),
            Refusal::Unresolved(token) => write!(formatter, "names {token}, which this run does not have"),
            Refusal::Unrelocatable => formatter.write_str("text does not survive path normalization"),
        }
    }
}

#[derive(Clone, PartialEq, Eq, Debug, Default)]
pub struct Anchors {
    entries: Vec<(&'static str, String)>,
}

impl Anchors {
    pub fn new(roots: &Roots, out_dir: Option<&str>) -> Anchors {
        let mut entries: Vec<(&'static str, String)> = roots
            .entries()
            .iter()
            .map(|(root, path)| (root.placeholder(), path.clone()))
            .collect();
        if let Some(directory) = out_dir.filter(|directory| directory.starts_with('/')).map(plain)
            && Roots::new(&[(Root::Target, directory.clone())]).is_ok()
            && !entries.iter().any(|(_, path)| *path == directory)
        {
            entries.push((OUT_DIR_TOKEN, directory));
        }
        entries.sort_by(|left, right| right.1.len().cmp(&left.1.len()).then(left.0.cmp(right.0)));
        assert!(entries.len() <= ANCHORS_MAX);
        assert!(entries.windows(2).all(|pair| pair[0].1 != pair[1].1));
        Anchors { entries }
    }

    pub fn entries(&self) -> &[(&'static str, String)] {
        &self.entries
    }

    pub fn get(&self, token: &str) -> Option<&str> {
        self.entries.iter().find(|(seen, _)| *seen == token).map(|(_, path)| path.as_str())
    }

    fn replace(&self, text: &str) -> String {
        let bytes = text.as_bytes();
        let mut out = String::with_capacity(text.len());
        let mut index = 0usize;
        let mut copied = 0usize;
        while index < bytes.len() {
            if bytes[index] == b'/'
                && (index == 0 || !path_byte(bytes[index - 1]) || option_prefix(bytes, index))
                && let Some((token, path)) = self.entries.iter().find(|(_, path)| at_root(bytes, index, path))
            {
                out.push_str(&text[copied..index]);
                out.push_str(token);
                index += path.len();
                copied = index;
                continue;
            }
            index += 1;
        }
        out.push_str(&text[copied..]);
        out
    }

    pub fn tokenize(&self, text: &str) -> Result<String, Refusal> {
        let accept = nanorust_sim_core::armed(nanorust_sim_core::Canary::RelocateAcceptsTokenText);
        if !accept && let Some(token) = tokens().into_iter().find(|token| text.contains(token)) {
            return Err(Refusal::HoldsToken(token));
        }
        let replaced = self.replace(text);
        if !accept && self.expand(&replaced)? != text {
            return Err(Refusal::Unrelocatable);
        }
        Ok(replaced)
    }

    pub fn expand(&self, text: &str) -> Result<String, Refusal> {
        if text.contains(ABSOLUTE_TOKEN) {
            return Err(Refusal::HoldsToken(ABSOLUTE_TOKEN));
        }
        let mut out = text.to_string();
        for token in tokens() {
            if token != ABSOLUTE_TOKEN && out.contains(token) {
                let path = self.get(token).ok_or(Refusal::Unresolved(token))?;
                out = out.replace(token, path);
            }
        }
        Ok(out)
    }

    pub fn key_form(&self, text: &str) -> String {
        match self.tokenize(text) {
            Ok(tokenized) => tokenized,
            Err(_) => format!("{ABSOLUTE_TOKEN}{text}"),
        }
    }
}

pub fn key_form(roots: &Roots, text: &str) -> String {
    Anchors::new(roots, None).key_form(text)
}

pub fn script_roots(given: &[(Root, String)]) -> Result<Roots, RootError> {
    let mut unique: Vec<(Root, String)> = Vec::with_capacity(given.len());
    for (root, path) in given {
        let path = plain(path);
        if *root == Root::Home
            && (nanorust_sim_core::armed(nanorust_sim_core::Canary::ScriptRootsDropHome)
                || Roots::new(&[(Root::Home, path.clone())]).is_err())
        {
            continue;
        }
        if !unique.iter().any(|(seen_root, seen)| *seen == path || seen_root == root) {
            unique.push((*root, path));
        }
    }
    Roots::new(&unique)
}
