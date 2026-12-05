#[derive(Clone, PartialEq, Eq, Debug, Default)]
pub struct DepInfo {
    pub files: Vec<String>,
    pub env: Vec<(String, Option<String>)>,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub enum DepInfoError {
    Unterminated(usize),
    NewlineInPath(usize),
}

impl std::fmt::Display for DepInfoError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            DepInfoError::Unterminated(line) => write!(formatter, "dep-info line {line} has no ':'"),
            DepInfoError::NewlineInPath(line) => write!(formatter, "dep-info line {line} ends in an escape"),
        }
    }
}

pub fn split_paths(text: &str, line: usize) -> Result<Vec<String>, DepInfoError> {
    let mut paths = Vec::new();
    let mut current = String::new();
    let mut chars = text.chars();
    while let Some(c) = chars.next() {
        match c {
            '\\' => match chars.next() {
                Some(next) => current.push(next),
                None => return Err(DepInfoError::NewlineInPath(line)),
            },
            ' ' | '\t' => {
                if !current.is_empty() {
                    paths.push(std::mem::take(&mut current));
                }
            }
            other => current.push(other),
        }
    }
    if !current.is_empty() {
        paths.push(current);
    }
    Ok(paths)
}

fn rule_split(line: &str) -> Option<(&str, &str)> {
    let bytes = line.as_bytes();
    let mut index = 0usize;
    while index < bytes.len() {
        match bytes[index] {
            b'\\' => index += 2,
            b':' if bytes.get(index + 1).is_none_or(|next| *next == b' ' || *next == b'\t') => {
                return Some((&line[..index], &line[index + 1..]));
            }
            _ => index += 1,
        }
    }
    None
}

pub fn parse(text: &str) -> Result<DepInfo, DepInfoError> {
    let mut info = DepInfo::default();
    for (number, line) in text.lines().enumerate() {
        if line.trim().is_empty() {
            continue;
        }
        if let Some(rest) = line.strip_prefix("# env-dep:") {
            let (name, value) = match rest.split_once('=') {
                Some((name, value)) => (name.to_string(), Some(value.to_string())),
                None => (rest.to_string(), None),
            };
            info.env.push((name, value));
            continue;
        }
        if line.starts_with('#') {
            continue;
        }
        let (_, deps) = rule_split(line).ok_or(DepInfoError::Unterminated(number + 1))?;
        info.files.extend(split_paths(deps, number + 1)?);
    }
    info.files.sort();
    info.files.dedup();
    info.env.sort();
    info.env.dedup();
    Ok(info)
}

pub fn escape_env(value: &str) -> String {
    let mut escaped = String::with_capacity(value.len());
    for c in value.chars() {
        match c {
            '\n' => escaped.push_str("\\n"),
            '\r' => escaped.push_str("\\r"),
            '\\' => escaped.push_str("\\\\"),
            other => escaped.push(other),
        }
    }
    escaped
}
