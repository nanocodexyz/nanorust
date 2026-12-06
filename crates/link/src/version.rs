pub struct VersionScript {
    pub globals: Vec<String>,
}

const TOKENS_MAX: usize = 1 << 20;

pub fn parse(text: &[u8]) -> Result<VersionScript, String> {
    let text = std::str::from_utf8(text).map_err(|_| "version script is not UTF-8".to_string())?;
    let mut cleaned = String::with_capacity(text.len());
    let mut rest = text;
    while let Some(start) = rest.find("/*") {
        cleaned.push_str(&rest[..start]);
        let end = rest[start + 2..].find("*/").ok_or("unterminated comment in version script")?;
        rest = &rest[start + 2 + end + 2..];
    }
    cleaned.push_str(rest);
    let cleaned: String = cleaned
        .lines()
        .map(|line| line.split('#').next().unwrap_or(""))
        .collect::<Vec<_>>()
        .join("\n");
    let mut tokens: Vec<&str> = Vec::new();
    for piece in cleaned.split(|c: char| c.is_whitespace()) {
        let mut piece = piece;
        while !piece.is_empty() {
            if tokens.len() == TOKENS_MAX {
                return Err(format!("version script longer than {TOKENS_MAX} tokens"));
            }
            let split = piece.find(['{', '}', ';', ':']).unwrap_or(piece.len());
            if split == 0 {
                tokens.push(&piece[..1]);
                piece = &piece[1..];
            } else {
                tokens.push(&piece[..split]);
                piece = &piece[split..];
            }
        }
    }
    if tokens.first() != Some(&"{") {
        return Err("unsupported version script: named version nodes".to_string());
    }
    let mut globals = Vec::new();
    let mut local = false;
    let mut at = 1;
    while at < tokens.len() {
        match tokens[at] {
            "}" => {
                if tokens.get(at + 1) != Some(&";") || at + 2 != tokens.len() {
                    return Err("unsupported version script: more than one node".to_string());
                }
                return Ok(VersionScript { globals });
            }
            "global" | "local" if tokens.get(at + 1) == Some(&":") => {
                local = tokens[at] == "local";
                at += 2;
                continue;
            }
            ";" => {}
            "extern" => return Err("unsupported version script: extern blocks".to_string()),
            symbol => {
                if !local {
                    globals.push(symbol.to_string());
                }
            }
        }
        at += 1;
    }
    Err("unterminated version script".to_string())
}

pub fn matches(pattern: &str, name: &[u8]) -> bool {
    let Some(star) = pattern.find('*') else {
        return pattern.as_bytes() == name;
    };
    let (prefix, suffix) = (&pattern[..star], &pattern[star + 1..]);
    if suffix.contains('*') || pattern.contains(['?', '[']) {
        return false;
    }
    name.len() >= prefix.len() + suffix.len() && name.starts_with(prefix.as_bytes()) && name.ends_with(suffix.as_bytes())
}
