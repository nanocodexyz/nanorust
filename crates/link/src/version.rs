pub struct VersionScript {
    pub globals: Vec<String>,
    pub locals: Vec<String>,
}

impl VersionScript {
    pub fn exports(&self, name: &[u8]) -> bool {
        let mut global_exact = false;
        let mut global_glob = false;
        let mut global_any = false;
        for pattern in &self.globals {
            if pattern == "*" {
                global_any = true;
            } else if !pattern.contains(['*', '?']) {
                if pattern.as_bytes() == name {
                    global_exact = true;
                }
            } else if matches(pattern, name) {
                global_glob = true;
            }
        }
        if global_exact {
            return true;
        }
        let mut local_exact = false;
        let mut local_glob = false;
        let mut local_any = false;
        for pattern in &self.locals {
            if pattern == "*" {
                local_any = true;
            } else if !pattern.contains(['*', '?']) {
                if pattern.as_bytes() == name {
                    local_exact = true;
                }
            } else if matches(pattern, name) {
                local_glob = true;
            }
        }
        if local_exact {
            return false;
        }
        if global_glob {
            return true;
        }
        if local_glob {
            return false;
        }
        if global_any {
            return true;
        }
        if local_any {
            return false;
        }
        false
    }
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
    let mut globals = Vec::new();
    let mut locals = Vec::new();
    let mut at = 0;
    while at < tokens.len() {
        if tokens[at] != "{" {
            if tokens.get(at + 1) == Some(&"{") {
                at += 1;
            } else {
                return Err(format!("unexpected token {} in version script", tokens[at]));
            }
        }
        at += 1;
        let mut local = false;
        let mut closed = false;
        while at < tokens.len() {
            match tokens[at] {
                "}" => {
                    at += 1;
                    if at < tokens.len() && tokens[at] != ";" && tokens[at] != "{" {
                        at += 1;
                    }
                    if tokens.get(at) == Some(&";") {
                        at += 1;
                    }
                    closed = true;
                    break;
                }
                "global" | "local" if tokens.get(at + 1) == Some(&":") => {
                    local = tokens[at] == "local";
                    at += 2;
                    continue;
                }
                ";" => {}
                "extern" => {
                    let lang = tokens
                        .get(at + 1)
                        .copied()
                        .ok_or_else(|| "unterminated extern block in version script".to_string())?;
                    if lang.trim_matches('"') != "C" {
                        return Err(format!("unsupported version script: extern {lang}"));
                    }
                    if tokens.get(at + 2) != Some(&"{") {
                        return Err("expected { after extern C in version script".to_string());
                    }
                    at += 3;
                    let mut extern_closed = false;
                    while at < tokens.len() {
                        match tokens[at] {
                            "}" => {
                                extern_closed = true;
                                break;
                            }
                            ";" => {}
                            symbol => {
                                let cleaned = symbol.trim_matches('"');
                                if local {
                                    locals.push(cleaned.to_string());
                                } else {
                                    globals.push(cleaned.to_string());
                                }
                            }
                        }
                        at += 1;
                    }
                    if !extern_closed {
                        return Err("unterminated extern block in version script".to_string());
                    }
                }
                symbol => {
                    let cleaned = symbol.trim_matches('"');
                    if local {
                        locals.push(cleaned.to_string());
                    } else {
                        globals.push(cleaned.to_string());
                    }
                }
            }
            at += 1;
        }
        if !closed {
            return Err("unterminated version script".to_string());
        }
    }
    Ok(VersionScript { globals, locals })
}

pub fn matches(pattern: &str, name: &[u8]) -> bool {
    let pattern = pattern.as_bytes();
    let mut pi = 0usize;
    let mut ni = 0usize;
    let mut star: Option<usize> = None;
    let mut backtrack = 0usize;
    while ni < name.len() {
        if pi < pattern.len() && (pattern[pi] == b'?' || pattern[pi] == name[ni]) {
            pi += 1;
            ni += 1;
        } else if pi < pattern.len() && pattern[pi] == b'*' {
            star = Some(pi);
            pi += 1;
            backtrack = ni;
        } else if let Some(s) = star {
            pi = s + 1;
            backtrack += 1;
            ni = backtrack;
        } else {
            return false;
        }
    }
    while pi < pattern.len() && pattern[pi] == b'*' {
        pi += 1;
    }
    pi == pattern.len()
}
