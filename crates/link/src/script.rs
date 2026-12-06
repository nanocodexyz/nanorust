pub enum ScriptInput {
    Path(String),
    Library(String),
}

pub struct ScriptItem {
    pub input: ScriptInput,
    pub as_needed: bool,
}

pub struct Script {
    pub items: Vec<ScriptItem>,
    pub search: Vec<String>,
}

const TOKENS_MAX: usize = 1 << 16;

fn tokens(text: &str) -> Result<Vec<&str>, String> {
    let bytes = text.as_bytes();
    let mut out = Vec::new();
    let mut at = 0;
    while at < bytes.len() {
        if out.len() == TOKENS_MAX {
            return Err(format!("linker script longer than {TOKENS_MAX} tokens"));
        }
        let byte = bytes[at];
        if byte.is_ascii_whitespace() || byte == b';' {
            at += 1;
        } else if text[at..].starts_with("/*") {
            let end = text[at + 2..].find("*/").ok_or("unterminated comment in linker script")?;
            at += end + 4;
        } else if byte == b'(' || byte == b')' || byte == b',' {
            out.push(&text[at..at + 1]);
            at += 1;
        } else if byte == b'"' {
            let end = text[at + 1..].find('"').ok_or("unterminated string in linker script")?;
            out.push(&text[at + 1..at + 1 + end]);
            at += end + 2;
        } else {
            let start = at;
            while at < bytes.len() && !bytes[at].is_ascii_whitespace() && !matches!(bytes[at], b'(' | b')' | b',' | b';') {
                at += 1;
            }
            out.push(&text[start..at]);
        }
    }
    Ok(out)
}

pub fn parse(bytes: &[u8]) -> Result<Script, String> {
    let text = std::str::from_utf8(bytes).map_err(|_| "unknown file format".to_string())?;
    let tokens = tokens(text)?;
    let mut script = Script {
        items: Vec::new(),
        search: Vec::new(),
    };
    let mut at = 0;
    while at < tokens.len() {
        let command = tokens[at];
        if tokens.get(at + 1) != Some(&"(") {
            return Err(format!("unsupported linker script command {command}"));
        }
        at += 2;
        match command {
            "GROUP" | "INPUT" => at = inputs(&tokens, at, false, &mut script.items)?,
            "OUTPUT_FORMAT" | "OUTPUT_ARCH" | "TARGET" => at = skip(&tokens, at)?,
            "SEARCH_DIR" => {
                let directory = tokens.get(at).ok_or("truncated SEARCH_DIR")?;
                script.search.push(directory.to_string());
                at = skip(&tokens, at)?;
            }
            _ => return Err(format!("unsupported linker script command {command}")),
        }
    }
    if script.items.is_empty() && script.search.is_empty() {
        return Err("unknown file format".to_string());
    }
    Ok(script)
}

fn skip(tokens: &[&str], mut at: usize) -> Result<usize, String> {
    while at < tokens.len() {
        if tokens[at] == ")" {
            return Ok(at + 1);
        }
        at += 1;
    }
    Err("unterminated linker script command".to_string())
}

fn inputs(tokens: &[&str], mut at: usize, as_needed: bool, items: &mut Vec<ScriptItem>) -> Result<usize, String> {
    while at < tokens.len() {
        let token = tokens[at];
        at += 1;
        match token {
            ")" => return Ok(at),
            "," => {}
            "AS_NEEDED" => {
                if tokens.get(at) != Some(&"(") || as_needed {
                    return Err("malformed AS_NEEDED".to_string());
                }
                at = inputs(tokens, at + 1, true, items)?;
            }
            _ => {
                let input = match token.strip_prefix("-l") {
                    Some(library) => ScriptInput::Library(library.to_string()),
                    None => ScriptInput::Path(token.to_string()),
                };
                items.push(ScriptItem { input, as_needed });
            }
        }
    }
    Err("unterminated linker script input list".to_string())
}
