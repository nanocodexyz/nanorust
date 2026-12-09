use crate::Fallible;

pub const COMMIT_HEX_CHARS: usize = 40;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Access {
    Public,
    Private,
}

#[derive(Clone, Debug)]
pub struct Sibling {
    pub dir: String,
    pub url: String,
    pub commit: String,
}

#[derive(Clone, Debug)]
pub struct Repo {
    pub name: String,
    pub url: String,
    pub commit: String,
    pub access: Access,
    pub edit: String,
    pub build: Vec<String>,
    pub test: Vec<String>,
    pub siblings: Vec<Sibling>,
    pub needs: Vec<String>,
    pub runs: Vec<Vec<String>>,
    pub benches: Vec<Vec<String>>,
    pub env: Vec<(String, String)>,
}

fn is_commit(text: &str) -> bool {
    text.len() == COMMIT_HEX_CHARS && text.bytes().all(|byte| byte.is_ascii_hexdigit() && !byte.is_ascii_uppercase())
}

fn is_name(text: &str) -> bool {
    !text.is_empty()
        && text
            .bytes()
            .all(|byte| byte.is_ascii_lowercase() || byte.is_ascii_digit() || byte == b'-' || byte == b'_')
}

fn is_relative(text: &str) -> bool {
    !text.is_empty() && !text.starts_with('/') && text.split('/').all(|part| !part.is_empty() && part != "." && part != "..")
}

fn args(text: &str) -> Vec<String> {
    text.split(',').filter(|part| !part.is_empty()).map(str::to_string).collect()
}

fn sibling(text: &str) -> Fallible<Sibling> {
    let mut parts = text.split('@');
    let (Some(dir), Some(url), Some(commit), None) = (parts.next(), parts.next(), parts.next(), parts.next()) else {
        return Err(format!("sibling {text:?} is not dir@url@commit"));
    };
    if !is_name(dir) || !is_commit(commit) {
        return Err(format!("sibling {text:?} has a bad dir or commit"));
    }
    Ok(Sibling {
        dir: dir.to_string(),
        url: url.to_string(),
        commit: commit.to_string(),
    })
}

fn repo(number: usize, line: &str) -> Fallible<Repo> {
    let mut fields = line.split_whitespace();
    if fields.next() != Some("repo") {
        return Err(format!("line {number}: expected 'repo'"));
    }
    let mut repo = Repo {
        name: String::new(),
        url: String::new(),
        commit: String::new(),
        access: Access::Public,
        edit: String::new(),
        build: Vec::new(),
        test: Vec::new(),
        siblings: Vec::new(),
        needs: Vec::new(),
        runs: Vec::new(),
        benches: Vec::new(),
        env: Vec::new(),
    };
    for field in fields {
        let Some((key, value)) = field.split_once('=') else {
            return Err(format!("line {number}: field {field:?} is not key=value"));
        };
        match key {
            "name" => repo.name = value.to_string(),
            "url" => repo.url = value.to_string(),
            "commit" => repo.commit = value.to_string(),
            "access" => {
                repo.access = match value {
                    "public" => Access::Public,
                    "private" => Access::Private,
                    _ => return Err(format!("line {number}: access {value:?} is not public or private")),
                }
            }
            "edit" => repo.edit = value.to_string(),
            "build" => repo.build = args(value),
            "test" => repo.test = args(value),
            "sibling" => repo.siblings.push(sibling(value)?),
            "needs" => repo.needs = args(value),
            "run" => repo.runs.push(args(value)),
            "bench" => repo.benches.push(args(value)),
            "env" => {
                let Some((name, setting)) = value.split_once('=') else {
                    return Err(format!("line {number}: env {value:?} is not NAME=VALUE"));
                };
                if name.is_empty()
                    || !name
                        .bytes()
                        .all(|byte| byte.is_ascii_uppercase() || byte.is_ascii_digit() || byte == b'_')
                {
                    return Err(format!("line {number}: env name {name:?} is not an upper-case variable name"));
                }
                repo.env.push((name.to_string(), setting.to_string()));
            }
            _ => return Err(format!("line {number}: unknown field {key:?}")),
        }
    }
    if !is_name(&repo.name) {
        return Err(format!("line {number}: bad name {:?}", repo.name));
    }
    if !repo.url.starts_with("https://") {
        return Err(format!("line {number}: url must be https"));
    }
    if !is_commit(&repo.commit) {
        return Err(format!("line {number}: commit must be {COMMIT_HEX_CHARS} lowercase hex chars"));
    }
    if !is_relative(&repo.edit) || !repo.edit.ends_with(".rs") {
        return Err(format!("line {number}: edit must be a relative .rs path"));
    }
    if repo.siblings.iter().any(|sibling| sibling.dir == repo.name) {
        return Err(format!("line {number}: a sibling cannot share the repo's name"));
    }
    Ok(repo)
}

pub fn parse(text: &str) -> Fallible<Vec<Repo>> {
    let mut repos = Vec::new();
    for (index, line) in text.lines().enumerate() {
        if line.trim().is_empty() {
            continue;
        }
        repos.push(repo(index + 1, line)?);
    }
    repos.sort_by(|left, right| left.name.cmp(&right.name));
    for pair in repos.windows(2) {
        if pair[0].name == pair[1].name {
            return Err(format!("repo {:?} appears twice", pair[0].name));
        }
    }
    let mut dirs: Vec<&str> = repos.iter().map(|repo| repo.name.as_str()).collect();
    dirs.sort();
    for repo in &repos {
        for sibling in &repo.siblings {
            if dirs.binary_search(&sibling.dir.as_str()).is_ok() {
                return Err(format!("sibling dir {:?} collides with a repo name", sibling.dir));
            }
        }
    }
    assert!(repos.windows(2).all(|pair| pair[0].name < pair[1].name));
    Ok(repos)
}
