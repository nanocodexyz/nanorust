use crate::Fallible;
use crate::corpus::{Repo, Sibling};
use crate::measure::quiet;
use std::path::{Path, PathBuf};
use std::process::Command;

pub const COMMENT_LINE: &str = "// nanorust-bench comment edit";
pub const EDIT_STATEMENT: &str = "    let _nanorust_bench_edit = 1u64;";
pub const FN_PREFIXES: [&str; 6] = ["pub ", "pub(crate) ", "pub(super) ", "const ", "async ", "unsafe "];

pub struct Checkout {
    pub source: PathBuf,
    pub worktree: PathBuf,
}

fn git(dir: &Path) -> Command {
    let mut command = Command::new("git");
    command
        .arg("-C")
        .arg(dir)
        .env("GIT_TERMINAL_PROMPT", "0")
        .env("GIT_ASKPASS", "true");
    command
}

fn pinned(dir: &Path, url: &str, commit: &str) -> Fallible<()> {
    if !dir.join(".git").exists() {
        let parent = dir.parent().expect("checkout dirs live under the work dir");
        std::fs::create_dir_all(parent).map_err(|error| format!("{}: {error}", parent.display()))?;
        let mut clone = Command::new("git");
        clone
            .args(["clone", "--quiet", url])
            .arg(dir)
            .env("GIT_TERMINAL_PROMPT", "0")
            .env("GIT_ASKPASS", "true");
        quiet(&mut clone)?;
    }
    let have = git(dir)
        .args(["cat-file", "-e", &format!("{commit}^{{commit}}")])
        .output()
        .map(|output| output.status.success());
    if !have.unwrap_or(false) {
        quiet(git(dir).args(["fetch", "--quiet", "origin", commit]))?;
    }
    quiet(git(dir).args([
        "-c",
        "advice.detachedHead=false",
        "checkout",
        "--quiet",
        "--force",
        "--detach",
        commit,
    ]))?;
    quiet(git(dir).args(["reset", "--quiet", "--hard", commit]))?;
    clean(dir)
}

fn worktree(source: &Path, dir: &Path, commit: &str) -> Fallible<()> {
    if !dir.join(".git").exists() {
        quiet(git(source).args(["worktree", "prune"]))?;
        quiet(
            git(source)
                .args(["worktree", "add", "--quiet", "--force", "--detach"])
                .arg(dir)
                .arg(commit),
        )?;
    }
    quiet(git(dir).args([
        "-c",
        "advice.detachedHead=false",
        "checkout",
        "--quiet",
        "--force",
        "--detach",
        commit,
    ]))?;
    quiet(git(dir).args(["reset", "--quiet", "--hard", commit]))?;
    clean(dir)
}

pub const CLEAN_ATTEMPTS: u64 = 5;
pub const CLEAN_RETRY_MS: u64 = 200;

fn status(dir: &Path) -> Result<String, String> {
    let output = git(dir)
        .args(["status", "--porcelain", "--untracked-files=no"])
        .output()
        .map_err(|error| format!("git status: {error}"))?;
    if !output.status.success() {
        return Err(format!(
            "git status in {}: {}",
            dir.display(),
            String::from_utf8_lossy(&output.stderr).trim()
        ));
    }
    Ok(String::from_utf8_lossy(&output.stdout).to_string())
}

pub fn clean(dir: &Path) -> Fallible<()> {
    let mut last = String::new();
    for attempt in 0..CLEAN_ATTEMPTS {
        match status(dir) {
            Ok(changes) if changes.is_empty() => return Ok(()),
            Ok(changes) => {
                last = changes.lines().next().unwrap_or("").to_string();
                if attempt + 1 == CLEAN_ATTEMPTS - 1 {
                    let _ = git(dir).args(["checkout", "--quiet", "--force", "HEAD"]).output();
                }
            }
            Err(error) => last = error,
        }
        std::thread::sleep(std::time::Duration::from_millis(CLEAN_RETRY_MS));
    }
    Err(format!("{} is not a clean checkout: {last}", dir.display()))
}

fn sibling_dirs(root: &Path, siblings: &[Sibling]) -> Vec<(PathBuf, Sibling)> {
    siblings.iter().map(|sibling| (root.join(&sibling.dir), sibling.clone())).collect()
}

fn clone_source(corpus_root: Option<&Path>, name: &str, url: &str) -> String {
    corpus_root
        .map(|root| root.join(name))
        .filter(|local| local.exists())
        .map(|local| local.to_string_lossy().into_owned())
        .unwrap_or_else(|| url.to_string())
}

pub fn prepare(work: &Path, repo: &Repo, corpus_root: Option<&Path>) -> Fallible<Checkout> {
    let sources = work.join("src");
    let worktrees = work.join("wt");
    let source = sources.join(&repo.name);
    let worktree_dir = worktrees.join(&repo.name);
    let repo_source = clone_source(corpus_root, &repo.name, &repo.url);
    pinned(&source, &repo_source, &repo.commit)?;
    worktree(&source, &worktree_dir, &repo.commit)?;
    for (dir, sibling) in sibling_dirs(&sources, &repo.siblings) {
        let sibling_source = clone_source(corpus_root, &sibling.dir, &sibling.url);
        pinned(&dir, &sibling_source, &sibling.commit)?;
        worktree(&dir, &worktrees.join(&sibling.dir), &sibling.commit)?;
    }
    let edit = source.join(&repo.edit);
    if !edit.is_file() {
        return Err(format!("edit file {} does not exist", edit.display()));
    }
    Ok(Checkout {
        source,
        worktree: worktree_dir,
    })
}

pub struct Edit {
    path: PathBuf,
    original: Vec<u8>,
}

fn fn_header(line: &str) -> bool {
    let mut rest = line.trim();
    if !rest.ends_with('{') || rest.contains(';') || rest.contains('$') {
        return false;
    }
    while let Some(prefix) = FN_PREFIXES.iter().find(|prefix| rest.starts_with(**prefix)) {
        rest = &rest[prefix.len()..];
    }
    rest.starts_with("fn ")
}

fn body_line(text: &str) -> Option<usize> {
    text.lines().position(fn_header)
}

impl Edit {
    pub fn check(source: &Path, relative: &str) -> Fallible<()> {
        let path = source.join(relative);
        let text = std::fs::read_to_string(&path).map_err(|error| format!("edit {}: {error}", path.display()))?;
        match body_line(&text) {
            Some(_) => Ok(()),
            None => Err(format!("edit file {} has no single-line fn header ending in {{", path.display())),
        }
    }

    pub fn comment(source: &Path, relative: &str) -> Fallible<Edit> {
        let path = source.join(relative);
        let original = std::fs::read(&path).map_err(|error| format!("edit {}: {error}", path.display()))?;
        let mut edited = original.clone();
        if !edited.ends_with(b"\n") {
            edited.push(b'\n');
        }
        edited.extend_from_slice(COMMENT_LINE.as_bytes());
        edited.push(b'\n');
        std::fs::write(&path, &edited).map_err(|error| format!("edit {}: {error}", path.display()))?;
        Ok(Edit { path, original })
    }

    pub fn apply(source: &Path, relative: &str) -> Fallible<Edit> {
        let path = source.join(relative);
        let original = std::fs::read(&path).map_err(|error| format!("edit {}: {error}", path.display()))?;
        let text = String::from_utf8(original.clone()).map_err(|_| format!("edit {} is not UTF-8", path.display()))?;
        let line = body_line(&text).ok_or_else(|| format!("edit {} has no fn body line", path.display()))?;
        let mut edited = String::with_capacity(text.len() + EDIT_STATEMENT.len() + 1);
        for (index, piece) in text.split_inclusive('\n').enumerate() {
            edited.push_str(piece);
            if index == line {
                if !piece.ends_with('\n') {
                    edited.push('\n');
                }
                edited.push_str(EDIT_STATEMENT);
                edited.push('\n');
            }
        }
        assert!(edited.len() > text.len());
        std::fs::write(&path, edited.as_bytes()).map_err(|error| format!("edit {}: {error}", path.display()))?;
        Ok(Edit { path, original })
    }

    pub fn revert(self) -> Fallible<()> {
        std::fs::write(&self.path, &self.original).map_err(|error| format!("revert {}: {error}", self.path.display()))
    }
}

pub fn remove(dir: &Path) -> Fallible<()> {
    let version = dir.join("version");
    if version.is_file() {
        let _ = std::fs::remove_file(&version);
    }
    let started = std::time::Instant::now();
    let mut delay = std::time::Duration::from_millis(10);
    loop {
        match std::fs::remove_dir_all(dir) {
            Ok(()) => return Ok(()),
            Err(error) if error.kind() == std::io::ErrorKind::NotFound => return Ok(()),
            Err(error)
                if error.kind() == std::io::ErrorKind::DirectoryNotEmpty && started.elapsed() < std::time::Duration::from_secs(10) =>
            {
                std::thread::sleep(delay);
                delay = (delay * 2).min(std::time::Duration::from_millis(100));
            }
            Err(error) => return Err(format!("remove {}: {error}", dir.display())),
        }
    }
}
