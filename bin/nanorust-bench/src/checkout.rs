use crate::Fallible;
use crate::corpus::{Repo, Sibling};
use crate::measure::quiet;
use std::path::{Path, PathBuf};
use std::process::Command;

pub const EDIT_LINE: &str = "#[allow(dead_code)] fn nanorust_bench_edit() -> u64 { 1 }";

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

pub fn clean(dir: &Path) -> Fallible<()> {
    let output = git(dir)
        .args(["status", "--porcelain", "--untracked-files=no"])
        .output()
        .map_err(|error| format!("git status: {error}"))?;
    if !output.status.success() || !output.stdout.is_empty() {
        return Err(format!("{} is not a clean checkout", dir.display()));
    }
    Ok(())
}

fn sibling_dirs(root: &Path, siblings: &[Sibling]) -> Vec<(PathBuf, Sibling)> {
    siblings.iter().map(|sibling| (root.join(&sibling.dir), sibling.clone())).collect()
}

pub fn prepare(work: &Path, repo: &Repo) -> Fallible<Checkout> {
    let sources = work.join("src");
    let worktrees = work.join("wt");
    let source = sources.join(&repo.name);
    let worktree_dir = worktrees.join(&repo.name);
    pinned(&source, &repo.url, &repo.commit)?;
    worktree(&source, &worktree_dir, &repo.commit)?;
    for (dir, sibling) in sibling_dirs(&sources, &repo.siblings) {
        pinned(&dir, &sibling.url, &sibling.commit)?;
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

impl Edit {
    pub fn apply(source: &Path, relative: &str) -> Fallible<Edit> {
        let path = source.join(relative);
        let original = std::fs::read(&path).map_err(|error| format!("edit {}: {error}", path.display()))?;
        let mut edited = original.clone();
        if !edited.ends_with(b"\n") {
            edited.push(b'\n');
        }
        edited.extend_from_slice(EDIT_LINE.as_bytes());
        edited.push(b'\n');
        std::fs::write(&path, &edited).map_err(|error| format!("edit {}: {error}", path.display()))?;
        Ok(Edit { path, original })
    }

    pub fn revert(self) -> Fallible<()> {
        std::fs::write(&self.path, &self.original).map_err(|error| format!("revert {}: {error}", self.path.display()))
    }
}

pub fn remove(dir: &Path) -> Fallible<()> {
    match std::fs::remove_dir_all(dir) {
        Ok(()) => Ok(()),
        Err(error) if error.kind() == std::io::ErrorKind::NotFound => Ok(()),
        Err(error) => Err(format!("remove {}: {error}", dir.display())),
    }
}
