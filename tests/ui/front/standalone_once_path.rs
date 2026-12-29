// UNSUPPORTED: darwin
// RUN: python3 -IB "%S/Inputs/once_path.py" %nanorust "%s"

use std::path::{Path, PathBuf};

const TAIL: [&str; 2] = ["second", "third"];

fn collect(dir: &Path, files: &mut Vec<PathBuf>) {
    files.push(dir.to_path_buf());
}

fn main() {
    let base = PathBuf::from(String::from("root"));
    let mut files = Vec::new();
    for name in std::iter::once("first").chain(TAIL) {
        let dir = base.join(name);
        collect(&dir, &mut files);
    }
}
