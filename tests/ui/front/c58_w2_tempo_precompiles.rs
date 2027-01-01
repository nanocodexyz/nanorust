// UNSUPPORTED: darwin
// RUN: rm -rf "%t" && mkdir -p "%t/app/src" "%t/app/libc/src"
// RUN: printf '[package]\nname="permission_probe"\nversion="0.1.0"\nedition="2021"\n[build-dependencies]\nlibc={path="libc"}\n' > "%t/app/Cargo.toml"
// RUN: printf '[package]\nname="libc"\nversion="0.1.0"\nedition="2021"\n' > "%t/app/libc/Cargo.toml"
// RUN: echo 'pub fn initial_mode() -> u32 { 0o451 }' > "%t/app/libc/src/lib.rs"
// RUN: grep -v '^//' "%s" > "%t/app/build.rs"
// RUN: echo 'pub fn lengths() -> [u8; 1] { [#[cfg(unix)] 1, #[cfg(not(unix))] 2] }' > "%t/app/src/lib.rs"
// RUN: ln -s probe "%t/app/link"
// RUN: cd "%t/app" && env PATH=/usr/bin:/bin NANORUST_HOME="%t/home" NANORUST_REMOTE=off %nanorust build -j 2 --target-dir "%t/out"
// RUN: stat -c %%a "%t/app/probe" | %FileCheck "%s"
// CHECK: 651

use std::collections::HashMap;
use std::ffi::OsStr;
use std::fmt::{self, Alignment};
use std::fs::{self, Permissions};
use std::os::unix::fs::PermissionsExt;
use std::path::Path;
use std::ptr::NonNull;

struct Align;

impl fmt::Display for Align {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match f.align() {
            Some(Alignment::Left) => "L",
            Some(Alignment::Right) => "R",
            Some(Alignment::Center) => "C",
            None => "N",
        })
    }
}

fn check_pointers() {
    let mut bytes = [1u8, 2];
    let first = NonNull::from(&mut bytes[0]);
    let second = NonNull::from(&mut bytes[1]);
    assert!(first == first);
    assert!(first != second);
    let short = NonNull::from(&bytes[..1]);
    let long = NonNull::from(&bytes[..]);
    assert!(short != long);
}

fn grant_owner_write(path: &Path) {
    let Ok(metadata) = fs::metadata(path) else {
        return;
    };
    let mut permissions = metadata.permissions();
    assert!(permissions.readonly());
    permissions.set_mode(permissions.mode() | 0o200);
    assert!(!permissions.readonly());
    fs::set_permissions(path, permissions).unwrap();
    assert!(metadata.permissions().readonly());
}

fn check_flags(flag: &OsStr) {
    let mut flags = HashMap::<Box<OsStr>, u32>::new();
    flags.entry(flag.into()).or_insert(17);
    assert_eq!(flags.get(flag).copied(), Some(17));
    assert!(flags.get(OsStr::new("-other")).is_none());
}

fn main() {
    let names = [
        #[cfg(unix)]
        "first",
        #[cfg(not(unix))]
        "disabled",
        "second",
        #[cfg(any())]
        "last",
    ];
    assert_eq!(names.len(), 2);
    assert_eq!(names[0], "first");
    assert_eq!(names[1], "second");
    let single = ("only", #[cfg(not(unix))] "other");
    assert_eq!(single.0, "only");
    check_pointers();
    assert_eq!(format!("{} {:<2} {:>2} {:^2}", Align, Align, Align, Align), "N L R C");
    check_flags(OsStr::new("-Wno-unused-parameter"));
    let path = Path::new("probe");
    fs::write(path, b"data").unwrap();
    let link = Path::new("link");
    assert!(link.symlink_metadata().unwrap().is_symlink());
    assert_eq!(link.metadata().unwrap().len(), 4);
    assert!(Path::new("missing").metadata().is_err());
    let mut permissions = Permissions::from_mode(libc::initial_mode());
    permissions.set_readonly(false);
    assert_eq!(permissions.mode(), 0o673);
    Permissions::set_readonly(&mut permissions, true);
    assert_eq!(permissions.mode(), 0o451);
    fs::set_permissions(path, permissions).unwrap();
    grant_owner_write(path);
    assert_eq!(fs::metadata(path).unwrap().permissions().mode() & 0o777, 0o651);
}
