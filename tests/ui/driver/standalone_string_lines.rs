// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src"
// RUN: printf '[package]\nname="standalone_string_lines"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent HOME="%t.dir" NANORUST_REMOTE=off %nanorust run --standalone --jit

use std::fmt::Write as _;

fn main() {
    assert!("".lines().next().is_none());
    let mut lines = "\nλ\r\n\r\r\nend\r".lines();
    assert!(lines.next().unwrap() == "");
    assert!(lines.next().unwrap() == "λ");
    assert!(lines.next().unwrap() == "\r");
    assert!(lines.next().unwrap() == "end\r");
    assert!(lines.next().is_none());
    assert!(lines.next().is_none());
    assert!("a\n\n".lines().count() == 2);
    assert!(" \t\n\r\u{85}\u{a0}\u{1680}\u{200a}\u{2028}\u{2029}\u{202f}\u{205f}\u{3000}".trim().is_empty());
    assert!("\u{200b}λ\u{feff}".trim() == "\u{200b}λ\u{feff}");
    assert!("\u{2000}λ\u{2001}".trim_start() == "λ\u{2001}");
    assert!("\u{2000}λ\u{2001}".trim_end() == "\u{2000}λ");
    assert!("💡λ".starts_with('💡'));
    assert!(!"💡λ".starts_with('💢'));
    assert!("λx".starts_with("λ"));
    assert!(!"λ".starts_with("λx"));
    assert!("".starts_with(""));
    assert!(!"".starts_with('#'));
    let order = String::from("\u{a0}# ignore\r\n \n λ.a\u{2003}\r\nx\0y\n\t💡\u{3000}");
    let mut out = String::new();
    for name in order.lines().map(str::trim).filter(|line| !line.is_empty() && !line.starts_with('#')) {
        writeln!(out, "<{name}>:{name}").unwrap();
    }
    assert!(out.as_str() == "<λ.a>:λ.a\n<x\0y>:x\0y\n<💡>:💡\n");
    let mut lengths = "a\nλ\nxyz\n".lines().map(|line| line.len()).filter(|len| *len > 1);
    assert!(lengths.next().unwrap() == 2);
    assert!(lengths.next().unwrap() == 3);
    assert!(lengths.next().is_none());
    let mut calls = 0;
    {
        let mut lazy = "a\nb\nc".lines().map(|line| {
            calls += 1;
            line.len()
        });
        assert!(lazy.next().unwrap() == 1);
    }
    assert!(calls == 1);
}
