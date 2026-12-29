// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src" "%t.dir/output" && test -c /dev/full
// RUN: printf '[package]\nname="standalone_fs_io"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/main.rs"
// RUN: printf '\377\000\200A' > "%t.dir/input.bin" && head -c 8192 /dev/zero >> "%t.dir/input.bin" && printf 'B\000\376' >> "%t.dir/input.bin"
// RUN: printf 'λ\000tail\n' > "%t.dir/text.order" && printf 'x\000\377' > "%t.dir/expected.bin"
// RUN: cd "%t.dir" && /usr/bin/env -i PATH=/nonexistent HOME="%t.dir" NANORUST_REMOTE=off %nanorust run --standalone --jit
// RUN: cd "%t.dir" && cmp input.bin output/copy.bin && cmp text.order output/script.ld && cmp expected.bin output/short.bin && test ! -s output/empty && test -f output/empty
// RUN: mv "%t.dir/output" "%t.dir/jit" && mkdir "%t.dir/output"
// RUN: cd "%t.dir" && /usr/bin/env -i PATH=/nonexistent HOME="%t.dir" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build --standalone -j 1
// RUN: cd "%t.dir" && ./target/debug/standalone_fs_io && diff -r jit output
// RUN: cd "%t.dir" && mv output elf && mkdir output && mv src/main.rs build.rs && printf 'fn main() {}\n' > src/main.rs
// RUN: cd "%t.dir" && /usr/bin/env -i PATH=/nonexistent HOME="%t.dir" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build --standalone -j 1 --target-dir script-target
// RUN: cd "%t.dir" && diff -r jit output

use std::{fs, path::Path};

fn main() {
    let input = Path::new(".").join("input.bin");
    let bytes = fs::read(&input).expect("read binary");
    assert!(bytes.len() == 8199);
    let data = bytes.as_slice();
    assert!(data[0] == 255 && data[1] == 0 && data[2] == 128 && data[3] == b'A');
    assert!(data[8196] == b'B' && data[8197] == 0 && data[8198] == 254);
    assert!(fs::read_to_string(input).is_err());
    fs::write("output/copy.bin", bytes).expect("write vector");

    let out = String::from("output");
    let text = fs::read_to_string(Path::new(".").join("text.order")).expect("read text");
    assert!(text.len() == 8 && text.as_bytes()[2] == 0);
    fs::write(Path::new(&out).join("script.ld"), text).expect("write owned string");
    let script = Path::new("output/script.ld");
    let saved = fs::read_to_string(script).unwrap();
    assert!(saved.as_str() == "λ\0tail\n");

    let short = String::from("output/short.bin");
    fs::write(&short, &saved).unwrap();
    fs::write(&short, b"x\0\xff").unwrap();
    let shortened = fs::read(short).unwrap();
    assert!(shortened.len() == 3);
    let empty = Path::new("output/empty");
    fs::write(empty, shortened.as_slice()).unwrap();
    assert!(fs::read(empty).unwrap().len() == 3);
    fs::write(empty, "").unwrap();
    assert!(fs::read_to_string(empty).unwrap().is_empty());

    assert!(fs::read("missing").is_err());
    assert!(fs::read_to_string("missing").is_err());
    assert!(fs::read(".").is_err());
    assert!(fs::write(".", "bad").is_err());
    assert!(fs::write("missing/child", "").is_err());
    assert!(fs::write("/dev/full", "bad").is_err());
    assert!(fs::read("input.bin\0suffix").is_err());
    assert!(fs::write("input.bin\0suffix", "bad").is_err());
}
