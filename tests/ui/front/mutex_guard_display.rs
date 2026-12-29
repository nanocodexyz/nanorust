// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src" "%t.dir/empty"
// RUN: printf '[package]\nname="mutex_guard_display"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH="%t.dir/empty" NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: "%t.dir/target/debug/mutex_guard_display"

use std::fmt;
use std::sync::Mutex;

struct Label(u32);

impl fmt::Display for Label {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(out, "id={}", self.0)
    }
}

fn main() {
    let text = Mutex::new(String::from("π"));
    {
        let mut guard = text.lock().unwrap();
        assert!(format!("replay: {guard}") == "replay: π");
        guard.push('!');
        assert!(format!("[{:>4}]", &guard) == "[  π!]");
    }
    assert!(format!("{}", text.lock().unwrap()) == "π!");
    let borrowed = Mutex::new("borrowed");
    assert!(format!("{}", borrowed.lock().unwrap()) == "borrowed");
    let label = Mutex::new(Label(42));
    let guard = label.lock().unwrap();
    assert!(format!("({guard})") == "(id=42)");
}
