// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src"
// RUN: printf '[package]\nname="static_shorthand_callback"\nversion="0.1.0"\nedition="2021"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/good.rs" && cp "%t.dir/good.rs" "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: sed 's/fn apply(input: \&u8) -> u8/fn apply(input: \&u16) -> u16/' "%t.dir/good.rs" > "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && not env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1 2>&1 | %FileCheck "%s"
// RUN: sed 's/fn apply(/fn renamed(/' "%t.dir/good.rs" > "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && not env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1 2>&1 | %FileCheck "%s"
// CHECK: static initializer

type Callback = for<'a> fn(&'a u8) -> u8;

pub enum Mode {
    Disabled,
    Enabled,
}

pub struct Handler {
    pub labels: &'static [&'static str],
    pub mode: Mode,
    pub shared: bool,
    pub apply: Callback,
}

mod handlers {
    use super::{Handler, Mode};

    pub static HANDLER: Handler = Handler {
        labels: &["left", "right"],
        mode: Mode::Enabled,
        shared: true,
        apply,
    };

    fn apply(input: &u8) -> u8 {
        *input
    }
}

pub fn labels() -> &'static [&'static str] {
    handlers::HANDLER.labels
}

pub fn handler() -> &'static Handler {
    &handlers::HANDLER
}
