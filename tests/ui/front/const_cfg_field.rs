// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src" "%t.dir/empty"
// RUN: printf '[package]\nname="const_cfg_field"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH="%t.dir/empty" NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: "%t.dir/target/debug/const_cfg_field"

struct Entry {
    #[cfg(all())]
    name: &'static str,
    run: fn(u32) -> u32,
    extra: Option<fn(u32) -> u32>,
}

fn inc(n: u32) -> u32 {
    n + 1
}

const fn entry(name: &'static str, run: fn(u32) -> u32) -> Entry {
    #[cfg(any())]
    let _ = name;
    Entry {
        #[cfg(all())]
        name,
        #[cfg(any())]
        absent: 0,
        run,
        extra: None,
    }
}

const fn both(name: &'static str, run: fn(u32) -> u32) -> Entry {
    Entry { extra: Some(run), ..entry(name, inc) }
}

static TABLE: &[Entry] = &[entry("one", inc), both("two", inc)];

const DIRECT: Entry = Entry {
    #[cfg(all())]
    name: "direct",
    #[cfg(any())]
    absent: 0,
    run: inc,
    extra: None,
};

fn main() {
    assert!(DIRECT.name == "direct");
    assert!(TABLE[0].name == "one");
    assert!((TABLE[1].run)(41) == 42);
    assert!((TABLE[1].extra.unwrap())(3) == 4);
}
