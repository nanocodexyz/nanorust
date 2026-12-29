// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src"
// RUN: printf '[package]\nname="owned_field_pattern"\nversion="0.1.0"\nedition="2021"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: echo 'impl Drop for Packet { fn drop(&mut self) {} }' >> "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && not env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1 2>&1 | %FileCheck "%s"
// CHECK: move out of a field or element

pub struct Packet {
    pub first: String,
    pub next: Option<String>,
    pub last: String,
}

pub async fn direct(p: Packet, tail: String) -> usize {
    drop(p.first);
    std::future::pending::<()>().await;
    p.last.len() + tail.len()
}

pub async fn pattern(p: Packet) -> usize {
    if let Some(value) = p.next {
        drop(value);
    }
    std::future::pending::<()>().await;
    p.first.len()
}

pub fn capture(p: Packet) {
    drop(async move {
        std::future::pending::<()>().await;
        drop(p.first);
        std::future::pending::<()>().await;
        drop(p.last);
    });
}

pub fn cancel(p: Packet, other: Packet, tail: String) {
    drop(direct(p, tail));
    drop(pattern(other));
}
