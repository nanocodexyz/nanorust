// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src"
// RUN: printf '[package]\nname="signed_signum"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: "%t.dir/target/debug/signed_signum"

fn direction(value: i32) -> i32 {
    value.signum()
}

struct Custom(i32);

impl Custom {
    fn signum(self) -> i32 {
        self.0
    }
}

fn main() {
    assert_eq!(direction(i32::MIN), -1);
    assert_eq!(direction(-17), -1);
    assert_eq!(direction(0), 0);
    assert_eq!(direction(19), 1);
    assert_eq!(direction(i32::MAX), 1);
    assert_eq!(i32::signum(-2), -1);
    assert_eq!(i8::MIN.signum(), -1);
    assert_eq!(i16::MAX.signum(), 1);
    assert_eq!(i64::MIN.signum(), -1);
    assert_eq!(isize::MAX.signum(), 1);
    assert_eq!(i128::MIN.signum(), -1);
    assert_eq!(0i128.signum(), 0);
    assert_eq!(i128::MAX.signum(), 1);
    assert_eq!(Custom(42).signum(), 42);
}
