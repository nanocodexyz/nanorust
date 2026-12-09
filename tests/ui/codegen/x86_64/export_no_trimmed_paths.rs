// RUN: mkdir -p "%t.home" "%t.ex" "%t.out"
// RUN: env NANORUST_HOME="%t.home" NANORUST_EXPORT="%t.ex" NANORUST_EXPORT_EXTERN=missing %rustc %backend --crate-name tiny --crate-type lib --emit=metadata,link --out-dir "%t.out" "%s"

pub fn f(x: u32) -> u32 {
    x.wrapping_mul(3)
}
