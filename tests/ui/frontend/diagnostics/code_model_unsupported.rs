// RUN: not env NANORUST_NO_FALLBACK=1 %rustc --target x86_64-unknown-linux-gnu --edition=2024 --crate-type=lib -O -C code-model=large %backend --emit=obj -o "%t.large.o" "%s" 2>&1 | %FileCheck "%s" --check-prefix=LARGE
// RUN: not env NANORUST_NO_FALLBACK=1 %rustc --target x86_64-unknown-linux-gnu --edition=2024 --crate-type=lib -O -C code-model=medium %backend --emit=obj -o "%t.med.o" "%s" 2>&1 | %FileCheck "%s" --check-prefix=MEDIUM

// LARGE: nanorust: unsupported: x86_64 code model Large
// MEDIUM: nanorust: unsupported: x86_64 code model Medium

static DATA: u64 = 42;

#[unsafe(no_mangle)]
pub fn read_data() -> u64 {
    DATA
}
