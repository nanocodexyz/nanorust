use crate::testcmd::{TestOptions, TestReport, run_inputs};
use nanorust_backend::{OptLevel, Target, compile_module};
use nanorust_ir::{
    BinaryOp, Body, Data, DataId, DataInit, FuncId, FunctionBuilder, IntCC, Linkage, MemFlags, Module, Signature, Type, Visibility,
};
use nanorust_jit::archive::build_archive;
use nanorust_jit::testing::{ElfTestSuite, HashCache, IrTestSuite, TestCase};
use nanorust_jit::{ElfModule, Engine};
use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Instant;

const BENCH_TESTS: usize = 48;
const BENCH_REPEATS: usize = 7;
const EDITED_TEST: usize = 17;
const FIXTURE_FILE: &str = "fixture.rs";
const UNWIND_DROP_HITS: u64 = 100;

fn add_func(module: &mut Module, name: &str, sig: &Signature, linkage: Linkage, body: Body) -> FuncId {
    let id = module.declare_func(name, sig.clone(), linkage, Visibility::Default);
    module.funcs[id.index()].body = Some(body);
    id
}

fn add_data(module: &mut Module, name: &str, linkage: Linkage, mutable: bool, bytes: &[u8]) -> DataId {
    module.declare_data(Data {
        name: name.to_string(),
        linkage,
        visibility: Visibility::Default,
        align: 8,
        mutable,
        tls: false,
        section: None,
        init: Some(DataInit::Bytes {
            bytes: bytes.to_vec(),
            relocs: Vec::new(),
        }),
    })
}

fn checked_body(sig: &Signature, build: impl FnOnce(&mut FunctionBuilder) -> nanorust_ir::Value, expect: i64) -> Body {
    let mut b = FunctionBuilder::new(sig);
    let value = build(&mut b);
    let want = b.iconst(Type::I64, expect as u64 as u128);
    let bad = b.icmp(IntCC::Ne, value, want);
    let ok = b.create_block();
    let fail = b.create_block();
    b.brif(bad, fail, &[], ok, &[]);
    b.switch_to_block(fail);
    b.trap();
    b.switch_to_block(ok);
    if sig.returns.is_empty() {
        b.ret(&[]);
    } else {
        let zero = b.iconst(Type::I8, 0);
        b.ret(&[zero]);
    }
    b.seal_all_blocks();
    b.finish()
}

fn panic_body(sig: &Signature, panic_fn: FuncId, message: DataId, len: u64) -> Body {
    let mut b = FunctionBuilder::new(sig);
    let ptr = b.data_addr(message, 0);
    let n = b.iconst(Type::I64, u128::from(len));
    b.call(panic_fn, &[ptr, n], &[]);
    b.trap();
    b.seal_all_blocks();
    b.finish()
}

fn helper_body(sig: &Signature, extra: i64) -> Body {
    let mut b = FunctionBuilder::new(sig);
    let params = b.block_params(b.entry_block()).to_vec();
    let rhs = params.get(1).copied().unwrap_or(params[0]);
    let product = b.binary(BinaryOp::Imul, params[0], rhs);
    let k = b.iconst(Type::I64, extra as u64 as u128);
    let out = b.binary(BinaryOp::Iadd, product, k);
    b.ret(&[out]);
    b.seal_all_blocks();
    b.finish()
}

fn trap_body(sig: &Signature) -> Body {
    let mut b = FunctionBuilder::new(sig);
    b.trap();
    b.seal_all_blocks();
    b.finish()
}

fn const_body(sig: &Signature, value: u128) -> Body {
    let mut b = FunctionBuilder::new(sig);
    let v = b.iconst(Type::I8, value);
    b.ret(&[v]);
    b.seal_all_blocks();
    b.finish()
}

pub fn ir_test_module(helper_extra: i64) -> Module {
    let mut m = Module::new();
    let counter = add_data(&mut m, "ir_counter_cell", Linkage::Local, true, &41i64.to_le_bytes());
    let message = add_data(&mut m, "ir_boom_message", Linkage::Local, false, b"boom");
    let panic_sig = Signature::new(&[Type::Ptr, Type::I64], &[]);
    let panic_fn = m.declare_func("__nanorust_jit_panic", panic_sig, Linkage::Import, Visibility::Default);
    let helper_sig = Signature::new(&[Type::I64], &[Type::I64]);
    let helper = add_func(
        &mut m,
        "helper_square",
        &helper_sig,
        Linkage::Local,
        helper_body(&helper_sig, helper_extra),
    );
    let test_sig = Signature::new(&[], &[Type::I8]);
    let square = checked_body(
        &test_sig,
        |b| {
            let seven = b.iconst(Type::I64, 7);
            b.call(helper, &[seven], &[Type::I64])[0]
        },
        49,
    );
    add_func(&mut m, "test_square", &test_sig, Linkage::Export, square);
    let static_body = checked_body(
        &test_sig,
        |b| {
            let p = b.data_addr(counter, 0);
            let v = b.load(Type::I64, MemFlags::aligned(8), p, 0);
            let one = b.iconst(Type::I64, 1);
            let next = b.binary(BinaryOp::Iadd, v, one);
            b.store(MemFlags::aligned(8), next, p, 0);
            next
        },
        42,
    );
    add_func(&mut m, "test_static_counter", &test_sig, Linkage::Export, static_body);
    add_func(&mut m, "test_independent", &test_sig, Linkage::Export, const_body(&test_sig, 0));
    add_func(&mut m, "test_returns_failure", &test_sig, Linkage::Export, const_body(&test_sig, 3));
    add_func(&mut m, "test_should_panic_trap", &test_sig, Linkage::Export, trap_body(&test_sig));
    add_func(
        &mut m,
        "test_should_panic_hook",
        &test_sig,
        Linkage::Export,
        panic_body(&test_sig, panic_fn, message, 4),
    );
    add_func(
        &mut m,
        "test_unexpected_panic",
        &test_sig,
        Linkage::Export,
        panic_body(&test_sig, panic_fn, message, 4),
    );
    m
}

fn expect(cond: bool, what: impl FnOnce() -> String) -> Result<(), String> {
    if cond { Ok(()) } else { Err(what()) }
}

fn changed(before: &[TestCase], after: &[TestCase]) -> Vec<String> {
    let old: BTreeMap<&str, String> = before.iter().map(|case| (case.name.as_str(), case.reach.hex())).collect();
    after
        .iter()
        .filter(|case| old.get(case.name.as_str()) != Some(&case.reach.hex()))
        .map(|case| case.name.clone())
        .collect()
}

fn run_selected_ir(suite: &IrTestSuite, engine: &Engine, cache: &mut HashCache) -> Vec<(String, bool, String)> {
    let mut out = Vec::new();
    for (idx, case) in suite.tests().iter().enumerate() {
        if cache.needs_run(case) {
            let outcome = suite.run(engine, idx);
            cache.record(case, outcome.passed);
            out.push((outcome.name, outcome.passed, outcome.detail));
        }
    }
    out
}

pub fn verify_ir_tests() -> Result<String, String> {
    let started = Instant::now();
    let module = ir_test_module(0);
    let suite = IrTestSuite::discover(&module);
    expect(suite.tests().len() == 7, || {
        format!("expected 7 IR tests, found {}", suite.tests().len())
    })?;
    let engine = Engine::new(module).map_err(|e| format!("engine: {e}"))?;
    let mut cache = HashCache::default();
    let first = run_selected_ir(&suite, &engine, &mut cache);
    let verdicts: BTreeMap<&str, (bool, &str)> = first.iter().map(|(n, p, d)| (n.as_str(), (*p, d.as_str()))).collect();
    let want = [
        ("test_independent", true),
        ("test_returns_failure", false),
        ("test_should_panic_hook", true),
        ("test_should_panic_trap", true),
        ("test_square", true),
        ("test_static_counter", true),
        ("test_unexpected_panic", false),
    ];
    for (name, pass) in want {
        let got = verdicts.get(name).ok_or_else(|| format!("{name} did not run"))?;
        expect(got.0 == pass, || format!("{name}: expected pass={pass}, got {got:?}"))?;
    }
    expect(verdicts["test_unexpected_panic"].1.contains("boom"), || {
        format!("panic message lost: {}", verdicts["test_unexpected_panic"].1)
    })?;
    expect(verdicts["test_should_panic_trap"].1.contains("SIGILL"), || {
        format!("trap not reported: {}", verdicts["test_should_panic_trap"].1)
    })?;
    let rendered = cache.render();
    expect(HashCache::parse(&rendered) == cache, || {
        "cache text does not round-trip".to_string()
    })?;
    let again = IrTestSuite::discover(&ir_test_module(0));
    let rerun: Vec<&str> = again
        .tests()
        .iter()
        .filter(|case| cache.needs_run(case))
        .map(|case| case.name.as_str())
        .collect();
    expect(rerun == ["test_returns_failure", "test_unexpected_panic"], || {
        format!("unchanged rerun selected {rerun:?}")
    })?;
    let patched = ir_test_module(1);
    let helper = engine.func_id("helper_square").ok_or("helper_square missing")?;
    let patch_started = Instant::now();
    engine
        .patch_function(helper, patched.funcs[helper.index()].body.clone().ok_or("patched body")?)
        .map_err(|e| format!("patch: {e}"))?;
    let patched_suite = IrTestSuite::discover(&patched);
    let moved = changed(suite.tests(), patched_suite.tests());
    expect(moved == ["test_square"], || format!("patch changed hashes of {moved:?}"))?;
    let after_patch = run_selected_ir(&patched_suite, &engine, &mut cache);
    let patch_us = patch_started.elapsed().as_secs_f64() * 1e6;
    let square = after_patch
        .iter()
        .find(|r| r.0 == "test_square")
        .ok_or("test_square not rerun after patch")?;
    expect(!square.1 && square.2.contains("SIGILL"), || {
        format!("patched test_square should fail: {square:?}")
    })?;
    expect(after_patch.len() == 3, || format!("patch rerun ran {} tests", after_patch.len()))?;
    engine
        .patch_function(helper, ir_test_module(0).funcs[helper.index()].body.clone().ok_or("body")?)
        .map_err(|e| format!("patch back: {e}"))?;
    let restored = run_selected_ir(&IrTestSuite::discover(&ir_test_module(0)), &engine, &mut cache);
    let square = restored
        .iter()
        .find(|r| r.0 == "test_square")
        .ok_or("test_square not rerun after restore")?;
    expect(square.1, || format!("restored test_square should pass: {square:?}"))?;
    Ok(format!(
        "JIT_TEST_IR_OK tests=7 first_run={} unchanged_rerun={} patched_rerun={} patch_and_rerun_us={:.1} total_ms={:.2}",
        first.len(),
        rerun.len(),
        after_patch.len(),
        patch_us,
        started.elapsed().as_secs_f64() * 1e3
    ))
}

fn elf_objects(helper_extra: i64) -> Result<(Vec<u8>, Vec<u8>), String> {
    let mut tests = Module::new();
    let mul_sig = Signature::new(&[Type::I64, Type::I64], &[Type::I64]);
    let mul = tests.declare_func("elf_helper_mul", mul_sig, Linkage::Import, Visibility::Default);
    let counter = tests.declare_data(Data {
        name: "elf_counter".to_string(),
        linkage: Linkage::Import,
        visibility: Visibility::Default,
        align: 8,
        mutable: true,
        tls: false,
        section: None,
        init: None,
    });
    let message = add_data(&mut tests, "elf_fail_message", Linkage::Local, false, b"elf boom");
    let panic_sig = Signature::new(&[Type::Ptr, Type::I64], &[]);
    let panic_fn = tests.declare_func("__nanorust_jit_panic", panic_sig, Linkage::Import, Visibility::Default);
    let sig = Signature::new(&[], &[]);
    let mul_test = checked_body(
        &sig,
        |b| {
            let x = b.iconst(Type::I64, 6);
            let y = b.iconst(Type::I64, 7);
            b.call(mul, &[x, y], &[Type::I64])[0]
        },
        42,
    );
    add_func(&mut tests, "test_elf_mul", &sig, Linkage::Export, mul_test);
    let static_test = checked_body(
        &sig,
        |b| {
            let p = b.data_addr(counter, 0);
            let v = b.load(Type::I64, MemFlags::aligned(8), p, 0);
            let one = b.iconst(Type::I64, 1);
            let next = b.binary(BinaryOp::Iadd, v, one);
            b.store(MemFlags::aligned(8), next, p, 0);
            next
        },
        11,
    );
    add_func(&mut tests, "test_elf_static", &sig, Linkage::Export, static_test);
    add_func(&mut tests, "test_elf_should_panic_trap", &sig, Linkage::Export, trap_body(&sig));
    add_func(
        &mut tests,
        "test_elf_reports_failure",
        &sig,
        Linkage::Export,
        panic_body(&sig, panic_fn, message, 8),
    );
    let mut lib = Module::new();
    let lib_mul_sig = Signature::new(&[Type::I64, Type::I64], &[Type::I64]);
    add_func(
        &mut lib,
        "elf_helper_mul",
        &lib_mul_sig,
        Linkage::Export,
        helper_body(&lib_mul_sig, helper_extra),
    );
    add_func(
        &mut lib,
        "elf_helper_cold",
        &lib_mul_sig,
        Linkage::Export,
        helper_body(&lib_mul_sig, 5),
    );
    add_data(&mut lib, "elf_counter", Linkage::Export, true, &10i64.to_le_bytes());
    let a = compile_module(&tests, Target::X86_64Linux, OptLevel::Speed).map_err(|e| format!("compile tests: {e}"))?;
    let b = compile_module(&lib, Target::X86_64Linux, OptLevel::Speed).map_err(|e| format!("compile lib: {e}"))?;
    Ok((a, b))
}

fn unrelated_object() -> Result<Vec<u8>, String> {
    let mut m = Module::new();
    let sig = Signature::new(&[Type::I64], &[Type::I64]);
    add_func(&mut m, "elf_unrelated", &sig, Linkage::Export, helper_body(&sig, 9));
    compile_module(&m, Target::X86_64Linux, OptLevel::Speed).map_err(|e| format!("compile unrelated: {e}"))
}

pub fn verify_elf_tests() -> Result<String, String> {
    let started = Instant::now();
    let (tests_obj, lib_obj) = elf_objects(0)?;
    let other = unrelated_object()?;
    let archive = build_archive(
        &[("helpers.o", &lib_obj), ("unrelated.o", &other)],
        &[
            ("elf_helper_mul", 0),
            ("elf_helper_cold", 0),
            ("elf_counter", 0),
            ("elf_unrelated", 1),
        ],
    );
    let suite = ElfTestSuite::build(&[&tests_obj], &[&archive]).map_err(|e| format!("suite: {e}"))?;
    expect(suite.tests().len() == 4, || {
        format!("expected 4 ELF tests, found {}", suite.tests().len())
    })?;
    let stats = suite.stats();
    expect(stats.members_pulled == 1, || {
        format!("expected 1 archive member pulled, got {}", stats.members_pulled)
    })?;
    let mut cache = HashCache::default();
    let report = run_inputs(&[tests_obj.clone(), archive.clone()], &mut cache, &TestOptions::default())?;
    let want = [
        ("test_elf_mul", true),
        ("test_elf_reports_failure", false),
        ("test_elf_should_panic_trap", true),
        ("test_elf_static", true),
    ];
    for (name, pass) in want {
        let got = report.outcome(name).ok_or_else(|| format!("{name} did not run"))?;
        expect(got.passed == pass, || format!("{name}: expected pass={pass}, got {got:?}"))?;
    }
    expect(
        report
            .outcome("test_elf_reports_failure")
            .is_some_and(|o| o.detail.contains("elf boom")),
        || "ELF failure message lost".to_string(),
    )?;
    let unchanged = run_inputs(&[tests_obj.clone(), archive.clone()], &mut cache, &TestOptions::default())?;
    expect(unchanged.selected == 1, || {
        format!("unchanged ELF rerun selected {}", unchanged.selected)
    })?;
    let (_, lib_edit) = elf_objects(1)?;
    let edited = build_archive(
        &[("helpers.o", &lib_edit), ("unrelated.o", &other)],
        &[
            ("elf_helper_mul", 0),
            ("elf_helper_cold", 0),
            ("elf_counter", 0),
            ("elf_unrelated", 1),
        ],
    );
    let edited_suite = ElfTestSuite::build(&[&tests_obj], &[&edited]).map_err(|e| format!("edited suite: {e}"))?;
    let moved = changed(suite.tests(), edited_suite.tests());
    expect(moved == ["test_elf_mul"], || format!("archive edit changed hashes of {moved:?}"))?;
    let after = run_inputs(&[tests_obj.clone(), edited], &mut cache, &TestOptions::default())?;
    expect(after.selected == 2 && after.failed == 2, || {
        format!("edited rerun selected={} failed={}", after.selected, after.failed)
    })?;
    Ok(format!(
        "JIT_TEST_ELF_OK tests=4 members_pulled={} units={} first_selected={} unchanged_selected={} edited_selected={} total_ms={:.2}",
        stats.members_pulled,
        stats.units,
        report.selected,
        unchanged.selected,
        after.selected,
        started.elapsed().as_secs_f64() * 1e3
    ))
}

pub struct RustToolchain {
    rustc: String,
    libcore: PathBuf,
}

pub fn rust_toolchain(dir: &Path) -> Option<RustToolchain> {
    let rustc = std::env::var("RUSTC").unwrap_or_else(|_| "rustc".to_string());
    let out = Command::new(&rustc).arg("--print").arg("sysroot").current_dir(dir).output().ok()?;
    if !out.status.success() {
        return None;
    }
    let sysroot = String::from_utf8(out.stdout).ok()?;
    let libdir = Path::new(sysroot.trim()).join("lib/rustlib/x86_64-unknown-linux-gnu/lib");
    let libcore = fs::read_dir(&libdir)
        .ok()?
        .filter_map(Result::ok)
        .map(|entry| entry.path())
        .find(|path| {
            path.file_name()
                .and_then(|name| name.to_str())
                .is_some_and(|name| name.starts_with("libcore-") && name.ends_with(".rlib"))
        })?;
    Some(RustToolchain { rustc, libcore })
}

const FIXTURE_PRELUDE: &str = r#"#![no_std]
use core::fmt::Write;
use core::sync::atomic::{AtomicU64, Ordering};

unsafe extern "C-unwind" {
    fn __nanorust_jit_unwind(ptr: *const u8, len: usize) -> !;
}

struct Buf {
    bytes: [u8; 256],
    len: usize,
}

impl Write for Buf {
    fn write_str(&mut self, s: &str) -> core::fmt::Result {
        for &b in s.as_bytes() {
            if self.len < self.bytes.len() {
                self.bytes[self.len] = b;
                self.len += 1;
            }
        }
        Ok(())
    }
}

#[panic_handler]
fn on_panic(info: &core::panic::PanicInfo) -> ! {
    let mut buf = Buf { bytes: [0; 256], len: 0 };
    let _ = write!(buf, "{}", info.message());
    unsafe { __nanorust_jit_unwind(buf.bytes.as_ptr(), buf.len) }
}

#[unsafe(no_mangle)]
pub static HITS: AtomicU64 = AtomicU64::new(0);
static mut TABLE: [u64; 8] = [1, 2, 3, 4, 5, 6, 7, 8];

struct Guard(u64);

impl Drop for Guard {
    fn drop(&mut self) {
        HITS.fetch_add(self.0, Ordering::SeqCst);
    }
}

#[inline(never)]
fn fib(n: u64) -> u64 {
    if n < 2 { n } else { fib(n - 1) + fib(n - 2) }
}

#[inline(never)]
fn checksum(data: &[u64]) -> u64 {
    data.iter().fold(0xcbf2_9ce4_8422_2325, |h, &v| (h ^ v).wrapping_mul(0x0100_0000_01b3))
}

#[inline(never)]
fn sort_small(v: &mut [u32]) {
    v.sort_unstable();
}

#[inline(never)]
fn digits(n: u64) -> usize {
    let mut buf = Buf { bytes: [0; 256], len: 0 };
    let _ = write!(buf, "{n}");
    buf.len
}

#[unsafe(no_mangle)]
pub extern "C-unwind" fn test_should_panic_index() {
    let v = [1u8; 4];
    let i = core::hint::black_box(9usize);
    let _ = v[i];
}

#[unsafe(no_mangle)]
pub extern "C-unwind" fn test_should_panic_unwind_drop() {
    let _guard = Guard(100);
    let n = core::hint::black_box(3u64);
    if n > 1 {
        panic!("unwinding through jit frames {}", n);
    }
}
"#;

fn fib_value(n: u64) -> u64 {
    let (mut a, mut b) = (0u64, 1u64);
    for _ in 0..n {
        let next = a + b;
        a = b;
        b = next;
    }
    a
}

fn table_checksum() -> u64 {
    (1..=8u64).fold(0xcbf2_9ce4_8422_2325, |h, v| (h ^ v).wrapping_mul(0x0100_0000_01b3))
}

pub fn rust_fixture_source(tests: usize, edit: u64, failing: bool) -> String {
    let mut src = String::from(FIXTURE_PRELUDE);
    for idx in 0..tests {
        let shift = if idx == EDITED_TEST { edit } else { 0 };
        let name = format!("test_case_{idx:03}");
        let body = match idx % 5 {
            0 => {
                let n = 10 + (idx as u64 % 7) + shift;
                format!("    assert_eq!(fib({n}), {});", fib_value(n))
            }
            1 => {
                let seed = idx as u32 * 7 + shift as u32;
                format!(
                    "    let mut v = [{}u32, 3, {}, 1, {}, 8, 2];\n    sort_small(&mut v);\n    assert!(v.windows(2).all(|w| w[0] <= w[1]), \"unsorted\");",
                    seed % 13,
                    seed % 5,
                    seed % 11
                )
            }
            2 => {
                let n = 10u64.pow(idx as u32 % 9) + shift;
                format!("    assert_eq!(digits({n}), {});", n.to_string().len())
            }
            3 => format!(
                "    let before = HITS.load(Ordering::SeqCst);\n    {{ let _g = Guard({}); }}\n    assert_eq!(HITS.load(Ordering::SeqCst) - before, {});",
                idx as u64 + shift,
                idx as u64 + shift
            ),
            _ => format!(
                "    let table = unsafe {{ &*core::ptr::addr_of!(TABLE) }};\n    assert_eq!(checksum(table) ^ {shift}, {});",
                table_checksum() ^ shift
            ),
        };
        let _ = write!(src, "\n#[unsafe(no_mangle)]\npub extern \"C-unwind\" fn {name}() {{\n{body}\n}}\n");
    }
    if failing {
        src.push_str("\n#[unsafe(no_mangle)]\npub extern \"C-unwind\" fn test_reports_failure() {\n    assert_eq!(fib(5), 6, \"intentional failure {}\", 42);\n}\n");
    }
    src
}

pub fn compile_rust_fixture(toolchain: &RustToolchain, dir: &Path, name: &str, source: &str) -> Result<(PathBuf, f64), String> {
    let work = dir.join(name);
    fs::create_dir_all(&work).map_err(|e| format!("create {}: {e}", work.display()))?;
    let obj = work.join("fixture.o");
    fs::write(work.join(FIXTURE_FILE), source).map_err(|e| format!("write fixture: {e}"))?;
    let started = Instant::now();
    let out = Command::new(&toolchain.rustc)
        .current_dir(&work)
        .args([
            "--edition",
            "2024",
            "--crate-name",
            "fixture",
            "--crate-type=lib",
            "--emit=obj",
            "-C",
            "panic=unwind",
            "-C",
            "opt-level=1",
        ])
        .args(["-C", "debuginfo=0", "-C", "codegen-units=1", "-o"])
        .arg(&obj)
        .arg(FIXTURE_FILE)
        .output()
        .map_err(|e| format!("spawn rustc: {e}"))?;
    let ms = started.elapsed().as_secs_f64() * 1e3;
    if !out.status.success() {
        return Err(format!("rustc failed: {}", String::from_utf8_lossy(&out.stderr)));
    }
    Ok((obj, ms))
}

fn fixture_dir(tag: &str) -> Result<PathBuf, String> {
    let dir = std::env::temp_dir().join(format!("nanorust-jit-{tag}-{}", std::process::id()));
    fs::create_dir_all(&dir).map_err(|e| format!("create {}: {e}", dir.display()))?;
    Ok(dir)
}

pub fn verify_rust_unwind() -> Result<String, String> {
    let dir = fixture_dir("verify")?;
    let Some(toolchain) = rust_toolchain(&dir) else {
        let _ = fs::remove_dir_all(&dir);
        return Ok("JIT_TEST_RUST_SKIPPED reason=no_rustc".to_string());
    };
    let result = verify_rust_unwind_in(&toolchain, &dir);
    let _ = fs::remove_dir_all(&dir);
    result
}

fn verify_rust_unwind_in(toolchain: &RustToolchain, dir: &Path) -> Result<String, String> {
    let (obj_path, compile_ms) = compile_rust_fixture(toolchain, dir, "fixture", &rust_fixture_source(10, 0, true))?;
    let obj = fs::read(&obj_path).map_err(|e| format!("read fixture: {e}"))?;
    let core = fs::read(&toolchain.libcore).map_err(|e| format!("read libcore: {e}"))?;
    let started = Instant::now();
    let suite = ElfTestSuite::build(&[&obj], &[&core]).map_err(|e| format!("suite: {e}"))?;
    let all: Vec<usize> = (0..suite.tests().len()).collect();
    let module = suite.load(&all, &BTreeMap::new()).map_err(|e| format!("load: {e}"))?;
    expect(module.eh_frame_count() > 0, || "no .eh_frame registered".to_string())?;
    let hits = module.symbol_addr("HITS").ok_or("HITS static missing")? as *const u64;
    let mut outcomes = BTreeMap::new();
    for idx in 0..suite.tests().len() {
        let outcome = suite.run(&module, idx);
        outcomes.insert(outcome.name.clone(), outcome);
    }
    let elapsed_ms = started.elapsed().as_secs_f64() * 1e3;
    for (name, outcome) in &outcomes {
        let want = name != "test_reports_failure";
        expect(outcome.passed == want, || format!("{name}: expected pass={want}, got {outcome:?}"))?;
    }
    let failure = &outcomes["test_reports_failure"].detail;
    expect(failure.contains("intentional failure 42"), || {
        format!("assert message lost: {failure}")
    })?;
    let index = &outcomes["test_should_panic_index"].detail;
    expect(index.contains("index out of bounds"), || {
        format!("index panic message lost: {index}")
    })?;
    let drop_hits = unsafe { hits.read_volatile() };
    let guards: u64 = (0..10u64).filter(|idx| idx % 5 == 3).sum();
    expect(drop_hits == UNWIND_DROP_HITS + guards, || {
        format!(
            "expected {} drop hits (unwind cleanup ran), got {drop_hits}",
            UNWIND_DROP_HITS + guards
        )
    })?;
    Ok(format!(
        "JIT_TEST_RUST_OK tests={} eh_frames={} sections_loaded={} units={} unwind_drop_hits={} rustc_ms={:.1} jit_ms={:.2}",
        outcomes.len(),
        module.eh_frame_count(),
        module.stats().sections_loaded,
        suite.stats().units,
        drop_hits,
        compile_ms,
        elapsed_ms
    ))
}

fn median(mut values: Vec<f64>) -> f64 {
    values.sort_by(f64::total_cmp);
    values[values.len() / 2]
}

fn median_report(reports: Vec<TestReport>) -> TestReport {
    let mut reports = reports;
    reports.sort_by(|a, b| a.total_us.total_cmp(&b.total_us));
    reports.swap_remove(reports.len() / 2)
}

fn cli_ms(args: &[&str]) -> Result<f64, String> {
    let exe = std::env::current_exe().map_err(|e| format!("current exe: {e}"))?;
    let started = Instant::now();
    let out = Command::new(exe).args(args).output().map_err(|e| format!("spawn test: {e}"))?;
    let ms = started.elapsed().as_secs_f64() * 1e3;
    if !out.status.success() {
        return Err(format!(
            "nanorust-jit test failed: {}{}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        ));
    }
    Ok(ms)
}

pub fn bench_test_loop() -> Result<String, String> {
    let dir = fixture_dir("bench")?;
    let Some(toolchain) = rust_toolchain(&dir) else {
        let _ = fs::remove_dir_all(&dir);
        return Ok("TEST_BENCH_SKIPPED reason=no_rustc".to_string());
    };
    let result = bench_test_loop_in(&toolchain, &dir);
    let _ = fs::remove_dir_all(&dir);
    result
}

fn bench_test_loop_in(toolchain: &RustToolchain, dir: &Path) -> Result<String, String> {
    let (obj_path, compile_ms) = compile_rust_fixture(toolchain, dir, "suite", &rust_fixture_source(BENCH_TESTS, 0, false))?;
    let obj = fs::read(&obj_path).map_err(|e| format!("read fixture: {e}"))?;
    let core = fs::read(&toolchain.libcore).map_err(|e| format!("read libcore: {e}"))?;
    let inputs = vec![obj.clone(), core.clone()];
    let options = TestOptions::default();
    let mut cold = Vec::new();
    let mut seeded = HashCache::default();
    for _ in 0..BENCH_REPEATS {
        let mut cache = HashCache::default();
        cold.push(run_inputs(&inputs, &mut cache, &options)?);
        seeded = cache;
    }
    let cold = median_report(cold);
    expect(cold.failed == 0 && cold.selected == BENCH_TESTS + 2, || cold.summary())?;
    let mut unchanged = Vec::new();
    for _ in 0..BENCH_REPEATS {
        let mut cache = seeded.clone();
        unchanged.push(run_inputs(&inputs, &mut cache, &options)?);
    }
    let unchanged = median_report(unchanged);
    expect(unchanged.selected == 0, || unchanged.summary())?;
    let (edited_path, edit_compile_ms) = compile_rust_fixture(toolchain, dir, "edited", &rust_fixture_source(BENCH_TESTS, 1, false))?;
    let edited_obj = fs::read(&edited_path).map_err(|e| format!("read edited fixture: {e}"))?;
    let edited_inputs = vec![edited_obj, core.clone()];
    let mut incremental = Vec::new();
    for _ in 0..BENCH_REPEATS {
        let mut cache = seeded.clone();
        incremental.push(run_inputs(&edited_inputs, &mut cache, &options)?);
    }
    let incremental = median_report(incremental);
    expect(incremental.selected == 1 && incremental.failed == 0, || incremental.summary())?;
    let mut full = Vec::new();
    for _ in 0..BENCH_REPEATS {
        let started = Instant::now();
        let module =
            ElfModule::load_archives_and_objects(&[&obj], &[&core], &[], &BTreeMap::new()).map_err(|e| format!("full load: {e}"))?;
        full.push(started.elapsed().as_secs_f64() * 1e6);
        drop(module);
    }
    let full_us = median(full);
    let cache_path = dir.join("suite.cache");
    let obj_arg = obj_path.to_string_lossy().into_owned();
    let edit_arg = edited_path.to_string_lossy().into_owned();
    let core_arg = toolchain.libcore.to_string_lossy().into_owned();
    let cache_arg = cache_path.to_string_lossy().into_owned();
    let mut cli_cold = Vec::new();
    let mut cli_unchanged = Vec::new();
    let mut cli_incremental = Vec::new();
    for _ in 0..BENCH_REPEATS {
        let _ = fs::remove_file(&cache_path);
        cli_cold.push(cli_ms(&["test", &obj_arg, &core_arg, "--cache", &cache_arg, "--quiet"])?);
        cli_unchanged.push(cli_ms(&["test", &obj_arg, &core_arg, "--cache", &cache_arg, "--quiet"])?);
        let seeded_text = fs::read(&cache_path).map_err(|e| format!("read cache: {e}"))?;
        cli_incremental.push(cli_ms(&["test", &edit_arg, &core_arg, "--cache", &cache_arg, "--quiet"])?);
        fs::write(&cache_path, seeded_text).map_err(|e| format!("restore cache: {e}"))?;
    }
    Ok(format!(
        "TEST_BENCH_FIXTURE tests={} libcore_bytes={} object_bytes={} rustc_obj_ms={:.1} rustc_edit_ms={:.1}\n\
         TEST_BENCH_COLD {}\n\
         TEST_BENCH_UNCHANGED {}\n\
         TEST_BENCH_INCREMENTAL {}\n\
         TEST_BENCH_FULL_LOAD whole_members_load_us={:.1} reached_sections_load_us={:.1} ({:.1}x less)\n\
         TEST_BENCH_CLI cold_ms={:.2} unchanged_ms={:.2} one_test_edited_ms={:.2}",
        BENCH_TESTS + 2,
        core.len(),
        obj.len(),
        compile_ms,
        edit_compile_ms,
        cold.summary(),
        unchanged.summary(),
        incremental.summary(),
        full_us,
        cold.load_us,
        full_us / cold.load_us.max(1e-3),
        median(cli_cold),
        median(cli_unchanged),
        median(cli_incremental),
    ))
}
