use crate::testcmd::{TestOptions, TestReport, run_inputs};
use nanorust_backend::{OptLevel, Target, compile_module};
use nanorust_ir::{
    BinaryOp, Body, Data, DataId, DataInit, FuncId, FunctionBuilder, IntCC, Linkage, MemFlags, Module, Signature, Type, Visibility,
};
use nanorust_jit::archive::build_archive;
use nanorust_jit::testing::{ElfTestSession, ElfTestSuite, HashCache, IrTestSuite, TestCase};
use nanorust_jit::{ElfModule, Engine};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::Mutex;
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
    libstd_so: Option<PathBuf>,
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
    let libstd_so = fs::read_dir(&libdir).ok().and_then(|entries| {
        entries.filter_map(Result::ok).map(|entry| entry.path()).find(|path| {
            path.file_name()
                .and_then(|name| name.to_str())
                .is_some_and(|name| name.starts_with("libstd-") && name.ends_with(".so"))
        })
    });
    Some(RustToolchain { rustc, libcore, libstd_so })
}

static INIT_FINI_LOG: Mutex<Vec<u64>> = Mutex::new(Vec::new());

extern "C" fn record_init_fini_event(tag: u64) {
    INIT_FINI_LOG.lock().expect("log lock").push(tag);
}

fn compile_c_obj(dir: &Path, name: &str, src: &str) -> Result<Vec<u8>, String> {
    let c_path = dir.join(format!("{name}.c"));
    let o_path = dir.join(format!("{name}.o"));
    fs::write(&c_path, src).map_err(|e| format!("write {name}.c: {e}"))?;
    let out = Command::new("cc")
        .args(["-c", "-fPIC", "-O2", "-o"])
        .arg(&o_path)
        .arg(&c_path)
        .output()
        .map_err(|e| format!("spawn cc: {e}"))?;
    if !out.status.success() {
        return Err(format!("cc {name}.c failed: {}", String::from_utf8_lossy(&out.stderr)));
    }
    fs::read(&o_path).map_err(|e| format!("read {name}.o: {e}"))
}

fn compile_asm_obj(dir: &Path, name: &str, src: &str) -> Result<Vec<u8>, String> {
    let s_path = dir.join(format!("{name}.s"));
    let o_path = dir.join(format!("{name}.o"));
    fs::write(&s_path, src).map_err(|e| format!("write {name}.s: {e}"))?;
    let out = Command::new("cc")
        .args(["-c", "-o"])
        .arg(&o_path)
        .arg(&s_path)
        .output()
        .map_err(|e| format!("spawn cc asm: {e}"))?;
    if !out.status.success() {
        return Err(format!("cc {name}.s failed: {}", String::from_utf8_lossy(&out.stderr)));
    }
    fs::read(&o_path).map_err(|e| format!("read {name}.o: {e}"))
}

fn rustc_std_test_source() -> String {
    let attr = format!("#[{}]", "test");
    format!(
        "use std::cell::RefCell;\n         thread_local! {{\n             static ACC: RefCell<i64> = const {{ RefCell::new(100) }};\n         }}\n         fn compute(x: i64) -> i64 {{ x * 3 + 7 }}\n         {attr}\n         fn test_std_vec_fmt() {{\n             let vals: Vec<i64> = (1..=5).map(compute).collect();\n             let sum: i64 = vals.iter().sum();\n             let msg = format!(\"sum={{}}\", sum);\n             assert_eq!(msg, \"sum=80\");\n         }}\n         {attr}\n         fn test_std_tls_tpoff() {{\n             ACC.with(|c| {{\n                 *c.borrow_mut() += 23;\n                 assert_eq!(*c.borrow(), 123);\n             }});\n         }}\n"
    )
}

pub fn verify_elf_real_world() -> Result<String, String> {
    let dir = fixture_dir("realworld")?;
    let result = verify_elf_real_world_in(&dir);
    let _ = fs::remove_dir_all(&dir);
    result
}

fn verify_elf_real_world_in(dir: &Path) -> Result<String, String> {
    let tls_c = r#"
__thread long tls_ie __attribute__((tls_model("initial-exec"))) = 11;
__thread long tls_le __attribute__((tls_model("local-exec"))) = 22;
__thread long tls_gd __attribute__((tls_model("global-dynamic"))) = 33;
__thread long tls_ld __attribute__((tls_model("local-dynamic"))) = 44;
long tls_roundtrip(long delta) {
    tls_ie += delta;
    tls_le += delta;
    tls_gd += delta;
    tls_ld += delta;
    return tls_ie + tls_le + tls_gd + tls_ld;
}
"#;
    let tls_obj = compile_c_obj(dir, "tls_models", tls_c)?;
    let tls_mod = ElfModule::load(&tls_obj).map_err(|e| format!("load tls_models: {e}"))?;
    let t1 = tls_mod.call_i64("tls_roundtrip", &[1]).map_err(|e| format!("tls call 1: {e}"))?;
    let t2 = tls_mod.call_i64("tls_roundtrip", &[2]).map_err(|e| format!("tls call 2: {e}"))?;
    expect(t1 == 114 && t2 == 122, || format!("TLS mismatch: t1={t1} t2={t2}"))?;

    let init_fini_c = r#"
extern void record_init_fini_event(unsigned long tag);
__attribute__((constructor(101))) static void c1(void) { record_init_fini_event(1); }
__attribute__((constructor(200))) static void c2(void) { record_init_fini_event(2); }
__attribute__((constructor)) static void c3(void) { record_init_fini_event(3); }
__attribute__((destructor(101))) static void d1(void) { record_init_fini_event(10); }
__attribute__((destructor(200))) static void d2(void) { record_init_fini_event(20); }
__attribute__((destructor)) static void d3(void) { record_init_fini_event(30); }
long alive_check(void) { return 77; }
"#;
    let init_obj = compile_c_obj(dir, "init_fini", init_fini_c)?;
    INIT_FINI_LOG.lock().expect("log lock").clear();
    let mut custom = BTreeMap::new();
    custom.insert("record_init_fini_event".to_string(), record_init_fini_event as *const () as usize);
    let (inits, finis) = {
        let m = ElfModule::load_with_symbols(&init_obj, &custom).map_err(|e| format!("load init_fini: {e}"))?;
        let alive = m.call_i64("alive_check", &[]).map_err(|e| format!("alive_check: {e}"))?;
        expect(alive == 77, || format!("alive_check={alive}"))?;
        let during = INIT_FINI_LOG.lock().expect("log lock").clone();
        expect(during == [1, 2, 3], || format!("init order mismatch: {during:?}"))?;
        (m.stats().init_fns_run, m.stats().fini_fns_registered)
    };
    let after = INIT_FINI_LOG.lock().expect("log lock").clone();
    expect(after == [1, 2, 3, 30, 20, 10], || format!("init/fini order mismatch: {after:?}"))?;

    let comdat_a = compile_asm_obj(
        dir,
        "comdat_a",
        ".section .text.shared_fn,\"axG\",@progbits,shared_grp,comdat\n         .globl shared_fn\n         .type shared_fn,@function\n         shared_fn:\n         mov $42, %rax\n         ret\n         .size shared_fn, .-shared_fn\n         .section .text.override_me,\"ax\",@progbits\n         .weak override_me\n         .type override_me,@function\n         override_me:\n         mov $1, %rax\n         ret\n         .size override_me, .-override_me\n",
    )?;
    let comdat_b = compile_asm_obj(
        dir,
        "comdat_b",
        ".section .text.shared_fn,\"axG\",@progbits,shared_grp,comdat\n         .globl shared_fn\n         .type shared_fn,@function\n         shared_fn:\n         mov $99, %rax\n         ret\n         .size shared_fn, .-shared_fn\n         .section .text.override_me,\"ax\",@progbits\n         .globl override_me\n         .type override_me,@function\n         override_me:\n         mov $58, %rax\n         ret\n         .size override_me, .-override_me\n         .section .text.call_both,\"ax\",@progbits\n         .globl call_both\n         .type call_both,@function\n         call_both:\n         sub $8, %rsp\n         call shared_fn@PLT\n         push %rax\n         call override_me@PLT\n         pop %rcx\n         add %rcx, %rax\n         add $8, %rsp\n         ret\n         .size call_both, .-call_both\n",
    )?;
    let comdat_mod = ElfModule::load_objects(&[&comdat_a, &comdat_b], &BTreeMap::new()).map_err(|e| format!("load comdat: {e}"))?;
    let both = comdat_mod.call_i64("call_both", &[]).map_err(|e| format!("call_both: {e}"))?;
    expect(both == 100 && comdat_mod.stats().comdat_discarded > 0, || {
        format!(
            "comdat/weak mismatch: both={both} discarded={}",
            comdat_mod.stats().comdat_discarded
        )
    })?;

    let (tests_obj, lib_obj) = elf_objects(0)?;
    let (_, lib_obj_edited) = elf_objects(1)?;
    let mut session = ElfTestSession::new(&[("tests.o", &tests_obj), ("lib.o", &lib_obj)], &[], &[], &BTreeMap::new())
        .map_err(|e| format!("session new: {e}"))?;
    let init_outcomes = session.run_all(None);
    expect(
        init_outcomes.iter().find(|o| o.name == "test_elf_mul").is_some_and(|o| o.passed),
        || "initial session test_elf_mul failed".to_string(),
    )?;
    let changed = BTreeSet::from(["elf_helper_mul".to_string()]);
    let hp = session
        .patch_and_run_affected(&lib_obj_edited, &changed, Some("test_elf_mul"))
        .map_err(|e| format!("hot-patch: {e}"))?;
    expect(hp.affected == 1 && hp.outcomes.len() == 1 && !hp.outcomes[0].passed, || {
        format!("hot-patch did not observe edited helper: {hp:?}")
    })?;
    let hp_restore = session
        .patch_and_run_affected(&lib_obj, &changed, Some("test_elf_mul"))
        .map_err(|e| format!("hot-patch restore: {e}"))?;
    expect(
        hp_restore.affected == 1 && hp_restore.outcomes.len() == 1 && hp_restore.outcomes[0].passed,
        || format!("hot-patch restore failed: {hp_restore:?}"),
    )?;

    let mut std_tests_ok = 0usize;
    if let Some(tc) = rust_toolchain(dir)
        && let Some(libstd_so) = tc.libstd_so
    {
        let rs_path = dir.join("std_crate.rs");
        let obj_path = dir.join("std_crate.o");
        fs::write(&rs_path, rustc_std_test_source()).map_err(|e| format!("write std_crate.rs: {e}"))?;
        let out = Command::new(&tc.rustc)
            .current_dir(dir)
            .args([
                "--edition",
                "2024",
                "--test",
                "-C",
                "prefer-dynamic",
                "--emit=obj",
                "-C",
                "debuginfo=0",
                "-o",
            ])
            .arg(&obj_path)
            .arg(&rs_path)
            .output()
            .map_err(|e| format!("spawn rustc std test: {e}"))?;
        if !out.status.success() {
            return Err(format!("rustc std test failed: {}", String::from_utf8_lossy(&out.stderr)));
        }
        let std_obj = fs::read(&obj_path).map_err(|e| format!("read std_crate.o: {e}"))?;
        let suite =
            ElfTestSuite::build_with_options(&[("std_crate.o", &std_obj)], &[], &[libstd_so]).map_err(|e| format!("std suite: {e}"))?;
        expect(suite.tests().len() == 2, || {
            format!("expected 2 rustc --test funcs, found {}", suite.tests().len())
        })?;
        let all: Vec<usize> = (0..suite.tests().len()).collect();
        let m = suite.load(&all, &BTreeMap::new()).map_err(|e| format!("std load: {e}"))?;
        for idx in 0..suite.tests().len() {
            let o = suite.run(&m, idx);
            expect(o.passed, || format!("rustc --test {} failed: {}", o.name, o.detail))?;
            std_tests_ok += 1;
        }
    }
    Ok(format!(
        "ELF_REALWORLD_OK tls=4models init_fns={inits} fini_fns={finis} comdat_discarded={} hotpatch_us={:.1} rustc_std_tests={std_tests_ok}",
        comdat_mod.stats().comdat_discarded,
        hp_restore.patch_us
    ))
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
    let edited_obj_hp = fs::read(&edited_path).map_err(|e| format!("read edited fixture: {e}"))?;
    let mut hp_session = ElfTestSession::new(&[("suite.o", &obj)], &[("libcore.rlib", &core)], &[], &BTreeMap::new())
        .map_err(|e| format!("hp session: {e}"))?;
    let _ = hp_session.run_all(None);
    let edited_sym = BTreeSet::from([format!("test_case_{EDITED_TEST:03}")]);
    let mut hp_patch_us = Vec::new();
    let mut hp_total_us = Vec::new();
    for step in 0..BENCH_REPEATS {
        let bytes = if step % 2 == 0 { &edited_obj_hp } else { &obj };
        let rep = hp_session
            .patch_and_run_affected(bytes, &edited_sym, None)
            .map_err(|e| format!("hp bench: {e}"))?;
        expect(rep.affected == 1 && rep.outcomes.iter().all(|o| o.passed), || {
            format!("hp bench unexpected result: {rep:?}")
        })?;
        hp_patch_us.push(rep.patch_us);
        hp_total_us.push(rep.patch_us + rep.run_us);
    }
    let mut rustc_std_line = String::new();
    if let Some(libstd_so) = toolchain.libstd_so.clone() {
        let rs_path = dir.join("bench_std.rs");
        let obj_path = dir.join("bench_std.o");
        let bin_path = dir.join("bench_std_bin");
        fs::write(&rs_path, rustc_std_test_source()).map_err(|e| format!("write bench_std.rs: {e}"))?;
        let out = Command::new(&toolchain.rustc)
            .current_dir(dir)
            .args([
                "--edition",
                "2024",
                "--test",
                "-C",
                "prefer-dynamic",
                "--emit=obj",
                "-C",
                "debuginfo=0",
                "-o",
            ])
            .arg(&obj_path)
            .arg(&rs_path)
            .output()
            .map_err(|e| format!("spawn rustc std bench: {e}"))?;
        if out.status.success() {
            let std_obj = fs::read(&obj_path).map_err(|e| format!("read bench_std.o: {e}"))?;
            let mut jit_times = Vec::new();
            for _ in 0..BENCH_REPEATS {
                let t0 = Instant::now();
                let s = ElfTestSuite::build_with_options(&[("bench_std.o", &std_obj)], &[], std::slice::from_ref(&libstd_so))
                    .map_err(|e| format!("std bench suite: {e}"))?;
                let all: Vec<usize> = (0..s.tests().len()).collect();
                let m = s.load(&all, &BTreeMap::new()).map_err(|e| format!("std bench load: {e}"))?;
                for idx in 0..s.tests().len() {
                    let o = s.run(&m, idx);
                    expect(o.passed, || format!("std bench fail: {}", o.detail))?;
                }
                jit_times.push(t0.elapsed().as_secs_f64() * 1e3);
            }
            let t_aot = Instant::now();
            let aot_out = Command::new(&toolchain.rustc)
                .current_dir(dir)
                .args(["--edition", "2024", "--test", "-C", "debuginfo=0", "-o"])
                .arg(&bin_path)
                .arg(&rs_path)
                .output()
                .map_err(|e| format!("spawn rustc aot test: {e}"))?;
            let aot_ms = if aot_out.status.success() {
                let _ = Command::new(&bin_path).arg("--quiet").output();
                t_aot.elapsed().as_secs_f64() * 1e3
            } else {
                0.0
            };
            rustc_std_line = format!(
                "\nTEST_BENCH_RUSTC_STD tests=2 jit_zero_link_ms={:.2} rustc_link_run_ms={:.1}",
                median(jit_times),
                aot_ms
            );
        }
    }
    Ok(format!(
        "TEST_BENCH_FIXTURE tests={} libcore_bytes={} object_bytes={} rustc_obj_ms={:.1} rustc_edit_ms={:.1}\n\
         TEST_BENCH_COLD {}\n\
         TEST_BENCH_UNCHANGED {}\n\
         TEST_BENCH_INCREMENTAL {}\n\
         TEST_BENCH_FULL_LOAD whole_members_load_us={:.1} reached_sections_load_us={:.1} ({:.1}x less)\n\
         TEST_BENCH_HOTPATCH affected=1 skipped={} patch_us={:.1} patch_and_run_us={:.1}\n\
         TEST_BENCH_CLI cold_ms={:.2} unchanged_ms={:.2} one_test_edited_ms={:.2}{}",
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
        BENCH_TESTS + 1,
        median(hp_patch_us),
        median(hp_total_us),
        median(cli_cold),
        median(cli_unchanged),
        median(cli_incremental),
        rustc_std_line,
    ))
}

pub fn verify_real_crate_runner_and_index() -> Result<String, String> {
    let dir = fixture_dir("real-crate-e2e")?;
    let Some(toolchain) = rust_toolchain(&dir) else {
        let _ = fs::remove_dir_all(&dir);
        return Ok("JIT_REAL_CRATE_SKIPPED reason=no_rustc".to_string());
    };
    let res = verify_real_crate_runner_in(&toolchain, &dir);
    let _ = fs::remove_dir_all(&dir);
    res
}

fn verify_real_crate_runner_in(toolchain: &RustToolchain, dir: &Path) -> Result<String, String> {
    let Some(libstd_so) = toolchain.libstd_so.as_ref() else {
        return Ok("JIT_REAL_CRATE_SKIPPED reason=no_libstd_so".to_string());
    };
    let exe = std::env::current_exe().map_err(|e| format!("current_exe: {e}"))?;

    let cgu_dir = dir.join("mcgu_objs");
    fs::create_dir_all(&cgu_dir).map_err(|e| format!("mkdir: {e}"))?;
    let rs_path = dir.join("crate_tests.rs");
    let src = r#"
#[unsafe(no_mangle)]
pub extern "C" fn test_helper_not_a_test() -> i64 { 42 }

#[test]
fn alpha_ok() {
    assert_eq!(test_helper_not_a_test() + 8, 50);
}

#[test]
#[should_panic]
fn beta_panics_cleanly() {
    panic!("intentional boom");
}

#[test]
#[should_panic(expected = "needle")]
fn gamma_expected_msg() {
    panic!("found needle inside haystack");
}

#[test]
#[ignore = "deferred"]
fn delta_ignored() {
    panic!("must not run");
}

#[test]
fn epsilon_result_ok() -> Result<(), String> {
    if test_helper_not_a_test() == 42 {
        Ok(())
    } else {
        Err("bad".to_string())
    }
}

mod sub {
    #[test]
    fn nested_parallel_a() {
        let s: u64 = (1..=100).sum();
        assert_eq!(s, 5050);
    }

    #[test]
    fn nested_parallel_b() {
        let p: u64 = (1..=10).product();
        assert_eq!(p, 3_628_800);
    }
}
"#;
    fs::write(&rs_path, src).map_err(|e| format!("write crate_tests.rs: {e}"))?;
    let out = Command::new(&toolchain.rustc)
        .current_dir(dir)
        .args([
            "--edition",
            "2024",
            "--test",
            "-C",
            "prefer-dynamic",
            "--emit=obj",
            "-C",
            "debuginfo=0",
            "-C",
            "codegen-units=4",
            "--out-dir",
        ])
        .arg(&cgu_dir)
        .arg(&rs_path)
        .output()
        .map_err(|e| format!("rustc multi-cgu: {e}"))?;
    if !out.status.success() {
        return Err(format!("rustc multi-cgu failed: {}", String::from_utf8_lossy(&out.stderr)));
    }
    let cache_path = dir.join("mcgu.cache");
    let idx_path = dir.join("mcgu.idx");
    let run1 = Command::new(&exe)
        .args(["run-tests"])
        .arg(&cgu_dir)
        .args(["--lib"])
        .arg(libstd_so)
        .args(["--cache"])
        .arg(&cache_path)
        .args(["--index-cache"])
        .arg(&idx_path)
        .args(["--test-threads", "4"])
        .output()
        .map_err(|e| format!("run-tests 1: {e}"))?;
    if !run1.status.success() {
        return Err(format!(
            "run-tests 1 failed:
stdout: {}
stderr: {}",
            String::from_utf8_lossy(&run1.stdout),
            String::from_utf8_lossy(&run1.stderr)
        ));
    }
    let stdout1 = String::from_utf8_lossy(&run1.stdout);
    expect(stdout1.contains("running 7 tests"), || {
        format!(
            "missing running 7 tests:
{stdout1}"
        )
    })?;
    expect(stdout1.contains("test alpha_ok ... ok"), || {
        format!(
            "missing alpha_ok:
{stdout1}"
        )
    })?;
    expect(stdout1.contains("test beta_panics_cleanly ... ok"), || {
        format!(
            "missing beta:
{stdout1}"
        )
    })?;
    expect(stdout1.contains("test gamma_expected_msg ... ok"), || {
        format!(
            "missing gamma:
{stdout1}"
        )
    })?;
    expect(stdout1.contains("test delta_ignored ... ignored"), || {
        format!(
            "missing delta ignored:
{stdout1}"
        )
    })?;
    expect(stdout1.contains("test epsilon_result_ok ... ok"), || {
        format!(
            "missing epsilon:
{stdout1}"
        )
    })?;
    expect(stdout1.contains("test sub::nested_parallel_a ... ok"), || {
        format!(
            "missing nested_a:
{stdout1}"
        )
    })?;
    expect(
        stdout1.contains("test result: ok. 6 passed; 0 failed; 1 ignored; 0 measured; 0 filtered out;"),
        || {
            format!(
                "bad cargo summary:
{stdout1}"
            )
        },
    )?;

    let t_warm = Instant::now();
    let run2 = Command::new(&exe)
        .args(["run-tests"])
        .arg(&cgu_dir)
        .args(["--lib"])
        .arg(libstd_so)
        .args(["--cache"])
        .arg(&cache_path)
        .args(["--index-cache"])
        .arg(&idx_path)
        .args(["--json"])
        .output()
        .map_err(|e| format!("run-tests warm: {e}"))?;
    let warm_ms = t_warm.elapsed().as_secs_f64() * 1e3;
    if !run2.status.success() {
        return Err(format!("run-tests warm failed: {}", String::from_utf8_lossy(&run2.stderr)));
    }
    let stdout2 = String::from_utf8_lossy(&run2.stdout);
    expect(stdout2.contains(r#""selected":0"#) && stdout2.contains(r#""skipped":6"#), || {
        format!("warm run did not skip cached tests: {stdout2}")
    })?;

    let core_idx_path = dir.join("libcore.idx");
    let core_mapped = nanorust_jit::MappedFile::open(&toolchain.libcore).map_err(|e| format!("open libcore: {e}"))?;
    let dep_src = [nanorust_jit::index_cache::DepSource {
        path: toolchain.libcore.as_path(),
        bytes: core_mapped.as_bytes(),
    }];
    let t_idx_cold = Instant::now();
    let idx_cold = nanorust_jit::index_cache::PersistentDepIndex::open_or_build(&core_idx_path, &dep_src)
        .map_err(|e| format!("dep index cold: {e}"))?;
    let idx_cold_ms = t_idx_cold.elapsed().as_secs_f64() * 1e3;
    expect(!idx_cold.stats().cache_hit && idx_cold.stats().indexed_symbols > 100, || {
        format!("unexpected cold index stats: {:?}", idx_cold.stats())
    })?;

    let t_idx_warm = Instant::now();
    let idx_warm = nanorust_jit::index_cache::PersistentDepIndex::open_or_build(&core_idx_path, &dep_src)
        .map_err(|e| format!("dep index warm: {e}"))?;
    let idx_warm_ms = t_idx_warm.elapsed().as_secs_f64() * 1e3;
    expect(
        idx_warm.stats().cache_hit && idx_warm.stats().indexed_symbols == idx_cold.stats().indexed_symbols,
        || format!("warm index miss: {:?}", idx_warm.stats()),
    )?;

    let (fix_obj_path, _) = compile_rust_fixture(toolchain, dir, "worker_fix", &rust_fixture_source(6, 0, false))?;
    let (fix_edit_path, _) = compile_rust_fixture(toolchain, dir, "worker_fix_edit", &rust_fixture_source(6, 1, false))?;
    let worker_script = format!(
        "RUN
PATCH {} test_case_000
STATS
QUIT
",
        fix_edit_path.display()
    );
    let mut worker_child = Command::new(&exe)
        .args(["worker"])
        .arg(&fix_obj_path)
        .arg(&toolchain.libcore)
        .args(["--no-sysroot", "--index-cache"])
        .arg(&core_idx_path)
        .stdin(std::process::Stdio::piped())
        .stdout(std::process::Stdio::piped())
        .stderr(std::process::Stdio::piped())
        .spawn()
        .map_err(|e| format!("spawn worker: {e}"))?;
    if let Some(mut stdin) = worker_child.stdin.take() {
        use std::io::Write;
        stdin
            .write_all(worker_script.as_bytes())
            .map_err(|e| format!("write worker stdin: {e}"))?;
    }
    let worker_out = worker_child.wait_with_output().map_err(|e| format!("wait worker: {e}"))?;
    if !worker_out.status.success() {
        return Err(format!("worker failed: {}", String::from_utf8_lossy(&worker_out.stderr)));
    }
    let w_stdout = String::from_utf8_lossy(&worker_out.stdout);
    expect(
        w_stdout.contains("WORKER_READY")
            && w_stdout.contains("index_hit=true")
            && w_stdout.contains("RUN_OK")
            && w_stdout.contains("PATCH_OK affected=1")
            && w_stdout.contains("BYE"),
        || {
            format!(
                "unexpected worker output:
{w_stdout}"
            )
        },
    )?;

    let mut bad_mod = nanorust_ir::Module::new();
    let bad_sig = nanorust_ir::Signature::new(&[nanorust_ir::Type::I64], &[nanorust_ir::Type::I64]);
    let bad_fid = bad_mod.declare_func("bad", bad_sig, nanorust_ir::Linkage::Export, nanorust_ir::Visibility::Default);
    let mut bad_b = nanorust_ir::FunctionBuilder::new(&bad_mod.funcs[bad_fid.index()].sig);
    let entry = bad_b.body.entry();
    let p0 = bad_b.body.block_params(entry)[0];
    let _slot = bad_b.create_slot(1 << 30, 16);
    bad_b.ret(&[p0]);
    bad_mod.funcs[bad_fid.index()].body = Some(bad_b.finish());
    let bad_ir_path = dir.join("bad_strict.nirb");
    fs::write(&bad_ir_path, nanorust_ir::encode_module(&bad_mod)).map_err(|e| format!("write bad_strict.nirb: {e}"))?;
    let strict_out = Command::new(&exe)
        .env("NANORUST_JIT_STRICT", "1")
        .args(["run"])
        .arg(&bad_ir_path)
        .args(["--fn", "bad", "--arg", "10"])
        .output()
        .map_err(|e| format!("run strict: {e}"))?;
    let strict_stderr = String::from_utf8_lossy(&strict_out.stderr);
    expect(
        !strict_out.status.success() && strict_stderr.contains("NANORUST_JIT_STRICT"),
        || {
            format!(
                "strict mode did not panic loudly: status={:?} stderr={strict_stderr}",
                strict_out.status
            )
        },
    )?;

    let ws_core_dir = dir.join("ws_core_objs");
    let ws_app_dir = dir.join("ws_app_objs");
    fs::create_dir_all(&ws_core_dir).map_err(|e| format!("mkdir ws_core: {e}"))?;
    fs::create_dir_all(&ws_app_dir).map_err(|e| format!("mkdir ws_app: {e}"))?;
    let ws_core_rs = dir.join("ws_core.rs");
    let ws_core_src = r#"
pub fn core_compute(x: i64) -> i64 {
    x.wrapping_mul(3).wrapping_add(7)
}

pub fn core_boom() -> ! {
    panic!("ws_core_boom_payload");
}

#[test]
fn smoke() {
    assert_eq!(core_compute(5), 22);
}

#[test]
#[should_panic(expected = "ws_core_boom_payload")]
fn core_panic_expected() {
    core_boom();
}

#[test]
#[ignore = "ws_core_deferred"]
fn core_ignored() {
    panic!("must not run");
}
"#;
    fs::write(&ws_core_rs, ws_core_src).map_err(|e| format!("write ws_core.rs: {e}"))?;
    let ws_core_rlib = dir.join("libws_core.rlib");
    let build_core_lib = Command::new(&toolchain.rustc)
        .current_dir(dir)
        .args([
            "--edition",
            "2024",
            "--crate-name",
            "ws_core",
            "--crate-type",
            "rlib",
            "-C",
            "prefer-dynamic",
            "-C",
            "debuginfo=0",
            "-o",
        ])
        .arg(&ws_core_rlib)
        .arg(&ws_core_rs)
        .output()
        .map_err(|e| format!("rustc ws_core rlib: {e}"))?;
    if !build_core_lib.status.success() {
        return Err(format!(
            "rustc ws_core rlib failed: {}",
            String::from_utf8_lossy(&build_core_lib.stderr)
        ));
    }
    let build_core_tests = Command::new(&toolchain.rustc)
        .current_dir(dir)
        .args([
            "--edition",
            "2024",
            "--crate-name",
            "ws_core",
            "--test",
            "-C",
            "prefer-dynamic",
            "--emit=obj",
            "-C",
            "debuginfo=0",
            "-C",
            "codegen-units=2",
            "--out-dir",
        ])
        .arg(&ws_core_dir)
        .arg(&ws_core_rs)
        .output()
        .map_err(|e| format!("rustc ws_core test objs: {e}"))?;
    if !build_core_tests.status.success() {
        return Err(format!(
            "rustc ws_core test objs failed: {}",
            String::from_utf8_lossy(&build_core_tests.stderr)
        ));
    }
    let ws_app_rs = dir.join("ws_app.rs");
    let ws_app_src = r#"
use std::sync::atomic::{AtomicUsize, Ordering};

struct DropFlag<'a>(&'a AtomicUsize);
impl Drop for DropFlag<'_> {
    fn drop(&mut self) {
        self.0.fetch_add(1, Ordering::SeqCst);
    }
}

#[test]
fn smoke() {
    assert_eq!(ws_core::core_compute(10), 37);
}

#[test]
fn app_calls_core() -> Result<(), String> {
    if ws_core::core_compute(11) == 40 {
        Ok(())
    } else {
        Err("mismatch".to_string())
    }
}

#[test]
#[should_panic(expected = "ws_core_boom_payload")]
fn app_cross_crate_panic_drop() {
    let hits = AtomicUsize::new(0);
    let _guard = DropFlag(&hits);
    ws_core::core_boom();
}

#[test]
#[ignore]
fn app_ignored() {
    panic!("must not run");
}
"#;
    fs::write(&ws_app_rs, ws_app_src).map_err(|e| format!("write ws_app.rs: {e}"))?;
    let build_app_tests = Command::new(&toolchain.rustc)
        .current_dir(dir)
        .args([
            "--edition",
            "2024",
            "--crate-name",
            "ws_app",
            "--test",
            "-C",
            "prefer-dynamic",
            "--emit=obj",
            "-C",
            "debuginfo=0",
            "-C",
            "codegen-units=2",
            "--extern",
            &format!("ws_core={}", ws_core_rlib.display()),
            "--out-dir",
        ])
        .arg(&ws_app_dir)
        .arg(&ws_app_rs)
        .output()
        .map_err(|e| format!("rustc ws_app test objs: {e}"))?;
    if !build_app_tests.status.success() {
        return Err(format!(
            "rustc ws_app test objs failed: {}",
            String::from_utf8_lossy(&build_app_tests.stderr)
        ));
    }
    let ws_cache = dir.join("ws.cache");
    let ws_idx = dir.join("ws.idx");
    let ws_run1 = Command::new(&exe)
        .args(["run-tests"])
        .arg(&ws_core_dir)
        .arg(&ws_app_dir)
        .arg(&ws_core_rlib)
        .args(["--lib"])
        .arg(libstd_so)
        .args(["--cache"])
        .arg(&ws_cache)
        .args(["--index-cache"])
        .arg(&ws_idx)
        .output()
        .map_err(|e| format!("run-tests workspace 1: {e}"))?;
    if !ws_run1.status.success() {
        return Err(format!(
            "run-tests workspace 1 failed:
stdout: {}
stderr: {}",
            String::from_utf8_lossy(&ws_run1.stdout),
            String::from_utf8_lossy(&ws_run1.stderr)
        ));
    }
    let ws_out1 = String::from_utf8_lossy(&ws_run1.stdout);
    expect(ws_out1.contains("running 7 tests"), || {
        format!(
            "workspace missing running 7 tests:
{ws_out1}"
        )
    })?;
    expect(
        ws_out1.contains("test ws_core::smoke ... ok")
            && ws_out1.contains("test ws_app::smoke ... ok")
            && ws_out1.contains("test app_calls_core ... ok")
            && ws_out1.contains("test app_cross_crate_panic_drop ... ok")
            && ws_out1.contains("test core_panic_expected ... ok")
            && ws_out1.contains("test core_ignored ... ignored")
            && ws_out1.contains("test app_ignored ... ignored")
            && ws_out1.contains("test result: ok. 5 passed; 0 failed; 2 ignored; 0 measured; 0 filtered out;"),
        || {
            format!(
                "unexpected workspace run-tests output:
{ws_out1}"
            )
        },
    )?;
    let ws_run2 = Command::new(&exe)
        .args(["run-tests"])
        .arg(&ws_core_dir)
        .arg(&ws_app_dir)
        .arg(&ws_core_rlib)
        .args(["--lib"])
        .arg(libstd_so)
        .args(["--cache"])
        .arg(&ws_cache)
        .args(["--index-cache"])
        .arg(&ws_idx)
        .args(["--json"])
        .output()
        .map_err(|e| format!("run-tests workspace 2: {e}"))?;
    if !ws_run2.status.success() {
        return Err(format!(
            "run-tests workspace 2 failed: {}",
            String::from_utf8_lossy(&ws_run2.stderr)
        ));
    }
    let ws_out2 = String::from_utf8_lossy(&ws_run2.stdout);
    expect(ws_out2.contains(r#""selected":0"#) && ws_out2.contains(r#""skipped":5"#), || {
        format!("workspace warm run did not skip cached tests: {ws_out2}")
    })?;

    let ws_par_src = dir.join("ws_par.rs");
    let ws_par_dir = dir.join("ws_par_objs");
    std::fs::create_dir_all(&ws_par_dir).map_err(|e| format!("mkdir ws_par: {e}"))?;
    let mut par_code = String::from(
        "use std::sync::atomic::{AtomicUsize, Ordering};
pub struct DropFlag<'a>(pub &'a AtomicUsize);
impl Drop for DropFlag<'_> {
    fn drop(&mut self) { self.0.fetch_add(1, Ordering::SeqCst); }
}
",
    );
    for m in 0..4usize {
        par_code.push_str(&format!(
            "mod m{m} {{
use super::DropFlag;
use std::sync::atomic::{{AtomicUsize, Ordering}};
"
        ));
        for i in 0..4usize {
            let idx = m * 4 + i;
            par_code.push_str(&format!(
                r#"#[test]
#[should_panic(expected = "ws_core_boom_payload")]
fn par_panic_drop_{idx:02}() {{
    let hits = AtomicUsize::new(0);
    let _g = DropFlag(&hits);
    ws_core::core_boom();
}}
#[test]
fn par_catch_drop_{idx:02}() {{
    let hits = AtomicUsize::new(0);
    let res = std::panic::catch_unwind(|| {{
        let _g = DropFlag(&hits);
        ws_core::core_boom();
    }});
    assert!(res.is_err());
    assert_eq!(hits.load(Ordering::SeqCst), 1);
}}
"#
            ));
        }
        par_code.push_str(
            "}
",
        );
    }
    std::fs::write(&ws_par_src, par_code).map_err(|e| format!("write ws_par.rs: {e}"))?;
    let ws_par_compile = Command::new(&toolchain.rustc)
        .current_dir(dir)
        .args([
            "--edition",
            "2024",
            "--crate-name",
            "ws_par",
            "--test",
            "-C",
            "prefer-dynamic",
            "--emit=obj",
            "-C",
            "debuginfo=0",
            "-C",
            "codegen-units=4",
            "--extern",
        ])
        .arg(format!("ws_core={}", ws_core_rlib.display()))
        .arg("--out-dir")
        .arg(&ws_par_dir)
        .arg(&ws_par_src)
        .output()
        .map_err(|e| format!("rustc ws_par: {e}"))?;
    if !ws_par_compile.status.success() {
        return Err(format!("rustc ws_par failed: {}", String::from_utf8_lossy(&ws_par_compile.stderr)));
    }
    let ws_par_run = Command::new(&exe)
        .args(["run-tests"])
        .arg(&ws_par_dir)
        .arg(&ws_core_rlib)
        .args(["--lib"])
        .arg(libstd_so)
        .args(["--test-threads", "32", "--all"])
        .output()
        .map_err(|e| format!("run-tests ws_par: {e}"))?;
    if !ws_par_run.status.success() {
        return Err(format!(
            "run-tests ws_par failed:
stdout: {}
stderr: {}",
            String::from_utf8_lossy(&ws_par_run.stdout),
            String::from_utf8_lossy(&ws_par_run.stderr)
        ));
    }
    let ws_par_out = String::from_utf8_lossy(&ws_par_run.stdout);
    expect(
        ws_par_out.contains("test result: ok. 32 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out;"),
        || {
            format!(
                "unexpected ws_par run-tests output:
{ws_par_out}"
            )
        },
    )?;

    let ws_tls_src = dir.join("ws_tls_par.rs");
    let ws_tls_dir = dir.join("ws_tls_par_objs");
    std::fs::create_dir_all(&ws_tls_dir).map_err(|e| format!("mkdir ws_tls_par: {e}"))?;
    let mut tls_code = String::from(
        "use std::cell::Cell;
use std::time::Duration;
thread_local! {
    static LOCAL_CELL: Cell<u64> = const { Cell::new(0x1234_5678) };
}
",
    );
    for idx in 0..24usize {
        tls_code.push_str(&format!(
            "#[test]
fn tls_par_{idx:02}() {{
    std::thread::sleep(Duration::from_micros(60));
    LOCAL_CELL.with(|c| {{
        let prev = c.get();
        c.set(prev.wrapping_add({idx} + 1));
        assert_eq!(c.get(), prev.wrapping_add({idx} + 1));
    }});
}}
"
        ));
    }
    std::fs::write(&ws_tls_src, tls_code).map_err(|e| format!("write ws_tls_par.rs: {e}"))?;
    let ws_tls_compile = Command::new(&toolchain.rustc)
        .current_dir(dir)
        .args([
            "--edition",
            "2024",
            "--crate-name",
            "ws_tls_par",
            "--test",
            "-C",
            "prefer-dynamic",
            "--emit=obj",
            "-C",
            "debuginfo=0",
            "-C",
            "codegen-units=2",
            "--out-dir",
        ])
        .arg(&ws_tls_dir)
        .arg(&ws_tls_src)
        .output()
        .map_err(|e| format!("rustc ws_tls_par: {e}"))?;
    if !ws_tls_compile.status.success() {
        return Err(format!(
            "rustc ws_tls_par failed: {}",
            String::from_utf8_lossy(&ws_tls_compile.stderr)
        ));
    }
    let ws_tls_run = Command::new(&exe)
        .args(["run-tests"])
        .arg(&ws_tls_dir)
        .args(["--lib"])
        .arg(libstd_so)
        .args(["--test-threads", "8", "--all"])
        .output()
        .map_err(|e| format!("run-tests ws_tls_par: {e}"))?;
    if !ws_tls_run.status.success() {
        return Err(format!(
            "run-tests ws_tls_par failed:
stdout: {}
stderr: {}",
            String::from_utf8_lossy(&ws_tls_run.stdout),
            String::from_utf8_lossy(&ws_tls_run.stderr)
        ));
    }
    let ws_tls_out = String::from_utf8_lossy(&ws_tls_run.stdout);
    expect(
        ws_tls_out.contains("test result: ok. 24 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out;"),
        || {
            format!(
                "unexpected ws_tls_par run-tests output:
{ws_tls_out}"
            )
        },
    )?;

    Ok(format!(
        "JIT_REAL_CRATE_OK mcgu_tests=7 ws_tests=7 warm_cli_ms={warm_ms:.2} dep_idx_syms={} dep_idx_cold_ms={idx_cold_ms:.2} dep_idx_warm_ms={idx_warm_ms:.3} worker=ok tls_par=ok strict_mode=ok",
        idx_warm.stats().indexed_symbols
    ))
}

pub fn verify_deep_stack_parallel() -> Result<String, String> {
    let started = Instant::now();
    let dir = std::env::temp_dir().join("nanorust-jit-verify-deepstack");
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).map_err(|e| format!("mkdir deepstack: {e}"))?;
    let Some(toolchain) = rust_toolchain(&dir) else {
        let _ = fs::remove_dir_all(&dir);
        return Ok("JIT_DEEP_STACK_PAR_SKIPPED reason=no_rustc".to_string());
    };
    let Some(libstd_so) = toolchain.libstd_so.as_ref() else {
        let _ = fs::remove_dir_all(&dir);
        return Ok("JIT_DEEP_STACK_PAR_SKIPPED reason=no_libstd_so".to_string());
    };
    let src = dir.join("deep_stack.rs");
    let objs_dir = dir.join("objs");
    fs::create_dir_all(&objs_dir).map_err(|e| format!("mkdir deepstack objs: {e}"))?;
    let mut code = String::from(
        r#"
fn recurse_deep(depth: usize, acc: u64) -> u64 {
    let buf = [acc; 64];
    if depth == 0 {
        return buf.iter().copied().fold(0u64, u64::wrapping_add).wrapping_add(acc);
    }
    let mid = recurse_deep(depth - 1, acc.wrapping_add(1));
    let extra = [mid; 32];
    extra.iter().copied().fold(0u64, u64::wrapping_add).wrapping_add(mid)
}
"#,
    );
    for idx in 0..16usize {
        let depth = 80 + idx * 5;
        code.push_str(&format!(
            r#"#[test]
fn deep_stack_worker_{idx:02}() {{
    let result = recurse_deep({depth}, {idx} as u64 + 1);
    assert!(result > 0);
}}
"#
        ));
    }
    fs::write(&src, code).map_err(|e| format!("write deep_stack.rs: {e}"))?;
    let compile = Command::new(&toolchain.rustc)
        .current_dir(&dir)
        .args([
            "--edition",
            "2024",
            "--crate-name",
            "deep_stack",
            "--test",
            "-C",
            "prefer-dynamic",
            "--emit=obj",
            "-C",
            "opt-level=0",
            "-C",
            "debuginfo=0",
            "-C",
            "codegen-units=2",
            "--out-dir",
        ])
        .arg(&objs_dir)
        .arg(&src)
        .output()
        .map_err(|e| format!("rustc deep_stack: {e}"))?;
    if !compile.status.success() {
        return Err(format!("rustc deep_stack failed: {}", String::from_utf8_lossy(&compile.stderr)));
    }
    let exe = std::env::current_exe().map_err(|e| format!("current_exe: {e}"))?;
    let run = Command::new(&exe)
        .args(["run-tests"])
        .arg(&objs_dir)
        .args(["--lib"])
        .arg(libstd_so)
        .args(["--test-threads", "8", "--all"])
        .output()
        .map_err(|e| format!("run-tests deep_stack: {e}"))?;
    if !run.status.success() {
        return Err(format!(
            "run-tests deep_stack_parallel failed (worker stack overflow?):
stdout: {}
stderr: {}",
            String::from_utf8_lossy(&run.stdout),
            String::from_utf8_lossy(&run.stderr)
        ));
    }
    let out = String::from_utf8_lossy(&run.stdout);
    expect(
        out.contains("test result: ok. 16 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out;"),
        || {
            format!(
                "deep_stack_parallel: expected 16 passed:
{out}"
            )
        },
    )?;
    let _ = fs::remove_dir_all(&dir);
    Ok(format!(
        "JIT_DEEP_STACK_PAR_OK tests=16 threads=8 total_ms={:.2}",
        started.elapsed().as_secs_f64() * 1e3
    ))
}
