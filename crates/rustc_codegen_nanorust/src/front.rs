use crate::module::ModuleCx;
use nanorust_front::splice::{DiskSources, Sink, Splice, Target, compile_bodies, transplant};
use nanorust_ir::{Data, DataId, FuncId, Linkage, SigId, Signature, Visibility};
use nanorust_syntax::Edition;
use nanorust_syntax::crate_table;
use rustc_middle::ty::{Instance, TyCtxt};
use rustc_span::def_id::LOCAL_CRATE;
use std::path::Path;
use std::sync::OnceLock;

static SPLICE: OnceLock<Option<Splice>> = OnceLock::new();

pub const PANIC_LANG_ITEMS: &[&str] = &[
    "panic_const_add_overflow",
    "panic_const_sub_overflow",
    "panic_const_mul_overflow",
    "panic_const_div_overflow",
    "panic_const_rem_overflow",
    "panic_const_neg_overflow",
    "panic_const_shr_overflow",
    "panic_const_shl_overflow",
    "panic_const_div_by_zero",
    "panic_const_rem_by_zero",
    "panic_bounds_check",
];

pub fn prepare(tcx: TyCtxt<'_>, dir: &Path) {
    if !crate::env_flag("NANORUST_FRONT") {
        return;
    }
    if let Ok(name) = std::env::var("NANORUST_CANARY")
        && let Some(canary) = nanorust_sim_core::Canary::from_name(&name)
        && matches!(
            canary,
            nanorust_sim_core::Canary::FrontOverflowUnchecked | nanorust_sim_core::Canary::FrontDropIgnoresMoves
        )
    {
        nanorust_sim_core::arm(canary);
    }
    let splice = build(tcx, dir);
    let _ = SPLICE.set(splice);
}

fn build(tcx: TyCtxt<'_>, dir: &Path) -> Option<Splice> {
    let name = format!(
        "{}-{:016x}.nrx",
        tcx.crate_name(LOCAL_CRATE),
        tcx.stable_crate_id(LOCAL_CRATE).as_u64()
    );
    let record: &'static [u8] = crate::export_map::map(&dir.join(name))?;
    let mut deps: Vec<&'static [u8]> = Vec::new();
    for cnum in tcx.crates(()).iter().copied() {
        let file = format!("{}-{:016x}.nrx", tcx.crate_name(cnum), tcx.stable_crate_id(cnum).as_u64());
        if let Some(bytes) = crate::export_map::map(&dir.join(file)) {
            deps.push(bytes);
        }
    }
    let root_path = tcx.sess.local_crate_source_file()?;
    let root_text = root_path.local_path()?.to_str()?.to_string();
    let edition = Edition::parse(&tcx.sess.edition().to_string()).unwrap_or(Edition::E2024);
    let panics = panic_symbols(tcx);
    let start = std::time::Instant::now();
    let table = match crate_table::build(&root_text, edition, "", &mut DiskSources) {
        Ok(table) => table,
        Err(error) => {
            eprintln!("nanorust-front: refused the crate: crate table {error:?}");
            return None;
        }
    };
    let table_ms = start.elapsed().as_secs_f64() * 1e3;
    let cfg: Vec<(String, Option<String>)> = tcx
        .sess
        .config
        .iter()
        .map(|(name, value)| (name.to_string(), value.map(|value| value.to_string())))
        .collect();
    let target = Target {
        record,
        deps,
        panic_symbols: panics,
        overflow_checks: tcx.sess.overflow_checks(),
        cfg: Some(cfg),
    };
    let outcome = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        compile_bodies(&table, &mut DiskSources, target, None)
    }));
    let Ok(outcome) = outcome else {
        eprintln!("nanorust-front: the front end panicked; every body goes through rustc's MIR");
        return None;
    };
    match outcome {
        Ok(splice) => {
            eprintln!(
                "nanorust-front: {} bodies ours, {} refused, {} defs matched, {} layouts, {} monos, {:.2} ms ({:.2} ms crate table)",
                splice.bodies.len(),
                splice.refused.len(),
                splice.stats.defs_matched,
                splice.stats.layouts,
                splice.stats.monos,
                start.elapsed().as_secs_f64() * 1e3,
                table_ms
            );
            if crate::env_flag("NANORUST_FRONT_VERBOSE") {
                let phases: Vec<String> = splice
                    .phases
                    .iter()
                    .skip(1)
                    .map(|(name, _, ms)| format!("{name} {ms:.1}"))
                    .collect();
                eprintln!("nanorust-front: phases ms: {}", phases.join(", "));
                for (path, error) in &splice.refused {
                    eprintln!("nanorust-front: refused {path}: {}", error.what());
                }
            }
            Some(splice)
        }
        Err(error) => {
            eprintln!("nanorust-front: refused the crate: {}", error.what());
            None
        }
    }
}

fn panic_symbols(tcx: TyCtxt<'_>) -> std::collections::BTreeMap<String, (String, Signature)> {
    let mcx = ModuleCx::new(tcx);
    let mut panics = std::collections::BTreeMap::new();
    for item_name in PANIC_LANG_ITEMS {
        let Some(item) = rustc_attr_ir::LangItem::from_name(rustc_span::Symbol::intern(item_name)) else {
            continue;
        };
        let Some(def) = tcx.lang_items().get(item) else { continue };
        let instance = Instance::mono(tcx, def);
        let symbol = mcx.symbol_name(instance);
        let Ok(sig) = crate::abi::signature(tcx, mcx.fn_abi(instance)) else {
            continue;
        };
        panics.insert(item_name.to_string(), (symbol, sig));
    }
    panics
}

pub const PANICS_FILE: &str = "nanorust-panics.txt";

pub const SYNTAX_TABLE: &str = "nanorust-syntax.bin";

fn write_syntax_table(tcx: TyCtxt<'_>, session_dir: &Path) {
    let Some(root_path) = tcx.sess.local_crate_source_file() else {
        return;
    };
    let Some(root_text) = root_path.local_path().and_then(|p| p.to_str()) else {
        return;
    };
    if root_text.contains("/.cargo/registry/") || root_text.contains("/.rustup/") {
        return;
    }
    let edition = Edition::parse(&tcx.sess.edition().to_string()).unwrap_or(Edition::E2024);
    let Ok(table) = crate_table::build(root_text, edition, "", &mut DiskSources) else {
        return;
    };
    let mut out = Vec::new();
    crate_table::encode(&table, &mut out);
    let path = session_dir.join(SYNTAX_TABLE);
    let temporary = session_dir.join(format!(".{SYNTAX_TABLE}.{}", std::process::id()));
    let _ = std::fs::write(&temporary, &out).and_then(|()| std::fs::rename(&temporary, &path));
}

pub fn write_panics(tcx: TyCtxt<'_>) {
    let off = std::env::var("NANORUST_FASTPATH").is_ok_and(|value| value == "0");
    if off || (!crate::env_flag("NANORUST_FASTPATH") && crate::export::requested().is_none()) {
        return;
    }
    if crate::export::skip_fastpath_crate(tcx) {
        return;
    }
    let Some(session) = tcx.incr_comp_session else { return };
    write_syntax_table(tcx, &session.new_session_directory);
    let mut entries: Vec<(String, (String, Signature))> = panic_symbols(tcx).into_iter().collect();
    entries.sort_by(|left, right| left.0.cmp(&right.0));
    let mut text = String::new();
    for (name, (symbol, sig)) in &entries {
        text.push_str(&format!("{name}\t{symbol}\t{}\n", crate::export::sig_text(sig)));
    }
    let path = session.new_session_directory.join(PANICS_FILE);
    let temporary = path.with_extension("tmp");
    if std::fs::write(&temporary, text).is_ok() {
        let _ = std::fs::rename(&temporary, &path);
    }
}

struct McxSink<'a, 'tcx> {
    mcx: &'a mut ModuleCx<'tcx>,
}

impl Sink for McxSink<'_, '_> {
    fn func(&mut self, name: &str, sig: &Signature) -> FuncId {
        self.mcx
            .declare_func(name, sig.clone(), Linkage::Import, Visibility::Default)
            .expect("a spliced callee is a function")
    }

    fn data(&mut self, data: Data) -> DataId {
        self.mcx.declare_data(data).expect("spliced data is data")
    }

    fn sig(&mut self, sig: &Signature) -> SigId {
        self.mcx.module.add_sig(sig.clone())
    }
}

pub fn body<'tcx>(mcx: &mut ModuleCx<'tcx>, instance: Instance<'tcx>) -> Option<nanorust_ir::Body> {
    let splice = SPLICE.get()?.as_ref()?;
    if !instance.def_id().is_local() {
        return None;
    }
    let symbol = mcx.symbol_name(instance);
    let func = *splice.bodies.get(&symbol)?;
    let mut sink = McxSink { mcx };
    Some(transplant(&splice.module, func, &mut sink, &symbol))
}
