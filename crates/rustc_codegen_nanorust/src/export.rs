use crate::abi;
use nanorust_export::schema::{self, NONE, TAG_CONST, TAG_PRED, TAG_REGION, TAG_TY, tagged};
use nanorust_export::{Builder, S};
use rustc_abi::{BackendRepr, FieldIdx, FieldsShape, Float, Integer, Primitive, Scalar, TagEncoding, Variants};
use rustc_data_structures::fx::{FxHashMap as HashMap, FxHashSet as HashSet};
use rustc_hir::def::{CtorKind, DefKind};
use rustc_hir::def_id::{CrateNum, DefId, DefIndex, LOCAL_CRATE};
use rustc_middle::mono::MonoItem;
use rustc_middle::ty::layout::{LayoutCx, LayoutOf};
use rustc_middle::ty::print::with_no_trimmed_paths;
use rustc_middle::ty::{self, GenericArgKind, Instance, Ty, TyCtxt, TypingEnv};
use rustc_target::callconv::PassMode;
use std::path::{Path, PathBuf};
use std::time::Instant;

const MISMATCHES_SHOWN_MAX: usize = 16;
const NRX_LOCK_WAIT_STEP_MS: u64 = 5;
const NRX_LOCK_ATTEMPTS_MAX: u32 = 12_000;
const META_HEAD_BYTES: usize =
    nanorust_export::HEADER_BYTES + nanorust_export::SECTION_ENTRY_BYTES * nanorust_export::section::SECTION_COUNT;

static TMP_SEQ: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);

fn export_explicitly_disabled() -> bool {
    std::env::var_os("NANORUST_EXPORT").is_some_and(|value| value.is_empty())
}

pub fn requested() -> Option<PathBuf> {
    std::env::var_os("NANORUST_EXPORT")
        .filter(|value| !value.is_empty())
        .map(PathBuf::from)
}

pub fn skip_fastpath_crate(tcx: TyCtxt<'_>) -> bool {
    tcx.crate_name(LOCAL_CRATE).as_str() == "build_script_build"
        || tcx.sess.opts.optimize != rustc_session::config::OptLevel::No
        || tcx.crate_types().iter().any(|ct| ct.to_string() == "proc-macro")
}

fn fastpath_active() -> bool {
    if export_explicitly_disabled() {
        return false;
    }
    let off = std::env::var("NANORUST_FASTPATH").is_ok_and(|value| value == "0");
    !off && (crate::env_flag("NANORUST_FASTPATH") || requested().is_some())
}

pub fn session(tcx: TyCtxt<'_>) {
    let explicit = crate::env_flag("NANORUST_EXPORT_SESSION");
    if !explicit && !fastpath_active() {
        return;
    }
    if !explicit && skip_fastpath_crate(tcx) {
        return;
    }
    arm_canary();
    let Some(incremental) = tcx.incr_comp_session else {
        return;
    };
    let start = Instant::now();
    let path = incremental.new_session_directory.join(SESSION_RECORD);
    let exporter = exporter_key(tcx);
    let crate_hash = if tcx.needs_hir_hash() {
        tcx.crate_hash(LOCAL_CRATE).as_u128()
    } else {
        0
    };
    if let Some(old) = incremental.old_session_directory.as_deref() {
        let previous = old.join(SESSION_RECORD);
        if crate_hash != 0
            && unchanged(&previous, crate_hash, exporter)
            && (std::fs::hard_link(&previous, &path).is_ok() || std::fs::copy(&previous, &path).is_ok())
        {
            return;
        }
    }
    if let Some(dir) = requested() {
        let exported = dir.join(record_name(tcx, LOCAL_CRATE));
        if unchanged(&exported, crate_hash, exporter) && std::fs::hard_link(&exported, &path).is_ok() {
            return;
        }
    }
    let out = local_bytes(tcx, crate_hash, exporter);
    let out = out.as_slice();
    let temporary = incremental
        .new_session_directory
        .join(format!(".{SESSION_RECORD}.{}", std::process::id()));
    if let Err(error) = std::fs::write(&temporary, out).and_then(|()| std::fs::rename(&temporary, &path)) {
        tcx.dcx().fatal(format!("nanorust-export: write {}: {error}", path.display()));
    }
    if crate::env_flag("NANORUST_EXPORT_TIMING") {
        eprintln!(
            "nanorust-export: session {} bytes={} ms={:.1}",
            tcx.crate_name(LOCAL_CRATE),
            out.len(),
            start.elapsed().as_secs_f64() * 1000.0
        );
    }
}

const SESSION_RECORD: &str = "nanorust-export.bin";
pub const SHARD_EXTENSION: &str = "nrm";

fn arm_canary() {
    if let Ok(name) = std::env::var("NANORUST_CANARY")
        && let Some(canary) = nanorust_sim_core::Canary::from_name(&name)
        && matches!(
            canary,
            nanorust_sim_core::Canary::ExportFieldOffset
                | nanorust_sim_core::Canary::ExportMirMove
                | nanorust_sim_core::Canary::ExportStaleRecord
                | nanorust_sim_core::Canary::ExportStaleShard
        )
    {
        nanorust_sim_core::arm(canary);
    }
}

fn shard_mode(tcx: TyCtxt<'_>) -> bool {
    if crate::env_flag("NANORUST_EXPORT_SHARDS") {
        return true;
    }
    if std::env::var("NANORUST_EXPORT_SHARDS").is_ok_and(|value| value == "0") {
        return false;
    }
    if crate::env_flag("NANORUST_EXPORT_CHECK") || std::env::var("NANORUST_EXPORT_MONOS").as_deref() == Ok("all") {
        return false;
    }
    tcx.incr_comp_session.is_some() && fastpath_active() && !skip_fastpath_crate(tcx)
}

fn shard_name(tcx: TyCtxt<'_>, cgu: &str) -> String {
    format!(
        "{}-{:016x}.{cgu}.{SHARD_EXTENSION}",
        tcx.crate_name(LOCAL_CRATE),
        tcx.stable_crate_id(LOCAL_CRATE).as_u64()
    )
}

static LOWERED_SYMBOLS: std::sync::Mutex<Option<std::collections::HashSet<String>>> = std::sync::Mutex::new(None);

pub fn prepare_shards(tcx: TyCtxt<'_>) {
    let mut guard = LOWERED_SYMBOLS.lock().unwrap_or_else(std::sync::PoisonError::into_inner);
    if shard_mode(tcx) && tcx.incr_comp_session.is_some() {
        *guard = Some(std::collections::HashSet::new());
    } else {
        *guard = None;
    }
}

pub fn note_lowered_items<'tcx>(tcx: TyCtxt<'tcx>, items: &[(MonoItem<'tcx>, rustc_middle::mono::MonoItemData)]) {
    let mut guard = LOWERED_SYMBOLS.lock().unwrap_or_else(std::sync::PoisonError::into_inner);
    let Some(set) = guard.as_mut() else {
        return;
    };
    for (item, _) in items {
        match *item {
            MonoItem::Fn(instance) => {
                set.insert(tcx.symbol_name(instance).name.to_owned());
            }
            MonoItem::Static(def) => {
                set.insert(tcx.symbol_name(Instance::mono(tcx, def)).name.to_owned());
            }
            MonoItem::GlobalAsm(_) => {}
        }
    }
}

pub fn shards<'tcx>(tcx: TyCtxt<'tcx>) {
    let lowered = LOWERED_SYMBOLS.lock().unwrap_or_else(std::sync::PoisonError::into_inner).take();
    if !shard_mode(tcx) {
        return;
    }
    let Some(incremental) = tcx.incr_comp_session else {
        return;
    };
    let lowered = lowered.unwrap_or_default();
    arm_canary();
    let start = Instant::now();
    let exporter = exporter_key(tcx);
    let units = tcx.collect_and_partition_mono_items(()).codegen_units;
    let planted = nanorust_sim_core::armed(nanorust_sim_core::Canary::ExportStaleShard);
    let marked = tcx.dep_graph.is_fully_enabled()
        && !tcx.sess.opts.unstable_opts.disable_incr_comp_backend_caching
        && std::env::var("NANORUST_PARALLEL_REUSE").map_or(true, |value| value != "0");
    let mut reused = 0usize;
    let mut dirty = Vec::new();
    let shard_debug = crate::env_flag("NANORUST_EXPORT_SHARD_DEBUG");
    for cgu in units {
        let name = shard_name(tcx, cgu.name().as_str());
        let path = incremental.new_session_directory.join(&name);
        let previous = incremental.old_session_directory.as_deref().map(|old| old.join(&name));
        let any_lowered = cgu.items().is_empty()
            || cgu.items().keys().any(|item| match *item {
                MonoItem::Fn(instance) => lowered.contains(tcx.symbol_name(instance).name),
                MonoItem::Static(def) => lowered.contains(tcx.symbol_name(Instance::mono(tcx, def)).name),
                MonoItem::GlobalAsm(_) => true,
            });
        let green = planted || (marked && tcx.dep_graph.previous_work_product(&cgu.work_product_id()).is_some() && !any_lowered);
        if shard_debug {
            eprintln!(
                "nanorust-export: shard {} previous={} green={} items={}",
                cgu.name(),
                tcx.dep_graph.previous_work_product(&cgu.work_product_id()).is_some(),
                !any_lowered,
                cgu.items().len()
            );
        }
        if green
            && let Some(previous) = previous.as_deref()
            && read_meta(previous).is_some_and(|[_, key]| key == exporter)
            && (std::fs::hard_link(previous, &path).is_ok() || std::fs::copy(previous, &path).is_ok())
        {
            reused += 1;
            continue;
        }
        dirty.push((cgu, path));
    }
    let written = dirty.len();
    let emit_cgu = |cgu: &rustc_middle::mono::CodegenUnit<'tcx>, path: &Path| {
        let mut items: Vec<MonoItem<'tcx>> = cgu.items().iter().map(|(&item, _)| item).collect();
        items.sort_by_cached_key(|item| match *item {
            MonoItem::Fn(instance) => tcx.symbol_name(instance).name,
            MonoItem::Static(def) => tcx.symbol_name(Instance::mono(tcx, def)).name,
            MonoItem::GlobalAsm(_) => "",
        });
        let mut cx = Cx::new(tcx, LOCAL_CRATE, false, items.len().max(64));
        let root = cx.def(DefId {
            krate: LOCAL_CRATE,
            index: rustc_hir::def_id::CRATE_DEF_INDEX,
        });
        assert!(root == 0, "the crate root is def 0");
        cx.emit_monos(items, true);
        let mut hasher = 0x9e37_79b9_7f4a_7c15_f39c_c060_5ced_c834u128;
        for byte in cgu.name().as_str().bytes() {
            hasher = mix(hasher, byte as u128);
        }
        cx.b.push(S::Meta, hasher);
        cx.b.push(S::Meta, exporter);
        let krate = tcx.crate_name(LOCAL_CRATE);
        let mut out = Vec::new();
        cx.b.finish(krate.as_str(), tcx.stable_crate_id(LOCAL_CRATE).as_u64(), &mut out);
        write_record(tcx, path, &out);
    };
    if written == 1 {
        let (cgu, path) = &dirty[0];
        emit_cgu(cgu, path);
    } else if written > 1 {
        rustc_data_structures::sync::par_for_each_in(dirty.as_slice(), |(cgu, path)| {
            emit_cgu(cgu, path);
        });
    }
    if crate::env_flag("NANORUST_EXPORT_TIMING") {
        eprintln!(
            "nanorust-export: shards {} cgus={} reused={reused} written={written} ms={:.1}",
            tcx.crate_name(LOCAL_CRATE),
            units.len(),
            start.elapsed().as_secs_f64() * 1000.0
        );
    }
}

static LOCAL_RECORD: std::sync::Mutex<Option<std::sync::Arc<Vec<u8>>>> = std::sync::Mutex::new(None);

fn local_candidates(tcx: TyCtxt<'_>) -> Vec<PathBuf> {
    let mut candidates = Vec::new();
    if let Some(dir) = requested() {
        candidates.push(dir.join(record_name(tcx, LOCAL_CRATE)));
    }
    if let Some(incremental) = tcx.incr_comp_session {
        candidates.push(incremental.new_session_directory.join(SESSION_RECORD));
        if let Some(old) = incremental.old_session_directory.as_deref() {
            candidates.push(old.join(SESSION_RECORD));
        }
    }
    let named = tcx.output_filenames(()).with_extension("nrx");
    candidates.push(named.with_file_name(format!("{}{}.nrx", tcx.crate_name(LOCAL_CRATE), tcx.sess.opts.cg.extra_filename)));
    candidates
}

fn local_bytes(tcx: TyCtxt<'_>, crate_hash: u128, exporter: u128) -> std::sync::Arc<Vec<u8>> {
    let mut slot = LOCAL_RECORD.lock().unwrap_or_else(std::sync::PoisonError::into_inner);
    if let Some(bytes) = slot.as_ref() {
        return bytes.clone();
    }
    let reused = (crate_hash != 0)
        .then(|| {
            local_candidates(tcx)
                .into_iter()
                .find(|path| unchanged(path, crate_hash, exporter))
                .and_then(|path| std::fs::read(path).ok())
        })
        .flatten();
    let bytes = std::sync::Arc::new(reused.unwrap_or_else(|| {
        let mut out = Vec::new();
        export_crate(tcx, LOCAL_CRATE, crate_hash, exporter, &mut out);
        out
    }));
    *slot = Some(bytes.clone());
    bytes
}

fn temp_path(dir: &Path, name: &str) -> PathBuf {
    let seq = TMP_SEQ.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    dir.join(format!(".{name}.{}.{seq}", std::process::id()))
}

fn write_record(tcx: TyCtxt<'_>, path: &Path, bytes: &[u8]) {
    let Some(dir) = path.parent() else {
        return;
    };
    let name = path.file_name().map(|name| name.to_string_lossy().into_owned()).unwrap_or_default();
    let temporary = temp_path(dir, &name);
    if let Err(error) = std::fs::create_dir_all(dir)
        .and_then(|()| std::fs::write(&temporary, bytes))
        .and_then(|()| std::fs::rename(&temporary, path))
    {
        let _ = std::fs::remove_file(&temporary);
        tcx.dcx().fatal(format!("nanorust-export: write {}: {error}", path.display()));
    }
}

fn sysroot_crate(tcx: TyCtxt<'_>, cnum: CrateNum) -> bool {
    let source = tcx.used_crate_source(cnum);
    [&source.rlib, &source.rmeta, &source.dylib]
        .into_iter()
        .flatten()
        .any(|path| path.to_string_lossy().contains("/lib/rustlib/"))
}

pub fn beside(tcx: TyCtxt<'_>) {
    if !crate::env_flag("NANORUST_RECORDS") {
        return;
    }
    let start = Instant::now();
    let exporter = exporter_key(tcx);
    let outputs = tcx.output_filenames(());
    let named = outputs.with_extension("nrx");
    let path = named.with_file_name(format!("{}{}.nrx", tcx.crate_name(LOCAL_CRATE), tcx.sess.opts.cg.extra_filename));
    let crate_hash = if tcx.needs_hir_hash() {
        tcx.crate_hash(LOCAL_CRATE).as_u128()
    } else {
        0
    };
    let mut out = Vec::new();
    if crate_hash != 0 && unchanged(&path, crate_hash, exporter) {
        let touched = std::fs::File::options()
            .write(true)
            .open(&path)
            .and_then(|file| file.set_modified(std::time::SystemTime::now()));
        if touched.is_err() {
            write_record(tcx, &path, &local_bytes(tcx, crate_hash, exporter));
        }
    } else {
        write_record(tcx, &path, &local_bytes(tcx, crate_hash, exporter));
    }
    if let Some(root) = std::env::var_os("NANORUST_RECORDS_SYSROOT").filter(|value| !value.is_empty()) {
        let ext_exporter = extern_exporter_key(tcx);
        let cache_dir = nrx_cache_dir(ext_exporter);
        let dir = PathBuf::from(root).join(format!("{:032x}", backend_key(tcx)));
        for &cnum in tcx.crates(()).iter() {
            if !sysroot_crate(tcx, cnum) {
                continue;
            }
            let name = record_name(tcx, cnum);
            let record = dir.join(&name);
            let crate_hash = tcx.crate_hash(cnum).as_u128();
            if unchanged(&record, crate_hash, ext_exporter) {
                continue;
            }
            if let Some(cache_dir) = cache_dir.as_deref() {
                let cached = cache_dir.join(&name);
                if unchanged(&cached, crate_hash, ext_exporter)
                    && std::fs::create_dir_all(&dir).is_ok()
                    && link_or_copy_atomic(&cached, &dir, &name, &record)
                {
                    continue;
                }
            }
            let lock_dir = cache_dir.as_deref().unwrap_or(&dir);
            let _lock = lock_file_bounded(&lock_dir.join(format!("{name}.lock")));
            if unchanged(&record, crate_hash, ext_exporter) {
                continue;
            }
            if let Some(cache_dir) = cache_dir.as_deref() {
                let cached = cache_dir.join(&name);
                if unchanged(&cached, crate_hash, ext_exporter)
                    && std::fs::create_dir_all(&dir).is_ok()
                    && link_or_copy_atomic(&cached, &dir, &name, &record)
                {
                    continue;
                }
            }
            tcx.dep_graph
                .with_ignore(|| export_crate(tcx, cnum, crate_hash, ext_exporter, &mut out));
            if let Some(cache_dir) = cache_dir.as_deref()
                && write_cached_and_link(cache_dir, &dir, &name, &record, &out)
            {
                continue;
            }
            write_record(tcx, &record, &out);
        }
    }
    if crate::env_flag("NANORUST_EXPORT_TIMING") {
        eprintln!(
            "nanorust-export: beside {} ms={:.1}",
            tcx.crate_name(LOCAL_CRATE),
            start.elapsed().as_secs_f64() * 1000.0
        );
    }
}

struct NrxLock {
    _file: std::fs::File,
}

fn try_lock_file(path: &Path) -> Option<NrxLock> {
    if let Some(parent) = path.parent()
        && std::fs::create_dir_all(parent).is_err()
    {
        return None;
    }
    let file = std::fs::OpenOptions::new()
        .create(true)
        .truncate(false)
        .read(true)
        .write(true)
        .open(path)
        .ok()?;
    match file.try_lock() {
        Ok(()) => Some(NrxLock { _file: file }),
        Err(_) => None,
    }
}

fn lock_file_bounded(path: &Path) -> Option<NrxLock> {
    if let Some(parent) = path.parent()
        && std::fs::create_dir_all(parent).is_err()
    {
        return None;
    }
    let file = std::fs::OpenOptions::new()
        .create(true)
        .truncate(false)
        .read(true)
        .write(true)
        .open(path)
        .ok()?;
    for _ in 0..NRX_LOCK_ATTEMPTS_MAX {
        match file.try_lock() {
            Ok(()) => return Some(NrxLock { _file: file }),
            Err(std::fs::TryLockError::WouldBlock) => {
                std::thread::sleep(std::time::Duration::from_millis(NRX_LOCK_WAIT_STEP_MS));
            }
            Err(std::fs::TryLockError::Error(_)) => return None,
        }
    }
    None
}

fn frontend_threads(tcx: TyCtxt<'_>) -> usize {
    match tcx.sess.opts.jobs.frontend {
        rustc_session::config::JobsMode::Parallel(threads) => threads.get(),
        _ => 1,
    }
}

fn store_root() -> Option<PathBuf> {
    std::env::var_os("NANORUST_STORE")
        .filter(|v| !v.is_empty())
        .map(PathBuf::from)
        .or_else(|| {
            std::env::var_os("NANORUST_HOME")
                .filter(|v| !v.is_empty())
                .map(|h| PathBuf::from(h).join("store"))
        })
        .or_else(|| {
            std::env::var_os("HOME")
                .filter(|v| !v.is_empty())
                .map(|h| PathBuf::from(h).join(".nanorust").join("store"))
        })
}

fn nrx_cache_dir(exporter: u128) -> Option<PathBuf> {
    Some(store_root()?.join("nrx-cache").join(format!("{exporter:032x}")))
}

fn sysroot_export_dir(tcx: TyCtxt<'_>, exporter: u128) -> Option<PathBuf> {
    let base = std::env::var_os("NANORUST_HOME")
        .filter(|v| !v.is_empty())
        .map(PathBuf::from)
        .or_else(|| {
            std::env::var_os("HOME")
                .filter(|v| !v.is_empty())
                .map(|h| PathBuf::from(h).join(".nanorust"))
        })?;
    Some(
        base.join("sysroot-export")
            .join(format!("{:032x}-{:032x}", backend_key(tcx), exporter)),
    )
}

fn mirror_sysroot_export(
    tcx: TyCtxt<'_>,
    sysroot_dir: Option<&Path>,
    cnum: CrateNum,
    name: &str,
    crate_hash: u128,
    exporter: u128,
    src: &Path,
) {
    if crate_hash == 0 || !sysroot_crate(tcx, cnum) {
        return;
    }
    let Some(sys_dir) = sysroot_dir else {
        return;
    };
    let dst = sys_dir.join(name);
    if unchanged(&dst, crate_hash, exporter) {
        return;
    }
    if std::fs::create_dir_all(sys_dir).is_ok() {
        let _ = link_or_copy_atomic(src, sys_dir, name, &dst);
    }
}

fn link_or_copy_atomic(src: &Path, dir: &Path, name: &str, dst: &Path) -> bool {
    let tmp = temp_path(dir, name);
    let _ = std::fs::remove_file(&tmp);
    let ok = (std::fs::hard_link(src, &tmp).is_ok() || std::fs::copy(src, &tmp).is_ok()) && std::fs::rename(&tmp, dst).is_ok();
    if !ok {
        let _ = std::fs::remove_file(&tmp);
    }
    ok
}

fn write_cached_and_link(cache_dir: &Path, dir: &Path, name: &str, dst: &Path, bytes: &[u8]) -> bool {
    if std::fs::create_dir_all(cache_dir).is_err() {
        return false;
    }
    let cached = cache_dir.join(name);
    let tmp_cached = temp_path(cache_dir, name);
    let written = std::fs::write(&tmp_cached, bytes).and_then(|()| std::fs::rename(&tmp_cached, &cached));
    if written.is_err() {
        let _ = std::fs::remove_file(&tmp_cached);
        return false;
    }
    link_or_copy_atomic(&cached, dir, name, dst)
}

fn verify_export_check<'tcx>(tcx: TyCtxt<'tcx>, cnum: CrateNum, written_bytes: &[u8], side: &crate::export_check::Side<'tcx>) {
    let mut mismatches = Vec::new();
    let compared = crate::export_check::check(tcx, written_bytes, side, &mut mismatches);
    eprintln!(
        "nanorust-export: check {} compared={compared} mismatches={}",
        tcx.crate_name(cnum),
        mismatches.len()
    );
    for mismatch in mismatches.iter().take(MISMATCHES_SHOWN_MAX) {
        eprintln!(
            "nanorust-export: mismatch {}: record {:?} rustc {:?}",
            mismatch.what, mismatch.record, mismatch.rustc
        );
    }
    if !mismatches.is_empty() {
        tcx.dcx()
            .fatal(format!("nanorust-export: {} export disagrees with rustc", tcx.crate_name(cnum)));
    }
}

struct ExternTarget<'a> {
    dir: &'a Path,
    cache_dir: Option<&'a Path>,
    sysroot_dir: Option<&'a Path>,
    exporter: u128,
    backend: u128,
    timing: bool,
}

fn dir_has_fresh_record(path: &Path, crate_hash: u128, ext_exporter: u128, backend: u128) -> bool {
    if crate_hash == 0 {
        return false;
    }
    let Some([previous_hash, previous_exporter]) = read_meta(path) else {
        return false;
    };
    let planted = nanorust_sim_core::armed(nanorust_sim_core::Canary::ExportStaleRecord);
    if !planted && previous_hash != crate_hash {
        return false;
    }
    if previous_exporter == ext_exporter {
        return true;
    }
    (0u128..16).any(|flags| mix(backend, flags) == previous_exporter)
}

fn export_extern_locked(tcx: TyCtxt<'_>, target: &ExternTarget<'_>, cnum: CrateNum, name: &str, crate_hash: u128, out: &mut Vec<u8>) {
    let start = Instant::now();
    let path = target.dir.join(name);
    if dir_has_fresh_record(&path, crate_hash, target.exporter, target.backend) {
        mirror_sysroot_export(tcx, target.sysroot_dir, cnum, name, crate_hash, target.exporter, &path);
        return;
    }
    if crate_hash != 0
        && let Some(cache_dir) = target.cache_dir
    {
        let cached = cache_dir.join(name);
        if unchanged(&cached, crate_hash, target.exporter) && link_or_copy_atomic(&cached, target.dir, name, &path) {
            mirror_sysroot_export(tcx, target.sysroot_dir, cnum, name, crate_hash, target.exporter, &cached);
            if target.timing {
                eprintln!(
                    "nanorust-export: {} cached ms={:.1}",
                    tcx.crate_name(cnum),
                    start.elapsed().as_secs_f64() * 1000.0
                );
            }
            return;
        }
    }
    if crate_hash != 0
        && sysroot_crate(tcx, cnum)
        && let Some(sys_dir) = target.sysroot_dir
    {
        let cached = sys_dir.join(name);
        if unchanged(&cached, crate_hash, target.exporter) && link_or_copy_atomic(&cached, target.dir, name, &path) {
            if let Some(cache_dir) = target.cache_dir
                && std::fs::create_dir_all(cache_dir).is_ok()
            {
                let _ = link_or_copy_atomic(&cached, cache_dir, name, &cache_dir.join(name));
            }
            if target.timing {
                eprintln!(
                    "nanorust-export: {} cached ms={:.1}",
                    tcx.crate_name(cnum),
                    start.elapsed().as_secs_f64() * 1000.0
                );
            }
            return;
        }
    }
    let (defs, _) = tcx
        .dep_graph
        .with_ignore(|| export_crate(tcx, cnum, crate_hash, target.exporter, out));
    let elapsed = start.elapsed();
    if crate_hash != 0
        && let Some(cache_dir) = target.cache_dir
        && write_cached_and_link(cache_dir, target.dir, name, &path, out)
    {
        mirror_sysroot_export(
            tcx,
            target.sysroot_dir,
            cnum,
            name,
            crate_hash,
            target.exporter,
            &cache_dir.join(name),
        );
        if target.timing {
            eprintln!(
                "nanorust-export: {} defs={defs} bytes={} ms={:.1}",
                tcx.crate_name(cnum),
                out.len(),
                elapsed.as_secs_f64() * 1000.0
            );
        }
        return;
    }
    write_record(tcx, &path, out);
    mirror_sysroot_export(tcx, target.sysroot_dir, cnum, name, crate_hash, target.exporter, &path);
    if target.timing {
        eprintln!(
            "nanorust-export: {} defs={defs} bytes={} ms={:.1}",
            tcx.crate_name(cnum),
            out.len(),
            elapsed.as_secs_f64() * 1000.0
        );
    }
}

pub fn run(tcx: TyCtxt<'_>, dir: &Path) {
    let check = crate::env_flag("NANORUST_EXPORT_CHECK");
    let extern_mode = std::env::var("NANORUST_EXPORT_EXTERN").unwrap_or_default();
    let missing_mode = extern_mode == "missing";
    let cold_export = crate::env_flag("NANORUST_COLD_FRONT") || crate::env_flag("NANORUST_TRACE_RUSTC");
    let skip_export = if cold_export {
        tcx.crate_name(LOCAL_CRATE).as_str() == "build_script_build"
            || tcx.crate_types().iter().any(|ct| ct.to_string() == "proc-macro")
            || (tcx.crate_types().len() == 1 && tcx.crate_types()[0].to_string() == "bin")
    } else {
        skip_fastpath_crate(tcx)
    };
    if missing_mode && !check && !crate::env_flag("NANORUST_FRONT") && skip_export {
        return;
    }
    if let Err(error) = std::fs::create_dir_all(dir) {
        tcx.dcx().fatal(format!("nanorust-export: create {}: {error}", dir.display()));
    }
    arm_canary();
    let timing = crate::env_flag("NANORUST_EXPORT_TIMING");
    let mut out = Vec::new();
    let backend = backend_key(tcx);
    let local_exporter = exporter_key(tcx);
    let ext_exporter = extern_exporter_key(tcx);
    {
        let start = Instant::now();
        let name = record_name(tcx, LOCAL_CRATE);
        let path = dir.join(&name);
        let crate_hash = if tcx.needs_hir_hash() {
            tcx.crate_hash(LOCAL_CRATE).as_u128()
        } else {
            0
        };
        if !check && crate_hash != 0 && unchanged(&path, crate_hash, local_exporter) {
            if !missing_mode || timing {
                eprintln!(
                    "nanorust-export: {} unchanged ms={:.1}",
                    tcx.crate_name(LOCAL_CRATE),
                    start.elapsed().as_secs_f64() * 1000.0
                );
            }
        } else {
            let mut local_arc: Option<std::sync::Arc<Vec<u8>>> = None;
            let (defs, side) = if !check {
                local_arc = Some(local_bytes(tcx, crate_hash, local_exporter));
                (
                    0,
                    crate::export_check::Side {
                        tys: Vec::new(),
                        instances: Vec::new(),
                    },
                )
            } else {
                export_crate(tcx, LOCAL_CRATE, crate_hash, local_exporter, &mut out)
            };
            let written_bytes: &[u8] = local_arc.as_deref().map_or(out.as_slice(), Vec::as_slice);
            let elapsed = start.elapsed();
            if check {
                verify_export_check(tcx, LOCAL_CRATE, written_bytes, &side);
            }
            write_record(tcx, &path, written_bytes);
            if check || timing || !missing_mode {
                eprintln!(
                    "nanorust-export: {} defs={defs} bytes={} ms={:.1}",
                    tcx.crate_name(LOCAL_CRATE),
                    written_bytes.len(),
                    elapsed.as_secs_f64() * 1000.0
                );
            }
        }
    }
    let mut extern_crates: Vec<(String, CrateNum, u128)> = Vec::new();
    match extern_mode.as_str() {
        "1" => {
            for &cnum in tcx.crates(()).iter() {
                extern_crates.push((record_name(tcx, cnum), cnum, tcx.crate_hash(cnum).as_u128()));
            }
        }
        "missing" => {
            for &cnum in tcx.crates(()).iter() {
                if tcx.crate_name(cnum).as_str() == "compiler_builtins" || tcx.crate_dep_kind(cnum).macros_only() {
                    continue;
                }
                let name = record_name(tcx, cnum);
                let path = dir.join(&name);
                let crate_hash = tcx.crate_hash(cnum).as_u128();
                if !check && dir_has_fresh_record(&path, crate_hash, ext_exporter, backend) {
                    continue;
                }
                extern_crates.push((name, cnum, crate_hash));
            }
        }
        value if !value.is_empty() && value != "0" => {
            let names: Vec<&str> = value.split(',').collect();
            for &cnum in tcx.crates(()).iter() {
                if names.contains(&tcx.crate_name(cnum).as_str()) {
                    extern_crates.push((record_name(tcx, cnum), cnum, tcx.crate_hash(cnum).as_u128()));
                }
            }
        }
        _ => {}
    }
    if extern_crates.is_empty() {
        return;
    }
    extern_crates.sort_unstable_by(|a, b| a.0.cmp(&b.0));
    if missing_mode && !check {
        let cache_dir = nrx_cache_dir(ext_exporter);
        let sysroot_dir = sysroot_export_dir(tcx, ext_exporter);
        let lock_dir = cache_dir.as_deref().unwrap_or(dir);
        let target = ExternTarget {
            dir,
            cache_dir: cache_dir.as_deref(),
            sysroot_dir: sysroot_dir.as_deref(),
            exporter: ext_exporter,
            backend,
            timing,
        };
        let mut deferred: Vec<(String, CrateNum, u128)> = Vec::new();
        for (name, cnum, crate_hash) in extern_crates {
            let path = dir.join(&name);
            if dir_has_fresh_record(&path, crate_hash, ext_exporter, backend) {
                mirror_sysroot_export(tcx, sysroot_dir.as_deref(), cnum, &name, crate_hash, ext_exporter, &path);
                continue;
            }
            if crate_hash != 0
                && let Some(cache_dir) = cache_dir.as_deref()
            {
                let start = Instant::now();
                let cached = cache_dir.join(&name);
                if unchanged(&cached, crate_hash, ext_exporter) && link_or_copy_atomic(&cached, dir, &name, &path) {
                    mirror_sysroot_export(tcx, sysroot_dir.as_deref(), cnum, &name, crate_hash, ext_exporter, &cached);
                    if timing {
                        eprintln!(
                            "nanorust-export: {} cached ms={:.1}",
                            tcx.crate_name(cnum),
                            start.elapsed().as_secs_f64() * 1000.0
                        );
                    }
                    continue;
                }
            }
            let lock_path = lock_dir.join(format!("{name}.lock"));
            if let Some(_lock) = try_lock_file(&lock_path) {
                export_extern_locked(tcx, &target, cnum, &name, crate_hash, &mut out);
            } else {
                deferred.push((name, cnum, crate_hash));
            }
        }
        for (name, cnum, crate_hash) in deferred {
            let path = dir.join(&name);
            if dir_has_fresh_record(&path, crate_hash, ext_exporter, backend) {
                mirror_sysroot_export(tcx, sysroot_dir.as_deref(), cnum, &name, crate_hash, ext_exporter, &path);
                continue;
            }
            if crate_hash != 0
                && let Some(cache_dir) = cache_dir.as_deref()
            {
                let cached = cache_dir.join(&name);
                if unchanged(&cached, crate_hash, ext_exporter) && link_or_copy_atomic(&cached, dir, &name, &path) {
                    mirror_sysroot_export(tcx, sysroot_dir.as_deref(), cnum, &name, crate_hash, ext_exporter, &cached);
                    continue;
                }
            }
            let lock_path = lock_dir.join(format!("{name}.lock"));
            let _lock = lock_file_bounded(&lock_path);
            export_extern_locked(tcx, &target, cnum, &name, crate_hash, &mut out);
        }
        return;
    }
    for (name, cnum, crate_hash) in extern_crates {
        let start = Instant::now();
        let path = dir.join(&name);
        if !check && crate_hash != 0 && unchanged(&path, crate_hash, ext_exporter) {
            eprintln!(
                "nanorust-export: {} unchanged ms={:.1}",
                tcx.crate_name(cnum),
                start.elapsed().as_secs_f64() * 1000.0
            );
            continue;
        }
        let (defs, side) = tcx
            .dep_graph
            .with_ignore(|| export_crate(tcx, cnum, crate_hash, ext_exporter, &mut out));
        let elapsed = start.elapsed();
        if check {
            verify_export_check(tcx, cnum, &out, &side);
        }
        write_record(tcx, &path, &out);
        eprintln!(
            "nanorust-export: {} defs={defs} bytes={} ms={:.1}",
            tcx.crate_name(cnum),
            out.len(),
            elapsed.as_secs_f64() * 1000.0
        );
    }
}

fn all_monos() -> bool {
    match std::env::var("NANORUST_EXPORT_MONOS").as_deref() {
        Ok("all") => true,
        Ok("exported") => false,
        _ => std::env::var_os("CARGO_PKG_NAME").is_none() || std::env::var_os("CARGO_PRIMARY_PACKAGE").is_some(),
    }
}

fn record_name(tcx: TyCtxt<'_>, cnum: CrateNum) -> String {
    format!("{}-{:016x}.nrx", tcx.crate_name(cnum), tcx.stable_crate_id(cnum).as_u64())
}

fn kind_code(kind: DefKind) -> schema::DefKind {
    use schema::DefKind as K;
    match kind {
        DefKind::Mod => K::Mod,
        DefKind::Struct => K::Struct,
        DefKind::Union => K::Union,
        DefKind::Enum => K::Enum,
        DefKind::Variant => K::Variant,
        DefKind::Trait => K::Trait,
        DefKind::TyAlias => K::TyAlias,
        DefKind::ForeignTy => K::ForeignTy,
        DefKind::TraitAlias => K::TraitAlias,
        DefKind::AssocTy => K::AssocTy,
        DefKind::TyParam => K::TyParam,
        DefKind::Fn => K::Fn,
        DefKind::Const => K::Const,
        DefKind::ConstParam => K::ConstParam,
        DefKind::Static { .. } => K::Static,
        DefKind::Ctor(..) => K::Ctor,
        DefKind::AssocFn => K::AssocFn,
        DefKind::AssocConst => K::AssocConst,
        DefKind::Macro(_) => K::Macro,
        DefKind::ExternCrate => K::ExternCrate,
        DefKind::Use => K::Use,
        DefKind::ForeignMod => K::ForeignMod,
        DefKind::AnonConst => K::AnonConst,
        DefKind::OpaqueTy => K::OpaqueTy,
        DefKind::Field => K::Field,
        DefKind::LifetimeParam => K::LifetimeParam,
        DefKind::GlobalAsm => K::GlobalAsm,
        DefKind::Impl { .. } => K::Impl,
        DefKind::Closure => K::Closure,
        DefKind::SyntheticCoroutineBody => K::SyntheticCoroutineBody,
        _ => K::Other,
    }
}

fn int_code(int: Integer) -> u32 {
    match int {
        Integer::I8 => 0,
        Integer::I16 => 1,
        Integer::I32 => 2,
        Integer::I64 => 3,
        Integer::I128 => 4,
    }
}

pub type MemKey = (u8, u8, Box<[u8]>, Box<[(u64, u32)]>);
type MonoArgEntry = (u8, u32, Option<Vec<(u64, nanorust_ir::Type)>>);

pub struct Cx<'tcx> {
    pub tcx: TyCtxt<'tcx>,
    pub b: Builder,
    cnum: CrateNum,
    local_defs: Vec<u32>,
    defs: HashMap<DefId, u32>,
    krates: HashMap<CrateNum, u32>,
    source_files: HashMap<usize, u32>,
    abi_strs: HashMap<rustc_abi::ExternAbi, u32>,
    tys: HashMap<Ty<'tcx>, u32>,
    regions: HashMap<ty::Region<'tcx>, u32>,
    consts: HashMap<ty::Const<'tcx>, u32>,
    local_generics: Vec<(u32, bool)>,
    generics: HashMap<DefId, (u32, bool)>,
    layouts: HashMap<Ty<'tcx>, u32>,
    pub mir_consts: HashMap<(u8, u32, u32, u32, u128), u32>,
    pub allocs: HashMap<rustc_middle::mir::interpret::AllocId, u32>,
    pub ga_dedup: HashMap<(u8, u32, u32, u32), u32>,
    pub mem_dedup: HashMap<MemKey, u32>,
    check: bool,
    freeze: bool,
    layout_flags: u8,
    layout_infos: HashMap<Ty<'tcx>, Option<LayoutInfo<'tcx>>>,
    modules: Vec<DefId>,
    concrete_tys: Vec<ty::Unnormalized<'tcx, Ty<'tcx>>>,
    concrete_sigs: Vec<ty::Unnormalized<'tcx, ty::PolyFnSig<'tcx>>>,
    mono_candidates: Vec<MonoItem<'tcx>>,
    scratch_variants: Vec<(u32, u32, u128, u8, usize, usize)>,
    scratch_fields: Vec<(u32, u32, u32, u8)>,
    scratch_assoc: Vec<(u32, u8, u32, u32, u32, u8)>,
    scratch_u32: Vec<u32>,
    scratch_lay_variants: Vec<(u64, u8, u32, u32, usize, usize)>,
    scratch_lay_offsets: Vec<u64>,
    scratch_lay_ids: Vec<u32>,
    side: crate::export_check::Side<'tcx>,
}

fn skip_bodies_mode(check: bool) -> bool {
    !check && std::env::var("NANORUST_EXPORT_EXTERN").as_deref() == Ok("missing")
}

fn exporter_key(tcx: TyCtxt<'_>) -> u128 {
    let skip_bodies = skip_bodies_mode(crate::env_flag("NANORUST_EXPORT_CHECK"));
    let freeze = crate::env_flag("NANORUST_EXPORT_FREEZE");
    let flags = (all_monos() as u128) | ((shard_mode(tcx) as u128) << 1) | ((skip_bodies as u128) << 2) | ((freeze as u128) << 3);
    mix(backend_key(tcx), flags)
}

fn extern_exporter_key(tcx: TyCtxt<'_>) -> u128 {
    let skip_bodies = skip_bodies_mode(crate::env_flag("NANORUST_EXPORT_CHECK"));
    let freeze = crate::env_flag("NANORUST_EXPORT_FREEZE");
    let flags = (skip_bodies as u128) | ((freeze as u128) << 1) | (1u128 << 8);
    let mut hash = mix(backend_key(tcx), flags);
    for byte in tcx.sess.opts.target_triple.tuple().bytes() {
        hash = mix(hash, byte as u128);
    }
    hash
}

fn mix(hash: u128, value: u128) -> u128 {
    (hash ^ value).wrapping_mul(0x0000_0000_0100_0000_0000_0000_0000_013b)
}

fn backend_key(tcx: TyCtxt<'_>) -> u128 {
    let mut key = format!("{:?} ", tcx.sess.opts.unstable_opts.codegen_backend);
    if let Some(backend) = &tcx.sess.opts.unstable_opts.codegen_backend
        && let Ok(metadata) = std::fs::metadata(backend)
    {
        let modified = metadata
            .modified()
            .ok()
            .and_then(|time| time.duration_since(std::time::UNIX_EPOCH).ok());
        key.push_str(&format!("{backend} {} {:?}", metadata.len(), modified));
    }
    let mut hash: u128 = 0x6c62_272e_07bb_0142_62b8_2175_6295_c58d;
    for byte in key.bytes() {
        hash ^= byte as u128;
        hash = hash.wrapping_mul(0x0000_0000_0100_0000_0000_0000_0000_013b);
    }
    hash
}

fn read_meta(path: &Path) -> Option<[u128; 2]> {
    use std::io::{Read, Seek, SeekFrom};
    let mut file = std::fs::File::open(path).ok()?;
    let mut head = [0u8; META_HEAD_BYTES];
    file.read_exact(&mut head).ok()?;
    let word = |at: usize| u32::from_le_bytes(head[at..at + 4].try_into().expect("4 bytes"));
    if head[..8] != nanorust_export::MAGIC
        || word(8) != nanorust_export::VERSION
        || word(12) as usize != nanorust_export::section::SECTION_COUNT
    {
        return None;
    }
    let entry = nanorust_export::HEADER_BYTES + nanorust_export::SECTION_ENTRY_BYTES * S::Meta as usize;
    let offset = u64::from_le_bytes(head[entry..entry + 8].try_into().expect("8 bytes"));
    let rows = u64::from_le_bytes(head[entry + 8..entry + 16].try_into().expect("8 bytes"));
    if rows < 2 {
        return None;
    }
    let mut meta = [0u8; 32];
    file.seek(SeekFrom::Start(offset)).ok()?;
    file.read_exact(&mut meta).ok()?;
    Some([
        u128::from_le_bytes(meta[..16].try_into().expect("16 bytes")),
        u128::from_le_bytes(meta[16..].try_into().expect("16 bytes")),
    ])
}

fn unchanged(path: &Path, crate_hash: u128, exporter: u128) -> bool {
    let Some([previous_hash, previous_exporter]) = read_meta(path) else {
        return false;
    };
    let planted = nanorust_sim_core::armed(nanorust_sim_core::Canary::ExportStaleRecord);
    (planted || previous_hash == crate_hash) && previous_exporter == exporter
}

fn previous_local_record(tcx: TyCtxt<'_>, exporter: u128) -> Option<Vec<u8>> {
    let mut candidates = Vec::new();
    if let Some(incremental) = tcx.incr_comp_session
        && let Some(old) = incremental.old_session_directory.as_deref()
    {
        candidates.push(old.join(SESSION_RECORD));
    }
    if let Some(dir) = requested() {
        candidates.push(dir.join(record_name(tcx, LOCAL_CRATE)));
    }
    for path in candidates {
        if read_meta(&path).is_some_and(|[_, key]| key == exporter)
            && let Ok(bytes) = std::fs::read(&path)
        {
            return Some(bytes);
        }
    }
    None
}

fn export_crate<'tcx>(
    tcx: TyCtxt<'tcx>,
    cnum: CrateNum,
    crate_hash: u128,
    exporter: u128,
    out: &mut Vec<u8>,
) -> (usize, crate::export_check::Side<'tcx>) {
    let check = crate::env_flag("NANORUST_EXPORT_CHECK");
    let parallel = frontend_threads(tcx) > 1;
    let (mut hashed, local_def_count): (Vec<(DefId, rustc_hir::definitions::DefPathHash)>, usize) = if cnum == LOCAL_CRATE {
        if parallel {
            let defs: Vec<DefId> = tcx.iter_local_def_id().map(|def| def.to_def_id()).collect();
            let count = defs.iter().map(|d| d.index.as_usize()).max().map_or(0, |m| m + 1);
            let hashed = rustc_data_structures::sync::par_map(defs, |def| (def, tcx.def_path_hash(def)));
            (hashed, count)
        } else {
            let iter = tcx.iter_local_def_id();
            let mut hashed = Vec::with_capacity(iter.size_hint().0);
            let mut max_index = 0usize;
            for local in iter {
                let def = local.to_def_id();
                max_index = max_index.max(def.index.as_usize() + 1);
                hashed.push((def, tcx.def_path_hash(def)));
            }
            (hashed, max_index)
        }
    } else {
        let count = tcx.num_extern_def_ids(cnum);
        if parallel {
            let defs: Vec<DefId> = (0..count)
                .map(|index| DefId {
                    krate: cnum,
                    index: DefIndex::from_usize(index),
                })
                .collect();
            let hashed = rustc_data_structures::sync::par_map(defs, |def| (def, tcx.def_path_hash(def)));
            (hashed, count)
        } else {
            let mut hashed = Vec::with_capacity(count);
            for index in 0..count {
                let def = DefId {
                    krate: cnum,
                    index: DefIndex::from_usize(index),
                };
                hashed.push((def, tcx.def_path_hash(def)));
            }
            (hashed, count)
        }
    };
    let mut cx = Cx::new(tcx, cnum, check, local_def_count);
    hashed.sort_unstable_by_key(|&(_, hash)| hash);
    let root = cx.def(DefId {
        krate: cnum,
        index: rustc_hir::def_id::CRATE_DEF_INDEX,
    });
    assert!(root == 0, "the crate root is def 0");
    let timing = crate::env_flag("NANORUST_EXPORT_TIMING");
    let start = Instant::now();
    let incremental = cnum == LOCAL_CRATE && tcx.dep_graph.is_fully_enabled();
    let skip_bodies = skip_bodies_mode(check);
    let prev_bytes = if cnum == LOCAL_CRATE
        && incremental
        && !skip_bodies
        && !check
        && !nanorust_sim_core::armed(nanorust_sim_core::Canary::ExportMirMove)
        && !nanorust_sim_core::armed(nanorust_sim_core::Canary::ExportFieldOffset)
    {
        previous_local_record(tcx, exporter)
    } else {
        None
    };
    let prev_record = prev_bytes.as_deref().and_then(|bytes| nanorust_export::Record::parse(bytes).ok());
    if !incremental && frontend_threads(tcx) > 1 {
        rustc_data_structures::sync::par_for_each_in(hashed.as_slice(), |&(def, _)| {
            let kind = tcx.def_kind(def);
            match kind {
                DefKind::Struct | DefKind::Union | DefKind::Enum => {
                    let _ = tcx.generics_of(def);
                    let _ = tcx.clauses_of(def);
                    let _ = tcx.type_of(def);
                    let _ = tcx.adt_def(def);
                }
                DefKind::Fn | DefKind::AssocFn => {
                    let _ = tcx.generics_of(def);
                    let _ = tcx.clauses_of(def);
                    let _ = tcx.fn_sig(def);
                    let _ = tcx.codegen_fn_attrs(def);
                }
                DefKind::Impl { .. } | DefKind::Trait => {
                    let _ = tcx.generics_of(def);
                    let _ = tcx.clauses_of(def);
                }
                _ => {}
            }
        });
    }
    let mut exported = 0;
    for &(def, hash) in &hashed {
        let (hi, lo) = hash.0.split();
        let hash128 = ((hi.as_u64() as u128) << 64) | lo.as_u64() as u128;
        if cx.item(def, hash128) {
            exported += 1;
        }
    }
    let only_items_done = start.elapsed();
    cx.export_concrete_layouts();
    let layouts_done = start.elapsed();
    let modules = std::mem::take(&mut cx.modules);
    cx.children(&modules);
    let items_done = start.elapsed();
    if !skip_bodies {
        cx.bodies(&hashed, prev_record.as_ref());
    }
    let bodies_done = start.elapsed();
    if cnum == LOCAL_CRATE {
        for (item, def) in tcx.lang_items().iter() {
            if def.is_local() {
                let name = cx.b.str(item.name().as_str());
                let def = cx.def(def);
                cx.b.push(S::LangName, name as u128);
                cx.b.push(S::LangDef, def as u128);
            }
        }
    } else {
        for &(def, item) in tcx.defined_lang_items(cnum) {
            let name = cx.b.str(item.name().as_str());
            let def = cx.def(def);
            cx.b.push(S::LangName, name as u128);
            cx.b.push(S::LangDef, def as u128);
        }
    }
    if cnum == LOCAL_CRATE && shard_mode(tcx) {
        if !crate::env_flag("NANORUST_EXPORT_SHARDS") && tcx.crate_types().iter().any(|ct| ct.to_string() != "bin") {
            cx.extern_monos(LOCAL_CRATE);
        }
    } else if cnum == LOCAL_CRATE && all_monos() {
        cx.monos();
    } else {
        cx.extern_monos(cnum);
    }
    if timing {
        eprintln!(
            "nanorust-export: timing {} items={:.1}ms concrete={:.1}ms children={:.1}ms bodies={:.1}ms monos={:.1}ms layouts={} monos={}",
            tcx.crate_name(cnum),
            only_items_done.as_secs_f64() * 1000.0,
            (layouts_done - only_items_done).as_secs_f64() * 1000.0,
            (items_done - layouts_done).as_secs_f64() * 1000.0,
            (bodies_done - items_done).as_secs_f64() * 1000.0,
            (start.elapsed() - bodies_done).as_secs_f64() * 1000.0,
            cx.b.rows(S::LayTy),
            cx.b.rows(S::MonoDef)
        );
    }
    cx.b.push(S::Meta, crate_hash);
    cx.b.push(S::Meta, exporter);
    let krate = tcx.crate_name(cnum);
    let stable = tcx.stable_crate_id(cnum).as_u64();
    cx.b.finish(krate.as_str(), stable, out);
    (exported, cx.side)
}

impl<'tcx> Cx<'tcx> {
    fn new(tcx: TyCtxt<'tcx>, cnum: CrateNum, check: bool, local_def_count: usize) -> Cx<'tcx> {
        let foreign_cap = (local_def_count / 4).max(64);
        let ty_cap = local_def_count.saturating_mul(2).max(128);
        let reg_cap = local_def_count.clamp(64, 4096);
        let const_cap = (local_def_count / 4).max(64);
        let layout_cap = (local_def_count / 8).max(64);
        Cx {
            tcx,
            b: Builder::new(),
            cnum,
            local_defs: vec![NONE; local_def_count],
            defs: HashMap::with_capacity_and_hasher(foreign_cap, Default::default()),
            krates: HashMap::with_capacity_and_hasher(32, Default::default()),
            source_files: HashMap::with_capacity_and_hasher(if cnum == LOCAL_CRATE { 64 } else { 0 }, Default::default()),
            abi_strs: HashMap::with_capacity_and_hasher(16, Default::default()),
            tys: HashMap::with_capacity_and_hasher(ty_cap, Default::default()),
            regions: HashMap::with_capacity_and_hasher(reg_cap, Default::default()),
            consts: HashMap::with_capacity_and_hasher(const_cap, Default::default()),
            local_generics: vec![(NONE, false); local_def_count],
            generics: HashMap::with_capacity_and_hasher(foreign_cap, Default::default()),
            layouts: HashMap::with_capacity_and_hasher(layout_cap, Default::default()),
            mir_consts: HashMap::with_capacity_and_hasher(const_cap, Default::default()),
            allocs: HashMap::default(),
            ga_dedup: HashMap::default(),
            mem_dedup: HashMap::default(),
            check,
            freeze: crate::env_flag("NANORUST_EXPORT_FREEZE"),
            layout_flags: 0,
            layout_infos: HashMap::default(),
            modules: Vec::with_capacity((local_def_count / 16).max(16)),
            concrete_tys: Vec::with_capacity((local_def_count / 4).max(32)),
            concrete_sigs: Vec::with_capacity((local_def_count / 4).max(32)),
            mono_candidates: Vec::with_capacity((local_def_count / 4).max(32)),
            scratch_variants: Vec::with_capacity(16),
            scratch_fields: Vec::with_capacity(32),
            scratch_assoc: Vec::with_capacity(32),
            scratch_u32: Vec::with_capacity(32),
            scratch_lay_variants: Vec::with_capacity(16),
            scratch_lay_offsets: Vec::with_capacity(32),
            scratch_lay_ids: Vec::with_capacity(16),
            side: crate::export_check::Side {
                tys: Vec::new(),
                instances: Vec::new(),
            },
        }
    }

    #[inline]
    fn cached_def(&self, def: DefId) -> Option<u32> {
        if def.krate == self.cnum
            && let Some(&id) = self.local_defs.get(def.index.as_usize())
        {
            return (id != NONE).then_some(id);
        }
        self.defs.get(&def).copied()
    }

    #[inline]
    fn cache_def(&mut self, def: DefId, id: u32) {
        if def.krate == self.cnum
            && let Some(slot) = self.local_defs.get_mut(def.index.as_usize())
        {
            *slot = id;
        } else {
            self.defs.insert(def, id);
        }
    }

    pub fn def(&mut self, def: DefId) -> u32 {
        if let Some(id) = self.cached_def(def) {
            return id;
        }
        let (hi, lo) = self.tcx.def_path_hash(def).0.split();
        let hash = ((hi.as_u64() as u128) << 64) | lo.as_u64() as u128;
        let kind = self.tcx.def_kind(def);
        self.def_with_hash_kind(def, hash, kind)
    }

    fn def_with_hash_kind(&mut self, def: DefId, hash: u128, kind: DefKind) -> u32 {
        if let Some(id) = self.cached_def(def) {
            return id;
        }
        if let Some(id) = self.b.def_of(hash) {
            self.cache_def(def, id);
            return id;
        }
        let tcx = self.tcx;
        let path_sym = if def.index == rustc_hir::def_id::CRATE_DEF_INDEX {
            None
        } else {
            Some(tcx.def_key(def).disambiguated_data.as_sym(true))
        };
        let path = path_sym.as_ref().map(|sym| sym.as_str()).unwrap_or("");
        let name_sym = tcx.opt_item_name(def);
        let name = name_sym.as_ref().map(|sym| sym.as_str()).unwrap_or("");
        let mut flags = 0;
        if def.krate != self.cnum {
            flags |= schema::DEF_FOREIGN;
        }
        let krate = if let Some(&id) = self.krates.get(&def.krate) {
            id
        } else {
            let sym = tcx.crate_name(def.krate);
            let id = self.b.str(sym.as_str());
            self.krates.insert(def.krate, id);
            id
        };
        let id = self.b.def_with_krate(hash, path, name, kind_code(kind), krate, flags);
        self.cache_def(def, id);
        if let Some(parent) = tcx.opt_parent(def) {
            let parent = self.def(parent);
            self.b.set(S::DefParent, id, parent as u128);
        }
        id
    }

    fn abi_str(&mut self, abi: rustc_abi::ExternAbi) -> u32 {
        if let Some(&id) = self.abi_strs.get(&abi) {
            return id;
        }
        let formatted = format!("{abi}");
        let id = self.b.str(formatted.trim_matches('"'));
        self.abi_strs.insert(abi, id);
        id
    }

    fn def_span_cached(&mut self, def: DefId) -> Option<(u32, u32, u32)> {
        let tcx = self.tcx;
        let span = match def.as_local() {
            Some(local) => tcx.source_span(local),
            None => tcx.def_span(def),
        };
        let span = span.source_callsite();
        if span.is_dummy() {
            return None;
        }
        let map = tcx.sess.source_map();
        let lo = map.lookup_byte_offset(span.lo());
        let hi = map.lookup_byte_offset(span.hi());
        if !std::sync::Arc::ptr_eq(&lo.sf, &hi.sf) {
            return None;
        }
        let key = std::sync::Arc::as_ptr(&lo.sf) as usize;
        let file = if let Some(&id) = self.source_files.get(&key) {
            id
        } else {
            let name = lo.sf.name.prefer_local_unconditionally().to_string();
            let id = self.b.str(&name);
            self.source_files.insert(key, id);
            id
        };
        Some((file, lo.pos.0, hi.pos.0))
    }

    pub fn flag(&mut self, id: u32, flag: u8) {
        let flags = self.b.get(S::DefFlags, id) as u8 | flag;
        self.b.set(S::DefFlags, id, flags as u128);
    }

    fn item(&mut self, def: DefId, hash: u128) -> bool {
        let tcx = self.tcx;
        let kind = tcx.def_kind(def);
        let exported = matches!(
            kind,
            DefKind::Mod
                | DefKind::Struct
                | DefKind::Union
                | DefKind::Enum
                | DefKind::Variant
                | DefKind::Trait
                | DefKind::TyAlias
                | DefKind::ForeignTy
                | DefKind::TraitAlias
                | DefKind::AssocTy
                | DefKind::Fn
                | DefKind::Const
                | DefKind::Static { nested: false, .. }
                | DefKind::Ctor(..)
                | DefKind::AssocFn
                | DefKind::AssocConst
                | DefKind::Impl { .. }
                | DefKind::OpaqueTy
                | DefKind::Macro(_)
        );
        if !exported {
            return false;
        }
        if matches!(kind, DefKind::Mod | DefKind::Enum | DefKind::Trait) {
            self.modules.push(def);
        }
        let id = self.def_with_hash_kind(def, hash, kind);
        if def.is_local()
            && let Some((file, lo, hi)) = self.def_span_cached(def)
        {
            self.b.set(S::DefSpanFile, id, file as u128);
            self.b.set(S::DefSpanLo, id, lo as u128);
            self.b.set(S::DefSpanHi, id, hi as u128);
        }
        let is_public = !matches!(
            kind,
            DefKind::Impl { .. } | DefKind::Ctor(..) | DefKind::OpaqueTy | DefKind::Static { nested: true, .. }
        ) && tcx.visibility(def).is_public();
        if is_public {
            self.flag(id, schema::DEF_PUBLIC);
        }
        match kind {
            DefKind::Struct | DefKind::Union | DefKind::Enum => {
                let (generics, zero_gen) = self.generics(def);
                self.b.set(S::DefGenerics, id, generics as u128);
                let raw_ty = tcx.type_of(def).instantiate_identity().skip_normalization();
                let ty = self.ty(raw_ty);
                self.b.set(S::DefType, id, ty as u128);
                let adt = self.adt(def);
                self.b.set(S::DefExtra, id, adt as u128);
                if zero_gen {
                    self.layout(raw_ty);
                }
            }
            DefKind::Trait => {
                let (generics, _) = self.generics(def);
                self.b.set(S::DefGenerics, id, generics as u128);
                let row = self.trait_row(def);
                self.b.set(S::DefExtra, id, row as u128);
            }
            DefKind::Impl { .. } => {
                let (generics, zero_gen) = self.generics(def);
                self.b.set(S::DefGenerics, id, generics as u128);
                let (row, raw_self) = self.impl_row(def);
                self.b.set(S::DefExtra, id, row as u128);
                if zero_gen {
                    self.concrete_tys.push(raw_self);
                }
            }
            DefKind::Fn | DefKind::AssocFn | DefKind::Ctor(_, CtorKind::Fn) => {
                let zero_gen = if !matches!(kind, DefKind::Ctor(..)) {
                    let (generics, zero_gen) = self.generics(def);
                    self.b.set(S::DefGenerics, id, generics as u128);
                    zero_gen
                } else {
                    false
                };
                let raw_sig = tcx.fn_sig(def).instantiate_identity();
                let poly_sig = raw_sig.skip_normalization();
                let sig = self.fn_sig(poly_sig);
                self.b.set(S::DefType, id, sig as u128);
                let is_mir = tcx.is_mir_available(def);
                if is_mir {
                    self.flag(id, schema::DEF_MIR);
                }
                if tcx.is_const_fn(def) {
                    self.flag(id, schema::DEF_CONST_FN);
                }
                if !matches!(kind, DefKind::Ctor(..)) && tcx.cross_crate_inlinable(def) {
                    self.flag(id, schema::DEF_INLINE);
                }
                if tcx
                    .codegen_fn_attrs(def)
                    .flags
                    .contains(rustc_middle::middle::codegen_fn_attrs::CodegenFnAttrFlags::TRACK_CALLER)
                {
                    self.flag(id, schema::DEF_TRACK_CALLER);
                }
                let is_intrinsic = tcx.intrinsic(def).is_some();
                if is_intrinsic {
                    self.flag(id, schema::DEF_INTRINSIC);
                }
                if zero_gen && !is_intrinsic && matches!(kind, DefKind::Fn | DefKind::AssocFn) {
                    self.concrete_sigs.push(raw_sig);
                    let inner_sig = poly_sig.skip_binder();
                    if !inner_sig.c_variadic()
                        && matches!(
                            inner_sig.abi(),
                            rustc_abi::ExternAbi::Rust
                                | rustc_abi::ExternAbi::C { .. }
                                | rustc_abi::ExternAbi::System { .. }
                                | rustc_abi::ExternAbi::SysV64 { .. }
                                | rustc_abi::ExternAbi::Win64 { .. }
                                | rustc_abi::ExternAbi::Aapcs { .. }
                                | rustc_abi::ExternAbi::RustCold
                        )
                    {
                        let is_foreign = tcx.is_foreign_item(def);
                        let ok = is_foreign
                            || ((self.cnum == LOCAL_CRATE || is_public) && (kind != DefKind::AssocFn || self.defaultness(def).0) && is_mir);
                        if ok {
                            self.mono_candidates.push(MonoItem::Fn(Instance::mono(tcx, def)));
                        }
                    }
                }
            }
            DefKind::Const | DefKind::AssocConst | DefKind::Static { nested: false, .. } | DefKind::TyAlias => {
                let zero_gen = if !matches!(kind, DefKind::Static { .. }) {
                    let (generics, zero_gen) = self.generics(def);
                    self.b.set(S::DefGenerics, id, generics as u128);
                    zero_gen
                } else {
                    tcx.generics_of(def).count() == 0
                };
                if def_has_type_of(tcx, def) {
                    let raw_ty = tcx.type_of(def).instantiate_identity();
                    let ty = raw_ty.skip_normalization();
                    let ty_id = self.ty(ty);
                    self.b.set(S::DefType, id, ty_id as u128);
                    if zero_gen {
                        self.concrete_tys.push(raw_ty);
                    }
                    let has_value = kind != DefKind::AssocConst || self.defaultness(def).0;
                    if matches!(kind, DefKind::Const | DefKind::AssocConst)
                        && has_value
                        && zero_gen
                        && let Ok(value) = tcx.const_eval_poly(def)
                    {
                        let value = self.mir_const(rustc_middle::mir::Const::Val(value, ty));
                        self.b.set(S::DefExtra, id, value as u128);
                    }
                }
                if matches!(kind, DefKind::Static { nested: false, .. })
                    && zero_gen
                    && (tcx.is_foreign_item(def) || self.cnum == LOCAL_CRATE || is_public)
                {
                    self.mono_candidates.push(MonoItem::Static(def));
                }
            }
            DefKind::AssocTy | DefKind::OpaqueTy => {
                let (generics, _) = self.generics(def);
                self.b.set(S::DefGenerics, id, generics as u128);
                if def_has_type_of(tcx, def) {
                    let ty = self.ty(tcx.type_of(def).instantiate_identity().skip_normalization());
                    self.b.set(S::DefType, id, ty as u128);
                }
                if kind == DefKind::OpaqueTy || matches!(tcx.associated_item(def).container, ty::AssocContainer::Trait) {
                    let raw_bounds = tcx.explicit_item_bounds(def).skip_binder();
                    let bounds = if raw_bounds.is_empty() {
                        0
                    } else if raw_bounds.len() <= 8 {
                        let mut buf = [0u32; 8];
                        for (i, &(clause, _)) in raw_bounds.iter().enumerate() {
                            buf[i] = tagged(TAG_PRED, self.clause(clause));
                        }
                        self.b.list(&buf[..raw_bounds.len()])
                    } else {
                        let items: Vec<u32> = raw_bounds
                            .iter()
                            .map(|&(clause, _)| tagged(TAG_PRED, self.clause(clause)))
                            .collect();
                        self.b.list(&items)
                    };
                    self.b.set(S::DefExtra, id, bounds as u128);
                }
            }
            _ => {}
        }
        true
    }

    pub fn args(&mut self, args: ty::GenericArgs<'tcx>) -> u32 {
        let len = args.len();
        if len == 0 {
            return 0;
        }
        if len <= 8 {
            let mut buf = [0u32; 8];
            for (i, arg) in args.iter().enumerate() {
                buf[i] = self.arg(arg);
            }
            return self.b.list(&buf[..len]);
        }
        let items: Vec<u32> = args.iter().map(|arg| self.arg(arg)).collect();
        self.b.list(&items)
    }

    pub fn arg(&mut self, arg: ty::GenericArg<'tcx>) -> u32 {
        match arg.kind() {
            GenericArgKind::Type(ty) => tagged(TAG_TY, self.ty(ty)),
            GenericArgKind::Lifetime(region) => tagged(TAG_REGION, self.region(region)),
            GenericArgKind::Const(konst) => tagged(TAG_CONST, self.konst(konst)),
        }
    }

    fn term(&mut self, term: ty::Term<'tcx>) -> u32 {
        match term.kind() {
            ty::TermKind::Ty(ty) => tagged(TAG_TY, self.ty(ty)),
            ty::TermKind::Const(konst) => tagged(TAG_CONST, self.konst(konst)),
        }
    }

    fn tys(&mut self, tys: &[Ty<'tcx>]) -> u32 {
        let len = tys.len();
        if len == 0 {
            return 0;
        }
        if len <= 8 {
            let mut buf = [0u32; 8];
            for (i, &ty) in tys.iter().enumerate() {
                buf[i] = tagged(TAG_TY, self.ty(ty));
            }
            return self.b.list(&buf[..len]);
        }
        let items: Vec<u32> = tys.iter().map(|&ty| tagged(TAG_TY, self.ty(ty))).collect();
        self.b.list(&items)
    }

    fn fn_sig(&mut self, sig: ty::PolyFnSig<'tcx>) -> u32 {
        let bound = sig.bound_vars().len() as u32;
        let sig = sig.skip_binder();
        let mut flags = 0;
        if sig.safety().is_unsafe() {
            flags |= schema::FN_PTR_UNSAFE;
        }
        if sig.c_variadic() {
            flags |= schema::FN_PTR_VARIADIC;
        }
        let abi = self.abi_str(sig.abi());
        let list = self.tys(sig.inputs_and_output);
        self.b.ty(schema::Ty::FnPtr, flags, bound, abi, list)
    }

    pub fn region(&mut self, region: ty::Region<'tcx>) -> u32 {
        if let Some(&id) = self.regions.get(&region) {
            return id;
        }
        use schema::Region as K;
        let id = match region.kind() {
            ty::ReStatic => self.b.region(K::Static, 0, 0),
            ty::ReErased => self.b.region(K::Erased, 0, 0),
            ty::ReEarlyParam(param) => {
                let name = self.b.str(param.name.as_str());
                self.b.region(K::EarlyParam, param.index, name)
            }
            ty::ReBound(index, bound) => self.b.region(K::Bound, bound_index(index), bound.var.as_u32()),
            ty::ReLateParam(_) => self.b.region(K::LateParam, 0, 0),
            ty::RePlaceholder(_) => self.b.region(K::Placeholder, 0, 0),
            ty::ReVar(var) => self.b.region(K::Var, var.as_u32(), 0),
            ty::ReError(_) => self.b.region(K::Error, 0, 0),
        };
        self.regions.insert(region, id);
        id
    }

    pub fn konst(&mut self, konst: ty::Const<'tcx>) -> u32 {
        if let Some(&id) = self.consts.get(&konst) {
            return id;
        }
        use schema::Const as K;
        let id = match konst.kind() {
            ty::ConstKind::Param(param) => {
                let name = self.b.str(param.name.as_str());
                self.b.konst(K::Param, param.index, name, 0, 0)
            }
            ty::ConstKind::Value(value) => {
                let ty = self.ty(value.ty);
                match value.valtree.try_to_leaf() {
                    Some(leaf) => self.b.konst(K::Leaf, ty, leaf.size().bytes() as u32, 0, leaf.to_bits_unchecked()),
                    None => {
                        let branches = value.valtree.try_to_branch().unwrap_or_default();
                        let list = if branches.is_empty() {
                            0
                        } else if branches.len() <= 8 {
                            let mut buf = [0u32; 8];
                            for (i, child) in branches.iter().enumerate() {
                                buf[i] = tagged(TAG_CONST, self.konst(child));
                            }
                            self.b.list(&buf[..branches.len()])
                        } else {
                            let children: Vec<u32> = branches.iter().map(|child| tagged(TAG_CONST, self.konst(child))).collect();
                            self.b.list(&children)
                        };
                        self.b.konst(K::Branch, ty, 0, list, 0)
                    }
                }
            }
            ty::ConstKind::Alias(_, alias) => {
                let def = match alias.kind {
                    ty::AliasConstKind::Projection { def_id } => def_id,
                    ty::AliasConstKind::InherentSelf { def_id } | ty::AliasConstKind::InherentImpl { def_id } => def_id,
                    ty::AliasConstKind::Free { def_id } => def_id,
                    ty::AliasConstKind::Anon { def_id } => def_id,
                };
                let def = self.def(def);
                let list = self.args(alias.args);
                self.b.konst(K::Unevaluated, def, 0, list, 0)
            }
            ty::ConstKind::Bound(index, bound) => self.b.konst(K::Bound, bound_index(index), bound.var.as_u32(), 0, 0),
            ty::ConstKind::Expr(_) => self.b.konst(K::Expr, 0, 0, 0, 0),
            ty::ConstKind::Error(_) => self.b.konst(K::Error, 0, 0, 0, 0),
            ty::ConstKind::Placeholder(_) => self.b.konst(K::Placeholder, 0, 0, 0, 0),
            ty::ConstKind::Infer(_) => self.b.konst(K::Infer, 0, 0, 0, 0),
        };
        self.consts.insert(konst, id);
        id
    }

    pub fn ty(&mut self, ty: Ty<'tcx>) -> u32 {
        if let Some(&id) = self.tys.get(&ty) {
            return id;
        }
        use schema::Ty as K;
        let id = match *ty.kind() {
            ty::Bool => self.b.ty(K::Bool, 0, 0, 0, 0),
            ty::Char => self.b.ty(K::Char, 0, 0, 0, 0),
            ty::Int(int) => self.b.ty(K::Int, int as u32, 0, 0, 0),
            ty::Uint(uint) => self.b.ty(K::Uint, uint as u32, 0, 0, 0),
            ty::Float(float) => self.b.ty(K::Float, float as u32, 0, 0, 0),
            ty::Str => self.b.ty(K::Str, 0, 0, 0, 0),
            ty::Never => self.b.ty(K::Never, 0, 0, 0, 0),
            ty::Adt(adt, args) => {
                let def = self.def(adt.did());
                let list = self.args(args);
                self.b.ty(K::Adt, def, 0, 0, list)
            }
            ty::Foreign(def) => {
                let def = self.def(def);
                self.b.ty(K::Foreign, def, 0, 0, 0)
            }
            ty::Array(element, len) => {
                let element = self.ty(element);
                let len = self.konst(len);
                self.b.ty(K::Array, element, len, 0, 0)
            }
            ty::Pat(base, _) => {
                let base = self.ty(base);
                self.b.ty(K::Pat, base, 0, 0, 0)
            }
            ty::Slice(element) => {
                let element = self.ty(element);
                self.b.ty(K::Slice, element, 0, 0, 0)
            }
            ty::RawPtr(pointee, mutability) => {
                let pointee = self.ty(pointee);
                self.b.ty(K::RawPtr, pointee, mutability.is_mut() as u32, 0, 0)
            }
            ty::Ref(region, pointee, mutability) => {
                let pointee = self.ty(pointee);
                let region = self.region(region);
                self.b.ty(K::Ref, pointee, mutability.is_mut() as u32, region, 0)
            }
            ty::FnDef(def, args) => {
                let def = self.def(def);
                let list = self.args(args.skip_binder());
                self.b.ty(K::FnDef, def, 0, 0, list)
            }
            ty::FnPtr(sig_tys, header) => {
                let bound = sig_tys.bound_vars().len() as u32;
                let mut flags = 0;
                if header.safety().is_unsafe() {
                    flags |= schema::FN_PTR_UNSAFE;
                }
                if header.c_variadic() {
                    flags |= schema::FN_PTR_VARIADIC;
                }
                let abi = self.abi_str(header.abi());
                let list = self.tys(sig_tys.skip_binder().inputs_and_output);
                self.b.ty(K::FnPtr, flags, bound, abi, list)
            }
            ty::UnsafeBinder(_) => self.b.ty(K::UnsafeBinder, 0, 0, 0, 0),
            ty::Dynamic(preds, region) => {
                let list = if preds.is_empty() {
                    0
                } else if preds.len() <= 8 {
                    let mut buf = [0u32; 8];
                    for (i, pred) in preds.iter().enumerate() {
                        buf[i] = tagged(TAG_PRED, self.existential(pred));
                    }
                    self.b.list(&buf[..preds.len()])
                } else {
                    let items: Vec<u32> = preds.iter().map(|pred| tagged(TAG_PRED, self.existential(pred))).collect();
                    self.b.list(&items)
                };
                let region = self.region(region);
                self.b.ty(K::Dynamic, region, 0, 0, list)
            }
            ty::Closure(def, args) => self.def_args(K::Closure, def, args),
            ty::CoroutineClosure(def, args) => self.def_args(K::CoroutineClosure, def, args),
            ty::Coroutine(def, args) => self.def_args(K::Coroutine, def, args),
            ty::CoroutineWitness(def, args) => self.def_args(K::CoroutineWitness, def, args),
            ty::Tuple(tys) => {
                let list = self.tys(tys);
                self.b.ty(K::Tuple, 0, 0, 0, list)
            }
            ty::Alias(_, alias) => {
                let (code, def) = match alias.kind {
                    ty::AliasTyKind::Projection { def_id } => (schema::ALIAS_PROJECTION, def_id),
                    ty::AliasTyKind::Inherent { def_id } => (schema::ALIAS_INHERENT, def_id),
                    ty::AliasTyKind::Opaque { def_id } => (schema::ALIAS_OPAQUE, def_id),
                    ty::AliasTyKind::Free { def_id } => (schema::ALIAS_FREE, def_id),
                };
                let def = self.def(def);
                let list = self.args(alias.args);
                self.b.ty(K::Alias, code, def, 0, list)
            }
            ty::Param(param) => {
                let name = self.b.str(param.name.as_str());
                self.b.ty(K::Param, param.index, name, 0, 0)
            }
            ty::Bound(index, bound) => self.b.ty(K::Bound, bound_index(index), bound.var.as_u32(), 0, 0),
            ty::Placeholder(_) | ty::Infer(_) => self.b.ty(K::Placeholder, 0, 0, 0, 0),
            ty::Error(_) => self.b.ty(K::Error, 0, 0, 0, 0),
        };
        self.tys.insert(ty, id);
        if self.check {
            if self.side.tys.len() <= id as usize {
                self.side.tys.resize(id as usize + 1, None);
            }
            if self.side.tys[id as usize].is_none() {
                self.side.tys[id as usize] = Some(ty);
            }
        }
        id
    }

    fn def_args(&mut self, kind: schema::Ty, def: DefId, args: ty::GenericArgs<'tcx>) -> u32 {
        let def = self.def(def);
        let list = self.args(args);
        self.b.ty(kind, def, 0, 0, list)
    }

    pub fn existential(&mut self, pred: ty::PolyExistentialPredicate<'tcx>) -> u32 {
        use schema::Pred as K;
        let bound = pred.bound_vars().len() as u32;
        match pred.skip_binder() {
            ty::ExistentialPredicate::Trait(trait_ref) => {
                let def = self.def(trait_ref.def_id);
                let list = self.args(trait_ref.args);
                self.b.pred(K::ExTrait, def, list, 0, bound)
            }
            ty::ExistentialPredicate::Projection(projection) => {
                let def = self.def(projection.def_id);
                let list = self.args(projection.args);
                let term = self.term(projection.term);
                self.b.pred(K::ExProjection, def, list, term, bound)
            }
            ty::ExistentialPredicate::AutoTrait(def) => {
                let def = self.def(def);
                self.b.pred(K::ExAuto, def, 0, 0, bound)
            }
        }
    }

    fn clause(&mut self, clause: ty::Clause<'tcx>) -> u32 {
        use schema::Pred as K;
        let kind = clause.kind();
        let bound = kind.bound_vars().len() as u32;
        match kind.skip_binder() {
            ty::ClauseKind::Trait(predicate) => {
                let def = self.def(predicate.trait_ref.def_id);
                let list = self.args(predicate.trait_ref.args);
                let polarity = match predicate.polarity {
                    ty::ClausePolarity::Positive => schema::POLARITY_POSITIVE,
                    ty::ClausePolarity::Negative => schema::POLARITY_NEGATIVE,
                };
                self.b.pred(K::Trait, def, list, polarity, bound)
            }
            ty::ClauseKind::Projection(projection) => {
                let def = self.def(projection.projection_term.expect_projection_def_id());
                let list = self.args(projection.projection_term.args);
                let term = self.term(projection.term);
                self.b.pred(K::Projection, def, list, term, bound)
            }
            ty::ClauseKind::TypeOutlives(ty::OutlivesClause(ty, region)) => {
                let items = [tagged(TAG_TY, self.ty(ty)), tagged(TAG_REGION, self.region(region))];
                let list = self.b.list(&items);
                self.b.pred(K::TypeOutlives, NONE, list, 0, bound)
            }
            ty::ClauseKind::RegionOutlives(ty::OutlivesClause(a, region)) => {
                let items = [tagged(TAG_REGION, self.region(a)), tagged(TAG_REGION, self.region(region))];
                let list = self.b.list(&items);
                self.b.pred(K::RegionOutlives, NONE, list, 0, bound)
            }
            ty::ClauseKind::ConstArgHasType(konst, ty) => {
                let items = [tagged(TAG_CONST, self.konst(konst)), tagged(TAG_TY, self.ty(ty))];
                let list = self.b.list(&items);
                self.b.pred(K::ConstArgHasType, NONE, list, 0, bound)
            }
            ty::ClauseKind::WellFormed(term) => {
                let items = [self.term(term)];
                let list = self.b.list(&items);
                self.b.pred(K::WellFormed, NONE, list, 0, bound)
            }
            ty::ClauseKind::HostEffect(effect) => {
                let def = self.def(effect.trait_ref.def_id);
                let list = self.args(effect.trait_ref.args);
                self.b.pred(K::HostEffect, def, list, 0, bound)
            }
            ty::ClauseKind::ConstEvaluatable(konst) => {
                let items = [tagged(TAG_CONST, self.konst(konst))];
                let list = self.b.list(&items);
                self.b.pred(K::Other, NONE, list, 0, bound)
            }
            _ => self.b.pred(K::Other, NONE, 0, 0, bound),
        }
    }

    fn generics(&mut self, def: DefId) -> (u32, bool) {
        if def.krate == self.cnum
            && let Some(&entry) = self.local_generics.get(def.index.as_usize())
            && entry.0 != NONE
        {
            return entry;
        }
        if let Some(&entry) = self.generics.get(&def) {
            return entry;
        }
        let tcx = self.tcx;
        let generics = tcx.generics_of(def);
        let zero_gen = generics.count() == 0;
        let parent = generics.parent.map(|parent| self.generics(parent).0).unwrap_or(NONE);
        let raw_clauses = tcx.clauses_of(def).clauses;
        let preds = if raw_clauses.is_empty() {
            0
        } else if raw_clauses.len() <= 8 {
            let mut buf = [0u32; 8];
            for (i, &(clause, _)) in raw_clauses.iter().enumerate() {
                buf[i] = tagged(TAG_PRED, self.clause(clause));
            }
            self.b.list(&buf[..raw_clauses.len()])
        } else {
            let clauses: Vec<u32> = raw_clauses
                .iter()
                .map(|&(clause, _)| tagged(TAG_PRED, self.clause(clause)))
                .collect();
            self.b.list(&clauses)
        };
        let own_len = generics.own_params.len();
        let mut stack_params = [(0u32, 0u8, 0u32, 0u32, 0u32); 8];
        let mut heap_params = if own_len > 8 { Vec::with_capacity(own_len) } else { Vec::new() };
        for (i, param) in generics.own_params.iter().enumerate() {
            let kind = match param.kind {
                ty::GenericParamDefKind::Lifetime => schema::PARAM_LIFETIME,
                ty::GenericParamDefKind::Type { .. } => schema::PARAM_TYPE,
                ty::GenericParamDefKind::Const { .. } => schema::PARAM_CONST,
            };
            let name = self.b.str(param.name.as_str());
            let param_def = self.def(param.def_id);
            let default = match param.kind {
                ty::GenericParamDefKind::Type { has_default: true, .. } if tcx.def_kind(param.def_id) == DefKind::TyParam => tagged(
                    TAG_TY,
                    self.ty(tcx.type_of(param.def_id).instantiate_identity().skip_normalization()),
                ),
                ty::GenericParamDefKind::Const { has_default: true, .. } => tagged(
                    TAG_CONST,
                    self.konst(tcx.const_param_default(param.def_id).instantiate_identity().skip_normalization()),
                ),
                _ => NONE,
            };
            let entry = (name, kind, param.index, param_def, default);
            if own_len <= 8 {
                stack_params[i] = entry;
            } else {
                heap_params.push(entry);
            }
        }
        let id = self.b.rows(S::GenParent);
        self.b.push(S::GenParent, parent as u128);
        self.b.push(S::GenFlags, generics.has_self as u128);
        self.b.push(S::GenPreds, preds as u128);
        self.b.open(S::GenParamStart);
        let slice = if own_len <= 8 {
            &stack_params[..own_len]
        } else {
            heap_params.as_slice()
        };
        for &(name, kind, index, param_def, default) in slice {
            self.b.push(S::ParamName, name as u128);
            self.b.push(S::ParamKind, kind as u128);
            self.b.push(S::ParamIndex, index as u128);
            self.b.push(S::ParamDef, param_def as u128);
            self.b.push(S::ParamDefault, default as u128);
        }
        if def.krate == self.cnum
            && let Some(slot) = self.local_generics.get_mut(def.index.as_usize())
        {
            *slot = (id, zero_gen);
        } else {
            self.generics.insert(def, (id, zero_gen));
        }
        (id, zero_gen)
    }

    fn adt(&mut self, def: DefId) -> u32 {
        let tcx = self.tcx;
        let adt = tcx.adt_def(def);
        let repr = adt.repr();
        let mut flags = 0u32;
        if repr.c() {
            flags |= schema::REPR_C;
        }
        if repr.transparent() {
            flags |= schema::REPR_TRANSPARENT;
        }
        if repr.simd() {
            flags |= schema::REPR_SIMD;
        }
        if repr.linear() {
            flags |= schema::REPR_LINEAR;
        }
        if let Some(pack) = repr.pack {
            flags |= schema::REPR_PACKED | ((pack.bytes().trailing_zeros()) << schema::REPR_PACK_SHIFT);
        }
        if let Some(align) = repr.align {
            flags |= schema::REPR_ALIGN | ((align.bytes().trailing_zeros()) << schema::REPR_ALIGN_SHIFT);
        }
        if let Some(int) = repr.int {
            let (code, signed) = match int {
                rustc_abi::IntegerType::Pointer(signed) => (7, signed),
                rustc_abi::IntegerType::Fixed(int, signed) => (int_code(int), signed),
            };
            flags |= schema::REPR_INT | (((code << 1) | signed as u32) << schema::REPR_INT_SHIFT);
        }
        if adt.is_variant_list_non_exhaustive() {
            flags |= schema::REPR_NON_EXHAUSTIVE;
        }
        if adt.is_fundamental() {
            flags |= schema::REPR_FUNDAMENTAL;
        }
        if adt.is_box() {
            flags |= schema::REPR_BOX;
        }
        let kind = if adt.is_enum() {
            schema::ADT_ENUM
        } else if adt.is_union() {
            schema::ADT_UNION
        } else {
            schema::ADT_STRUCT
        };
        self.scratch_variants.clear();
        self.scratch_fields.clear();
        let mut enum_discrs = adt.is_enum().then(|| adt.discriminants(tcx));
        for variant in adt.variants().iter() {
            let discr = match enum_discrs.as_mut() {
                Some(iter) => iter.next().expect("enum discriminant per variant").1.val,
                None => 0,
            };
            let variant_def = self.def(variant.def_id);
            let name = self.b.str(variant.name.as_str());
            let ctor = match variant.ctor_kind() {
                None => schema::CTOR_NONE,
                Some(CtorKind::Fn) => schema::CTOR_FN,
                Some(CtorKind::Const) => schema::CTOR_CONST,
            };
            let field_start = self.scratch_fields.len();
            for field in &variant.fields {
                let field_def = self.def(field.did);
                let field_name = self.b.str(field.name.as_str());
                assert!(tcx.def_kind(field.did) == DefKind::Field);
                let ty = self.ty(tcx.type_of(field.did).instantiate_identity().skip_normalization());
                let public = field.vis.is_public() as u8;
                self.scratch_fields.push((field_def, field_name, ty, public));
            }
            let field_end = self.scratch_fields.len();
            self.scratch_variants.push((variant_def, name, discr, ctor, field_start, field_end));
        }
        let id = self.b.rows(S::AdtDef);
        let adt_def = self.def(def);
        self.b.push(S::AdtDef, adt_def as u128);
        self.b.push(S::AdtKind, kind as u128);
        self.b.push(S::AdtRepr, flags as u128);
        self.b.open(S::AdtVariantStart);
        let var_count = self.scratch_variants.len();
        for idx in 0..var_count {
            let (variant_def, name, discr, ctor, field_start, field_end) = self.scratch_variants[idx];
            self.b.push(S::VarDef, variant_def as u128);
            self.b.push(S::VarName, name as u128);
            self.b.push(S::VarDiscr, discr);
            self.b.push(S::VarCtor, ctor as u128);
            self.b.open(S::VarFieldStart);
            for fidx in field_start..field_end {
                let (field_def, field_name, ty, public) = self.scratch_fields[fidx];
                self.b.push(S::FieldDef, field_def as u128);
                self.b.push(S::FieldName, field_name as u128);
                self.b.push(S::FieldTy, ty as u128);
                self.b.push(S::FieldVis, public as u128);
            }
        }
        id
    }

    fn fill_assoc_rows(&mut self, def: DefId) {
        let tcx = self.tcx;
        let container = self.def(def);
        self.scratch_assoc.clear();
        for item in tcx.associated_items(def).in_definition_order() {
            let item_def = self.def(item.def_id);
            let (kind, mut flags) = match item.kind {
                ty::AssocKind::Fn { has_self, .. } => (schema::ASSOC_FN, if has_self { schema::ASSOC_HAS_SELF } else { 0 }),
                ty::AssocKind::Type { data } => (
                    schema::ASSOC_TYPE,
                    if matches!(data, ty::AssocTypeData::Rpitit(_)) {
                        schema::ASSOC_RPITIT
                    } else {
                        0
                    },
                ),
                ty::AssocKind::Const { .. } => (schema::ASSOC_CONST, 0),
            };
            let (has_value, is_final) = match item.container {
                ty::AssocContainer::InherentImpl => (true, true),
                ty::AssocContainer::Trait | ty::AssocContainer::TraitImpl(_) => {
                    let defaultness = tcx.defaultness(item.def_id);
                    (defaultness.has_value(), defaultness.is_final())
                }
            };
            if has_value {
                flags |= schema::ASSOC_HAS_VALUE;
            }
            if is_final {
                flags |= schema::ASSOC_FINAL;
            }
            let name_sym = item.opt_name();
            let name = self.b.str(name_sym.as_ref().map_or("", |name| name.as_str()));
            let trait_item = match item.trait_item_def_id() {
                Some(trait_item) => self.def(trait_item),
                None => NONE,
            };
            self.scratch_assoc.push((item_def, kind, name, container, trait_item, flags));
        }
    }

    fn defaultness(&self, def: DefId) -> (bool, bool) {
        let tcx = self.tcx;
        match tcx.associated_item(def).container {
            ty::AssocContainer::InherentImpl => (true, true),
            ty::AssocContainer::Trait | ty::AssocContainer::TraitImpl(_) => {
                let defaultness = tcx.defaultness(def);
                (defaultness.has_value(), defaultness.is_final())
            }
        }
    }

    fn push_assoc_scratch(&mut self) -> u32 {
        let count = self.scratch_assoc.len();
        if count == 0 {
            return 0;
        }
        let first = self.b.rows(S::AssocDef);
        self.scratch_u32.clear();
        self.scratch_u32.extend(first..first + count as u32);
        for idx in 0..count {
            let (item_def, kind, name, container, trait_item, flags) = self.scratch_assoc[idx];
            self.b.push(S::AssocDef, item_def as u128);
            self.b.push(S::AssocKind, kind as u128);
            self.b.push(S::AssocName, name as u128);
            self.b.push(S::AssocContainer, container as u128);
            self.b.push(S::AssocTraitItem, trait_item as u128);
            self.b.push(S::AssocFlags, flags as u128);
        }
        self.b.list(&self.scratch_u32)
    }

    fn trait_row(&mut self, def: DefId) -> u32 {
        let tcx = self.tcx;
        let trait_def = tcx.trait_def(def);
        let mut flags = 0;
        if tcx.trait_is_auto(def) {
            flags |= schema::TRAIT_AUTO;
        }
        if trait_def.is_marker {
            flags |= schema::TRAIT_MARKER;
        }
        if trait_def.safety.is_unsafe() {
            flags |= schema::TRAIT_UNSAFE;
        }
        if tcx.is_dyn_compatible(def) {
            flags |= schema::TRAIT_DYN_COMPATIBLE;
        }
        if trait_def.is_fundamental {
            flags |= schema::TRAIT_FUNDAMENTAL;
        }
        if trait_def.paren_sugar {
            flags |= schema::TRAIT_PAREN_SUGAR;
        }
        if trait_def.is_coinductive {
            flags |= schema::TRAIT_COINDUCTIVE;
        }
        if trait_def.skip_array_during_method_dispatch {
            flags |= schema::TRAIT_SKIP_ARRAY_DISPATCH;
        }
        if trait_def.skip_boxed_slice_during_method_dispatch {
            flags |= schema::TRAIT_SKIP_BOXED_SLICE_DISPATCH;
        }
        if matches!(trait_def.constness, rustc_hir::Constness::Const { .. }) {
            flags |= schema::TRAIT_CONST;
        }
        if trait_def.deny_explicit_impl {
            flags |= schema::TRAIT_DENY_EXPLICIT_IMPL;
        }
        match trait_def.specialization_kind {
            ty::trait_def::TraitSpecializationKind::Marker => flags |= schema::TRAIT_SPECIALIZATION_MARKER,
            ty::trait_def::TraitSpecializationKind::AlwaysApplicable => flags |= schema::TRAIT_ALWAYS_APPLICABLE,
            ty::trait_def::TraitSpecializationKind::None => {}
        }
        self.fill_assoc_rows(def);
        let vtable = if flags & schema::TRAIT_DYN_COMPATIBLE != 0 {
            let entries = tcx.own_existential_vtable_entries(def);
            self.scratch_u32.clear();
            for &entry in entries {
                let d = self.def(entry);
                self.scratch_u32.push(d);
            }
            self.b.list(&self.scratch_u32)
        } else {
            0
        };
        let id = self.b.rows(S::TraitDef);
        let trait_id = self.def(def);
        self.b.push(S::TraitDef, trait_id as u128);
        self.b.push(S::TraitFlags, flags as u128);
        self.b.push(S::TraitVtable, vtable as u128);
        let assoc = self.push_assoc_scratch();
        self.b.push(S::TraitAssoc, assoc as u128);
        id
    }

    fn impl_row(&mut self, def: DefId) -> (u32, ty::Unnormalized<'tcx, Ty<'tcx>>) {
        let tcx = self.tcx;
        let raw_self_unnorm = tcx.type_of(def).instantiate_identity();
        let raw_self = raw_self_unnorm.skip_normalization();
        let self_ty = self.ty(raw_self);
        let mut flags = 0;
        let (trait_def, trait_list) = match tcx.impl_opt_trait_ref(def) {
            Some(trait_ref) => {
                let trait_ref = trait_ref.instantiate_identity().skip_normalization();
                match tcx.impl_polarity(def) {
                    ty::ImplPolarity::Negative => flags |= schema::IMPL_NEGATIVE,
                    ty::ImplPolarity::Positive => {}
                }
                (self.def(trait_ref.def_id), self.args(trait_ref.args))
            }
            None => (NONE, 0),
        };
        if trait_def != NONE && tcx.defaultness(def).is_default() {
            flags |= schema::IMPL_DEFAULT;
        }
        let simple = self.simple(raw_self);
        self.fill_assoc_rows(def);
        let id = self.b.rows(S::ImplDef);
        let impl_id = self.def(def);
        self.b.push(S::ImplDef, impl_id as u128);
        self.b.push(S::ImplTrait, trait_def as u128);
        self.b.push(S::ImplList, trait_list as u128);
        self.b.push(S::ImplSelf, self_ty as u128);
        self.b.push(S::ImplFlags, flags as u128);
        self.b.push(S::ImplSimple, simple);
        let assoc = self.push_assoc_scratch();
        self.b.push(S::ImplAssoc, assoc as u128);
        (id, raw_self_unnorm)
    }

    fn simple(&mut self, ty: Ty<'tcx>) -> u128 {
        let tag = |code: u128, extra: u128| schema::SIMPLE_TAG | (code << 64) | extra;
        match *ty.kind() {
            ty::Adt(adt, _) => {
                let def = self.def(adt.did());
                self.b.def_hash(def)
            }
            ty::Foreign(def) => {
                let def = self.def(def);
                self.b.def_hash(def)
            }
            ty::Bool => tag(1, 0),
            ty::Char => tag(2, 0),
            ty::Int(int) => tag(3, int as u128),
            ty::Uint(uint) => tag(4, uint as u128),
            ty::Float(float) => tag(5, float as u128),
            ty::Str => tag(6, 0),
            ty::Array(..) => tag(7, 0),
            ty::Pat(..) => tag(8, 0),
            ty::Slice(_) => tag(9, 0),
            ty::RawPtr(_, mutability) => tag(10, mutability.is_mut() as u128),
            ty::Ref(_, _, mutability) => tag(11, mutability.is_mut() as u128),
            ty::FnDef(def, _)
            | ty::Closure(def, _)
            | ty::CoroutineClosure(def, _)
            | ty::Coroutine(def, _)
            | ty::CoroutineWitness(def, _) => {
                let def = self.def(def);
                self.b.def_hash(def)
            }
            ty::FnPtr(sig_tys, _) => tag(12, sig_tys.skip_binder().inputs_and_output.len() as u128),
            ty::UnsafeBinder(_) => tag(13, 0),
            ty::Dynamic(preds, _) => match preds.principal_def_id() {
                Some(principal) => {
                    let def = self.def(principal);
                    tag(14, self.b.def_hash(def) as u64 as u128)
                }
                None => tag(15, 0),
            },
            ty::Never => tag(16, 0),
            ty::Tuple(tys) => tag(17, tys.len() as u128),
            ty::Alias(..) | ty::Param(_) | ty::Bound(..) | ty::Placeholder(_) | ty::Infer(_) | ty::Error(_) => schema::SIMPLE_BLANKET,
        }
    }

    fn children(&mut self, modules: &[DefId]) {
        let tcx = self.tcx;
        let mut rows: Vec<(u32, rustc_span::Symbol, u32, u8, u8)> = Vec::with_capacity(modules.len().saturating_mul(8));
        for &module in modules {
            let module_id = self.def(module);
            let children = match module.as_local() {
                Some(local) => tcx.module_children_local(local),
                None => tcx.module_children(module),
            };
            for child in children {
                if module.krate != rustc_hir::def_id::LOCAL_CRATE && !child.vis.is_public() {
                    continue;
                }
                let (res, prim, ns) = match child.res {
                    rustc_hir::def::Res::Def(kind, def) => {
                        let ns = match kind.ns() {
                            Some(rustc_hir::def::Namespace::TypeNS) => schema::CHILD_NS_TYPE,
                            Some(rustc_hir::def::Namespace::ValueNS) => schema::CHILD_NS_VALUE,
                            Some(rustc_hir::def::Namespace::MacroNS) => schema::CHILD_NS_MACRO,
                            None => 0,
                        };
                        (self.def(def), 0, ns)
                    }
                    rustc_hir::def::Res::PrimTy(prim) => {
                        let code = match prim {
                            rustc_hir::PrimTy::Bool => schema::PRIM_TY_BOOL,
                            rustc_hir::PrimTy::Char => schema::PRIM_TY_CHAR,
                            rustc_hir::PrimTy::Str => schema::PRIM_TY_STR,
                            rustc_hir::PrimTy::Int(int) => schema::PRIM_TY_INT + int as u8,
                            rustc_hir::PrimTy::Uint(uint) => schema::PRIM_TY_UINT + uint as u8,
                            rustc_hir::PrimTy::Float(float) => schema::PRIM_TY_FLOAT + float as u8,
                        };
                        (NONE, code, schema::CHILD_NS_TYPE)
                    }
                    _ => continue,
                };
                let mut flags = ns;
                if child.vis.is_public() {
                    flags |= schema::CHILD_PUBLIC;
                }
                if !child.reexport_chain.is_empty() {
                    flags |= schema::CHILD_REEXPORT;
                }
                rows.push((module_id, child.ident.name, res, prim, flags));
            }
        }
        rows.sort_unstable_by(|a, b| {
            a.0.cmp(&b.0)
                .then_with(|| a.1.as_str().cmp(b.1.as_str()))
                .then_with(|| a.2.cmp(&b.2))
                .then_with(|| a.3.cmp(&b.3))
                .then_with(|| a.4.cmp(&b.4))
        });
        for (module_id, name, res, prim, flags) in rows {
            let name = self.b.str(name.as_str());
            self.b.push(S::ChildModule, module_id as u128);
            self.b.push(S::ChildName, name as u128);
            self.b.push(S::ChildRes, res as u128);
            self.b.push(S::ChildPrim, prim as u128);
            self.b.push(S::ChildFlags, flags as u128);
        }
    }

    fn scalar(&mut self, scalar: Scalar) -> u32 {
        let (value, union, start, end) = match scalar {
            Scalar::Initialized { value, valid_range } => (value, 0, valid_range.start, valid_range.end),
            Scalar::Union { value } => (value, schema::SCALAR_UNION, 0, 0),
        };
        self.b.scalar(prim_code(value), union, start, end)
    }

    fn prefetch_layouts(&mut self, roots: &[Ty<'tcx>]) {
        let tcx = self.tcx;
        if frontend_threads(tcx) <= 1 {
            return;
        }
        let freeze = self.freeze;
        let mut queued: HashSet<Ty<'tcx>> = HashSet::with_capacity_and_hasher(roots.len(), Default::default());
        let mut frontier: Vec<Ty<'tcx>> = roots
            .iter()
            .copied()
            .filter(|ty| !self.layout_infos.contains_key(ty) && queued.insert(*ty))
            .collect();
        while !frontier.is_empty() {
            let infos: Vec<(Ty<'tcx>, Option<LayoutInfo<'tcx>>)> =
                rustc_data_structures::sync::par_map(std::mem::take(&mut frontier), |ty| (ty, layout_info(tcx, ty, freeze)));
            for (ty, info) in infos {
                if let Some(info) = &info {
                    for &child in &info.children {
                        if !self.layout_infos.contains_key(&child) && queued.insert(child) {
                            frontier.push(child);
                        }
                    }
                }
                self.layout_infos.insert(ty, info);
            }
        }
    }

    fn layout(&mut self, ty: Ty<'tcx>) -> u32 {
        if let Some(&id) = self.layouts.get(&ty) {
            return id;
        }
        let info = match self.layout_infos.remove(&ty) {
            Some(info) => info,
            None => layout_info(self.tcx, ty, self.freeze),
        };
        self.layouts.insert(ty, NONE);
        let Some(info) = info else {
            return NONE;
        };
        for &child in &info.children {
            self.layout(child);
        }
        let ty_id = self.ty(ty);
        self.layout_flags = info.flags;
        let id = self.layout_data(ty_id, info.layout.layout.0.0);
        self.layouts.insert(ty, id);
        id
    }

    fn repr(&mut self, repr: BackendRepr, uninhabited: bool) -> (u8, u32, u32) {
        let (kind, a, b) = match repr {
            BackendRepr::Scalar(scalar) => (schema::REPR_SCALAR, self.scalar(scalar), NONE),
            BackendRepr::ScalarPair { a, b, .. } => (schema::REPR_SCALAR_PAIR, self.scalar(a), self.scalar(b)),
            BackendRepr::SimdVector { element, count } => (schema::REPR_SIMD_VECTOR, self.scalar(element), count.as_u32()),
            BackendRepr::SimdScalableVector { element, count, .. } => (schema::REPR_SCALABLE_VECTOR, self.scalar(element), count.as_u32()),
            BackendRepr::Memory { sized: true } => (schema::REPR_MEMORY_SIZED, NONE, NONE),
            BackendRepr::Memory { sized: false } => (schema::REPR_MEMORY, NONE, NONE),
        };
        (kind | if uninhabited { 0x80 } else { 0 }, a, b)
    }

    fn layout_data(&mut self, ty: u32, data: &rustc_abi::LayoutData<FieldIdx, rustc_abi::VariantIdx>) -> u32 {
        self.scratch_lay_variants.clear();
        self.scratch_lay_offsets.clear();
        let (variants_kind, variant_index, tag, tag_field, niche) = match &data.variants {
            Variants::Empty => (schema::VARIANTS_EMPTY, NONE, NONE, NONE, None),
            Variants::Single { index } => (schema::VARIANTS_SINGLE, index.as_u32(), NONE, NONE, None),
            Variants::Multiple {
                tag,
                tag_encoding,
                tag_field,
                variants,
            } => {
                for variant in variants.iter() {
                    let (repr, a, b) = self.repr(variant.backend_repr, false);
                    let off_start = self.scratch_lay_offsets.len();
                    self.scratch_lay_offsets.extend(variant.field_offsets.iter().map(|o| o.bytes()));
                    let off_end = self.scratch_lay_offsets.len();
                    self.scratch_lay_variants
                        .push((variant.size.bytes(), repr, a, b, off_start, off_end));
                }
                let tag = self.scalar(*tag);
                match tag_encoding {
                    TagEncoding::Direct => (schema::VARIANTS_DIRECT, NONE, tag, tag_field.as_u32(), None),
                    TagEncoding::Niche {
                        untagged_variant,
                        niche_variants,
                        niche_start,
                    } => (
                        schema::VARIANTS_NICHE,
                        NONE,
                        tag,
                        tag_field.as_u32(),
                        Some((
                            untagged_variant.as_u32(),
                            niche_variants.start.as_u32(),
                            niche_variants.last.as_u32(),
                            *niche_start,
                        )),
                    ),
                }
            }
        };
        self.scratch_lay_ids.clear();
        let var_count = self.scratch_lay_variants.len();
        let align_shift = data.align.bytes().trailing_zeros() as u128;
        for idx in 0..var_count {
            let (size, repr, a, b, off_start, off_end) = self.scratch_lay_variants[idx];
            let id = self.b.rows(S::LayTy);
            self.b.push(S::LayTy, NONE as u128);
            self.b.push(S::LayFlags, 0);
            self.b.push(S::LaySize, size as u128);
            self.b.push(S::LayAlign, align_shift);
            self.b.push(S::LayRepr, repr as u128);
            self.b.push(S::LayScA, a as u128);
            self.b.push(S::LayScB, b as u128);
            self.b.push(S::LayFields, schema::FIELDS_ARBITRARY as u128);
            self.b.open(S::LayFieldStart);
            for oidx in off_start..off_end {
                let offset = self.scratch_lay_offsets[oidx];
                self.b.push(S::FieldOffset, offset as u128);
                self.b.push(S::FieldMemIndex, NONE as u128);
            }
            self.b.push(S::LayVariants, schema::VARIANTS_SINGLE as u128);
            self.b.push(S::LayVariantIndex, idx as u128);
            self.layout_tail(NONE, NONE, None, None);
            self.b.open(S::LayVariantStart);
            self.scratch_lay_ids.push(id);
        }
        let (repr, a, b) = self.repr(data.backend_repr, data.uninhabited);
        let largest = data.largest_niche.map(|niche| {
            let scalar = self
                .b
                .scalar(prim_code(niche.value), 0, niche.valid_range.start, niche.valid_range.end);
            (niche.offset.bytes(), scalar)
        });
        let id = self.b.rows(S::LayTy);
        self.b.push(S::LayTy, ty as u128);
        self.b.push(S::LayFlags, self.layout_flags as u128);
        self.b.push(S::LaySize, data.size.bytes() as u128);
        self.b.push(S::LayAlign, align_shift);
        self.b.push(S::LayRepr, repr as u128);
        self.b.push(S::LayScA, a as u128);
        self.b.push(S::LayScB, b as u128);
        match &data.fields {
            FieldsShape::Primitive => {
                self.b.push(S::LayFields, schema::FIELDS_PRIMITIVE as u128);
                self.b.open(S::LayFieldStart);
            }
            FieldsShape::Union(count) => {
                self.b.push(S::LayFields, schema::FIELDS_UNION as u128);
                self.b.open(S::LayFieldStart);
                self.b.push(S::FieldOffset, count.get() as u128);
                self.b.push(S::FieldMemIndex, NONE as u128);
            }
            FieldsShape::Array { stride, count } => {
                self.b.push(S::LayFields, schema::FIELDS_ARRAY as u128);
                self.b.open(S::LayFieldStart);
                self.b.push(S::FieldOffset, stride.bytes() as u128);
                self.b.push(S::FieldMemIndex, NONE as u128);
                self.b.push(S::FieldOffset, *count as u128);
                self.b.push(S::FieldMemIndex, NONE as u128);
            }
            FieldsShape::Arbitrary { offsets, in_memory_order } => {
                self.b.push(S::LayFields, schema::FIELDS_ARBITRARY as u128);
                self.b.open(S::LayFieldStart);
                for (at, offset) in offsets.iter().enumerate() {
                    let planted = at == 1 && nanorust_sim_core::armed(nanorust_sim_core::Canary::ExportFieldOffset);
                    self.b.push(S::FieldOffset, (offset.bytes() + planted as u64) as u128);
                    self.b.push(S::FieldMemIndex, in_memory_order[at as u32].as_u32() as u128);
                }
            }
        }
        self.b.push(S::LayVariants, variants_kind as u128);
        self.b.push(S::LayVariantIndex, variant_index as u128);
        self.layout_tail(tag, tag_field, niche, largest);
        self.b.open(S::LayVariantStart);
        let id_count = self.scratch_lay_ids.len();
        for idx in 0..id_count {
            let variant = self.scratch_lay_ids[idx];
            self.b.push(S::VariantLayout, variant as u128);
        }
        id
    }

    fn layout_tail(&mut self, tag: u32, tag_field: u32, niche: Option<(u32, u32, u32, u128)>, largest: Option<(u64, u32)>) {
        self.b.push(S::LayTag, tag as u128);
        self.b.push(S::LayTagField, tag_field as u128);
        let (untagged, lo, hi, start) = niche.unwrap_or((NONE, NONE, NONE, 0));
        self.b.push(S::LayUntagged, untagged as u128);
        self.b.push(S::LayNicheLo, lo as u128);
        self.b.push(S::LayNicheHi, hi as u128);
        self.b.push(S::LayNicheStart, start);
        let (offset, scalar) = largest.unwrap_or((u64::MAX, NONE));
        self.b.push(S::LayNicheOffset, offset as u128);
        self.b.push(S::LayNicheScalar, scalar as u128);
    }

    fn monos(&mut self) {
        let tcx = self.tcx;
        let mut items: Vec<MonoItem<'tcx>> = Vec::new();
        let mut seen = HashSet::default();
        for cgu in tcx.collect_and_partition_mono_items(()).codegen_units {
            for (&item, _) in cgu.items() {
                if seen.insert(item) {
                    items.push(item);
                }
            }
        }
        self.emit_monos(items, true);
    }

    fn export_concrete_layouts(&mut self) {
        use rustc_middle::ty::TypeVisitableExt;
        let tcx = self.tcx;
        let typing_env = TypingEnv::fully_monomorphized();
        let concrete_tys = std::mem::take(&mut self.concrete_tys);
        let concrete_sigs = std::mem::take(&mut self.concrete_sigs);
        let est = concrete_tys.len().saturating_add(concrete_sigs.len().saturating_mul(2));
        let mut seen: HashSet<Ty<'tcx>> = HashSet::with_capacity_and_hasher(est, Default::default());
        let mut roots: Vec<Ty<'tcx>> = Vec::with_capacity(est);
        for raw in concrete_tys {
            let skipped = raw.skip_normalization();
            let ty = if skipped.has_aliases() {
                tcx.try_normalize_erasing_regions(typing_env, raw).unwrap_or(skipped)
            } else {
                tcx.erase_and_anonymize_regions(skipped)
            };
            if !ty.has_param() && !ty.has_escaping_bound_vars() && !self.layouts.contains_key(&ty) && seen.insert(ty) {
                roots.push(ty);
            }
        }
        for raw in concrete_sigs {
            let skipped = raw.skip_normalization();
            let poly_sig = if skipped.has_aliases() {
                tcx.try_normalize_erasing_regions(typing_env, raw).unwrap_or(skipped)
            } else {
                tcx.erase_and_anonymize_regions(skipped)
            };
            if let Some(sig) = poly_sig.no_bound_vars() {
                for ty in sig.inputs().iter().copied().chain(std::iter::once(sig.output())) {
                    if !ty.has_param() && !ty.has_escaping_bound_vars() && !self.layouts.contains_key(&ty) && seen.insert(ty) {
                        roots.push(ty);
                    }
                }
            }
        }
        if roots.is_empty() {
            return;
        }
        if frontend_threads(tcx) > 1 {
            self.prefetch_layouts(&roots);
        }
        for ty in roots {
            self.layout(ty);
        }
    }

    fn extern_monos(&mut self, cnum: CrateNum) {
        use rustc_middle::middle::exported_symbols::ExportedSymbol;
        let tcx = self.tcx;
        let non_gen = tcx.exported_non_generic_symbols(cnum);
        let generic_syms = tcx.exported_generic_symbols(cnum);
        let est = non_gen.len() + generic_syms.len() + self.mono_candidates.len();
        let mut items: Vec<MonoItem<'tcx>> = Vec::with_capacity(est);
        let mut seen: HashSet<MonoItem<'tcx>> = HashSet::with_capacity_and_hasher(est, Default::default());
        let symbols = non_gen.iter().chain(generic_syms.iter());
        for &(symbol, _) in symbols {
            let item = match symbol {
                ExportedSymbol::NonGeneric(def) => match tcx.def_kind(def) {
                    DefKind::Static { .. } => MonoItem::Static(def),
                    DefKind::Fn | DefKind::AssocFn | DefKind::Ctor(..) | DefKind::Closure => MonoItem::Fn(Instance::mono(tcx, def)),
                    _ => continue,
                },
                ExportedSymbol::Generic(def, args) => MonoItem::Fn(Instance::new_raw(def, args)),
                ExportedSymbol::DropGlue(ty) => MonoItem::Fn(Instance::resolve_drop_glue(tcx, ty)),
                ExportedSymbol::ThreadLocalShim(def) => MonoItem::Fn(Instance {
                    def: ty::InstanceKind::Shim(ty::ShimKind::ThreadLocal(def)),
                    args: ty::GenericArgs::empty(),
                }),
                _ => continue,
            };
            if seen.insert(item) {
                items.push(item);
            }
        }
        let candidates = std::mem::take(&mut self.mono_candidates);
        for item in candidates {
            if seen.insert(item) {
                items.push(item);
            }
        }
        self.emit_monos(items, false);
    }

    fn emit_mono_fn(
        &mut self,
        instance: Instance<'tcx>,
        symbol: u32,
        fn_abi: &'tcx rustc_target::callconv::FnAbi<'tcx, Ty<'tcx>>,
        sig_str: &str,
        args_buf: &mut Vec<MonoArgEntry>,
    ) {
        let def = self.def(instance.def_id());
        let list = self.args(instance.args);
        let kind = match instance.def {
            ty::InstanceKind::Item(_) => schema::MONO_ITEM,
            _ => schema::MONO_SHIM,
        };
        let sig = self.b.str(sig_str);
        args_buf.clear();
        for arg in std::iter::once(&fn_abi.ret).chain(fn_abi.args.iter()) {
            let layout = self.layout(arg.layout.ty);
            let (mode, cast) = match &arg.mode {
                PassMode::Ignore => (schema::PASS_IGNORE, None),
                PassMode::Direct(_) => (schema::PASS_DIRECT, None),
                PassMode::Pair(..) => (schema::PASS_PAIR, None),
                PassMode::Cast { cast, .. } => (schema::PASS_CAST, abi::cast_parts(self.tcx, cast).ok()),
                PassMode::Indirect {
                    mode: rustc_target::callconv::IndirectMode::Pointer,
                    ..
                } => (schema::PASS_INDIRECT, None),
                PassMode::Indirect { .. } => (schema::PASS_INDIRECT_ON_STACK, None),
                PassMode::IndirectUnsized { .. } => (schema::PASS_INDIRECT_UNSIZED, None),
            };
            args_buf.push((mode, layout, cast));
        }
        let abi_id = self.b.rows(S::AbiConv);
        self.b.push(S::AbiConv, 0);
        let mut abi_flags = 0;
        if fn_abi.c_variadic {
            abi_flags |= schema::ABI_VARIADIC;
        }
        if fn_abi.can_unwind {
            abi_flags |= schema::ABI_CAN_UNWIND;
        }
        self.b.push(S::AbiFlags, abi_flags as u128);
        self.b.open(S::AbiArgStart);
        for (mode, layout, cast) in args_buf.drain(..) {
            self.b.push(S::ArgMode, mode as u128);
            self.b.push(S::ArgLayout, layout as u128);
            self.b.push(S::ArgAttrs, 0);
            self.b.open(S::ArgCastStart);
            for (offset, ty) in cast.unwrap_or_default() {
                self.b.push(S::CastOffset, offset as u128);
                self.b.push(S::CastType, ir_type_code(ty) as u128);
            }
        }
        self.side.instances.push(Some(instance));
        self.b.push(S::MonoDef, def as u128);
        self.b.push(S::MonoList, list as u128);
        self.b.push(S::MonoKind, kind as u128);
        self.b.push(S::MonoShim, crate::export_mir::instance_code(instance).0 as u128);
        self.b.push(S::MonoSymbol, symbol as u128);
        self.b.push(S::MonoAbi, abi_id as u128);
        self.b.push(S::MonoSig, sig as u128);
    }

    fn emit_mono_static(&mut self, def: DefId, symbol: u32) {
        self.side.instances.push(Some(Instance::mono(self.tcx, def)));
        let def = self.def(def);
        self.b.push(S::MonoDef, def as u128);
        self.b.push(S::MonoList, 0);
        self.b.push(S::MonoKind, schema::MONO_STATIC as u128);
        self.b.push(S::MonoShim, 0);
        self.b.push(S::MonoSymbol, symbol as u128);
        self.b.push(S::MonoAbi, NONE as u128);
        self.b.push(S::MonoSig, 0);
    }

    fn emit_monos(&mut self, mono_items: Vec<MonoItem<'tcx>>, locals: bool) {
        let tcx = self.tcx;
        let typing_env = TypingEnv::fully_monomorphized();
        let timing = crate::env_flag("NANORUST_EXPORT_TIMING");
        let start = Instant::now();
        let mut args_buf: Vec<MonoArgEntry> = Vec::with_capacity(16);
        if !rustc_data_structures::sync::is_dyn_thread_safe() {
            let mut keyed: Vec<(&'tcx str, MonoItem<'tcx>)> = Vec::with_capacity(mono_items.len());
            for item in mono_items {
                let symbol = match item {
                    MonoItem::Fn(instance) => tcx.symbol_name(instance).name,
                    MonoItem::Static(def) => tcx.symbol_name(Instance::mono(tcx, def)).name,
                    MonoItem::GlobalAsm(_) => continue,
                };
                keyed.push((symbol, item));
            }
            keyed.sort_by(|a, b| a.0.cmp(b.0));
            let count = keyed.len();
            let mut sig_buf = String::with_capacity(128);
            for (symbol_str, item) in keyed {
                let symbol = self.b.str(symbol_str);
                match item {
                    MonoItem::Fn(instance) => {
                        let Ok(fn_abi) = tcx.fn_abi_of_instance(typing_env.as_query_input((instance, ty::List::empty()))) else {
                            continue;
                        };
                        if locals && instance.def_id().is_local() {
                            let mir = tcx.instance_mir(instance.def);
                            for local in mir.local_decls.iter() {
                                let ty = instance.instantiate_mir_and_normalize_erasing_regions(
                                    tcx,
                                    typing_env,
                                    ty::EarlyBinder::bind(tcx, local.ty),
                                );
                                self.layout(ty);
                            }
                        }
                        sig_buf.clear();
                        if let Ok(sig) = abi::signature(tcx, fn_abi) {
                            sig_text_into(&sig, &mut sig_buf);
                        }
                        self.emit_mono_fn(instance, symbol, fn_abi, &sig_buf, &mut args_buf);
                    }
                    MonoItem::Static(def) => self.emit_mono_static(def, symbol),
                    MonoItem::GlobalAsm(_) => {}
                }
            }
            if timing {
                eprintln!(
                    "nanorust-export: timing monos={count} prepared=0.0ms prefetch=0.0ms cpu symbol=0.0ms fn_abi=0.0ms sig=0.0ms locals=0.0ms total={:.1}ms parallel=false",
                    start.elapsed().as_secs_f64() * 1000.0,
                );
            }
            return;
        }
        let mono_items: Vec<MonoItem<'tcx>> = mono_items
            .into_iter()
            .filter(|item| !matches!(item, MonoItem::GlobalAsm(_)))
            .collect();
        let mut items: Vec<Prepared<'tcx>> = rustc_data_structures::sync::par_map(mono_items, |item| prepare(tcx, item, locals, timing));
        items.sort_by(|a, b| a.symbol.cmp(b.symbol));
        let mut roots: Vec<Ty<'tcx>> = Vec::with_capacity(items.len().saturating_mul(4));
        for prepared in &items {
            roots.extend(prepared.locals.iter().copied());
            if let Some(fn_abi) = prepared.fn_abi {
                roots.extend(std::iter::once(&fn_abi.ret).chain(fn_abi.args.iter()).map(|arg| arg.layout.ty));
            }
        }
        let prefetch_start = Instant::now();
        self.prefetch_layouts(&roots);
        let prefetch_time = prefetch_start.elapsed();
        let prepared_time = start.elapsed();
        let count = items.len();
        for prepared in items {
            let symbol = self.b.str(prepared.symbol);
            match prepared.item {
                MonoItem::Fn(instance) => {
                    for ty in prepared.locals {
                        self.layout(ty);
                    }
                    let Some(fn_abi) = prepared.fn_abi else {
                        continue;
                    };
                    self.emit_mono_fn(instance, symbol, fn_abi, &prepared.sig, &mut args_buf);
                }
                MonoItem::Static(def) => self.emit_mono_static(def, symbol),
                MonoItem::GlobalAsm(_) => {}
            }
        }
        if timing {
            eprintln!(
                "nanorust-export: timing monos={count} prepared={:.1}ms prefetch={:.1}ms cpu symbol={:.1}ms fn_abi={:.1}ms sig={:.1}ms locals={:.1}ms total={:.1}ms parallel={}",
                prepared_time.as_secs_f64() * 1000.0,
                prefetch_time.as_secs_f64() * 1000.0,
                PREPARE_NANOS[0].load(std::sync::atomic::Ordering::Relaxed) as f64 / 1e6,
                PREPARE_NANOS[1].load(std::sync::atomic::Ordering::Relaxed) as f64 / 1e6,
                PREPARE_NANOS[2].load(std::sync::atomic::Ordering::Relaxed) as f64 / 1e6,
                PREPARE_NANOS[3].load(std::sync::atomic::Ordering::Relaxed) as f64 / 1e6,
                start.elapsed().as_secs_f64() * 1000.0,
                rustc_data_structures::sync::is_dyn_thread_safe()
            );
        }
    }
}

fn def_has_type_of(tcx: TyCtxt<'_>, def: DefId) -> bool {
    match tcx.def_kind(def) {
        DefKind::Struct
        | DefKind::Union
        | DefKind::Enum
        | DefKind::Variant
        | DefKind::Ctor(..)
        | DefKind::Field
        | DefKind::Fn
        | DefKind::Const
        | DefKind::Static { nested: false, .. }
        | DefKind::TyAlias
        | DefKind::ForeignTy
        | DefKind::Impl { .. }
        | DefKind::AssocFn
        | DefKind::AssocConst => true,
        DefKind::AssocTy => match tcx.associated_item(def).container {
            ty::AssocContainer::InherentImpl | ty::AssocContainer::TraitImpl(_) => true,
            ty::AssocContainer::Trait => tcx.defaultness(def).has_value(),
        },
        DefKind::OpaqueTy => match tcx.opaque_ty_origin(def) {
            rustc_hir::OpaqueTyOrigin::FnReturn {
                parent,
                in_trait_or_impl: Some(rustc_hir::RpitContext::Trait),
            }
            | rustc_hir::OpaqueTyOrigin::AsyncFn {
                parent,
                in_trait_or_impl: Some(rustc_hir::RpitContext::Trait),
            } => tcx.defaultness(parent).has_value(),
            _ => true,
        },
        _ => false,
    }
}

fn bound_index(index: ty::BoundVarIndexKind) -> u32 {
    match index {
        ty::BoundVarIndexKind::Bound(debruijn) => debruijn.as_u32(),
        ty::BoundVarIndexKind::Canonical => u32::MAX - 1,
    }
}

fn prim_code(value: Primitive) -> u8 {
    match value {
        Primitive::Int(int, signed) => schema::PRIM_INT | int_code(int) as u8 | if signed { schema::PRIM_SIGNED } else { 0 },
        Primitive::Float(float) => {
            schema::PRIM_FLOAT
                | match float {
                    Float::F16 => 0,
                    Float::F32 => 1,
                    Float::F64 => 2,
                    Float::F128 => 3,
                    Float::F16B => 4,
                    Float::X87F80 => 5,
                    Float::PpcF128 => 6,
                }
        }
        Primitive::Pointer(space) => schema::PRIM_POINTER | (space.0 as u8 & 0x3f),
    }
}

fn ir_type_code(ty: nanorust_ir::Type) -> u8 {
    nanorust_ir::Type::ALL
        .iter()
        .position(|candidate| *candidate == ty)
        .map(|at| at as u8)
        .unwrap_or(u8::MAX)
}

#[derive(Clone)]
pub struct LayoutInfo<'tcx> {
    layout: rustc_middle::ty::layout::TyAndLayout<'tcx>,
    flags: u8,
    children: Vec<Ty<'tcx>>,
}

fn push_layout_children<'tcx>(cx: &LayoutCx<'tcx>, layout: &rustc_abi::TyAndLayout<'tcx, Ty<'tcx>>, children: &mut Vec<Ty<'tcx>>) {
    match layout.fields {
        FieldsShape::Primitive => {}
        FieldsShape::Array { count, .. } => {
            if count > 0 {
                children.push(layout.field(cx, 0).ty);
            }
        }
        FieldsShape::Union(_) | FieldsShape::Arbitrary { .. } => {
            let count = layout.fields.count();
            children.reserve(count);
            for at in 0..count {
                children.push(layout.field(cx, at).ty);
            }
        }
    }
}

fn layout_info<'tcx>(tcx: TyCtxt<'tcx>, ty: Ty<'tcx>, freeze: bool) -> Option<LayoutInfo<'tcx>> {
    let typing_env = TypingEnv::fully_monomorphized();
    let cx = LayoutCx::new(tcx, typing_env);
    let layout = cx.layout_of(ty).ok()?;
    let mut children = Vec::new();
    push_layout_children(&cx, &layout, &mut children);
    if let Variants::Multiple { variants, .. } = &layout.variants {
        for index in variants.indices() {
            let variant = layout.for_variant(&cx, index);
            push_layout_children(&cx, &variant, &mut children);
        }
    }
    let mut flags = 0u8;
    if ty.needs_drop(tcx, typing_env) {
        flags |= schema::LAYOUT_NEEDS_DROP;
    }
    if tcx.type_is_copy_modulo_regions(typing_env, ty) {
        flags |= schema::LAYOUT_COPY;
    }
    if freeze {
        if ty.is_freeze(tcx, typing_env) {
            flags |= schema::LAYOUT_FREEZE;
        }
        if ty.is_unpin(tcx, typing_env) {
            flags |= schema::LAYOUT_UNPIN;
        }
    }
    Some(LayoutInfo { layout, flags, children })
}

static PREPARE_NANOS: [std::sync::atomic::AtomicU64; 4] = [const { std::sync::atomic::AtomicU64::new(0) }; 4];

pub struct Prepared<'tcx> {
    symbol: &'tcx str,
    item: MonoItem<'tcx>,
    fn_abi: Option<&'tcx rustc_target::callconv::FnAbi<'tcx, Ty<'tcx>>>,
    sig: String,
    locals: Vec<Ty<'tcx>>,
}

fn prepare<'tcx>(tcx: TyCtxt<'tcx>, item: MonoItem<'tcx>, locals: bool, timing: bool) -> Prepared<'tcx> {
    let typing_env = TypingEnv::fully_monomorphized();
    match item {
        MonoItem::Fn(instance) => {
            let clock = timing.then(Instant::now);
            let symbol = tcx.symbol_name(instance).name;
            let after_symbol = clock.map(|c| c.elapsed());
            let Ok(fn_abi) = tcx.fn_abi_of_instance(typing_env.as_query_input((instance, ty::List::empty()))) else {
                return Prepared {
                    symbol,
                    item,
                    fn_abi: None,
                    sig: String::new(),
                    locals: Vec::new(),
                };
            };
            let after_abi = clock.map(|c| c.elapsed());
            let sig = with_no_trimmed_paths!(abi::signature(tcx, fn_abi))
                .map(|sig| sig_text(&sig))
                .unwrap_or_default();
            let after_sig = clock.map(|c| c.elapsed());
            if let (Some(s), Some(a), Some(g)) = (after_symbol, after_abi, after_sig) {
                PREPARE_NANOS[0].fetch_add(s.as_nanos() as u64, std::sync::atomic::Ordering::Relaxed);
                PREPARE_NANOS[1].fetch_add((a - s).as_nanos() as u64, std::sync::atomic::Ordering::Relaxed);
                PREPARE_NANOS[2].fetch_add((g - a).as_nanos() as u64, std::sync::atomic::Ordering::Relaxed);
            }
            let mut tys = Vec::new();
            if locals && instance.def_id().is_local() {
                let mir = tcx.instance_mir(instance.def);
                tys.reserve(mir.local_decls.len());
                for local in mir.local_decls.iter() {
                    tys.push(instance.instantiate_mir_and_normalize_erasing_regions(tcx, typing_env, ty::EarlyBinder::bind(tcx, local.ty)));
                }
            }
            if let (Some(c), Some(g)) = (clock, after_sig) {
                PREPARE_NANOS[3].fetch_add((c.elapsed() - g).as_nanos() as u64, std::sync::atomic::Ordering::Relaxed);
            }
            Prepared {
                symbol,
                item,
                fn_abi: Some(fn_abi),
                sig,
                locals: tys,
            }
        }
        MonoItem::Static(def) => Prepared {
            symbol: tcx.symbol_name(Instance::mono(tcx, def)).name,
            item,
            fn_abi: None,
            sig: String::new(),
            locals: Vec::new(),
        },
        MonoItem::GlobalAsm(_) => unreachable!("global asm is filtered out"),
    }
}

pub fn sig_text_into(sig: &nanorust_ir::Signature, out: &mut String) {
    use nanorust_ir::ParamKind;
    use std::fmt::Write;
    let write_param = |out: &mut String, param: &nanorust_ir::AbiParam| match param.kind {
        ParamKind::Plain => out.push_str(param.ty.name()),
        ParamKind::Zext => {
            out.push_str(param.ty.name());
            out.push_str(" zext");
        }
        ParamKind::Sext => {
            out.push_str(param.ty.name());
            out.push_str(" sext");
        }
        ParamKind::Sret => {
            out.push_str(param.ty.name());
            out.push_str(" sret");
        }
        ParamKind::NoAlias { bytes: 0 } => {
            out.push_str(param.ty.name());
            out.push_str(" noalias");
        }
        ParamKind::NoAlias { bytes } => {
            let _ = write!(out, "{} noalias({bytes})", param.ty.name());
        }
        ParamKind::Vector => {
            out.push_str(param.ty.name());
            out.push_str(" vector");
        }
        ParamKind::ByVal { size, align } => {
            let _ = write!(out, "{} byval({size}, {align})", param.ty.name());
        }
    };
    out.reserve(32 + (sig.params.len() + sig.returns.len()) * 8);
    let _ = write!(out, "{} (", sig.call_conv);
    let variadic_at = sig.variadic.map(|fixed| (fixed as usize).min(sig.params.len()));
    let mut first = true;
    for (index, param) in sig.params.iter().enumerate() {
        if variadic_at == Some(index) {
            if !first {
                out.push_str(", ");
            }
            out.push_str("...");
            first = false;
        }
        if !first {
            out.push_str(", ");
        }
        write_param(out, param);
        first = false;
    }
    if variadic_at == Some(sig.params.len()) {
        if !first {
            out.push_str(", ");
        }
        out.push_str("...");
    }
    out.push_str(") -> (");
    for (index, param) in sig.returns.iter().enumerate() {
        if index > 0 {
            out.push_str(", ");
        }
        write_param(out, param);
    }
    out.push(')');
}

pub fn sig_text(sig: &nanorust_ir::Signature) -> String {
    let mut out = String::with_capacity(32 + (sig.params.len() + sig.returns.len()) * 8);
    sig_text_into(sig, &mut out);
    out
}
