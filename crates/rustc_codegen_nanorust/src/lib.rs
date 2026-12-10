#![feature(rustc_private)]

extern crate rustc_abi;
extern crate rustc_ast;
extern crate rustc_attr_ir;
extern crate rustc_codegen_llvm;
extern crate rustc_codegen_ssa;
extern crate rustc_const_eval;
extern crate rustc_data_structures;
#[allow(unused_extern_crates)]
extern crate rustc_driver;
extern crate rustc_errors;
extern crate rustc_hir;
extern crate rustc_index;
extern crate rustc_metadata;
extern crate rustc_middle;
extern crate rustc_serialize;
extern crate rustc_session;
extern crate rustc_span;
extern crate rustc_structures;
extern crate rustc_symbol_mangling;
extern crate rustc_target;
extern crate rustc_type_ir;

mod abi;
mod asm;
mod constant;
mod driver;
mod export;
mod export_check;
mod export_check_mir;
mod export_map;
mod export_mir;
mod fncache;
mod front;
mod gate;
mod intrinsics;
mod lower;
mod lto;
mod ltocache;
mod module;
mod monocache;
mod monoprelower;
mod neon;
mod num;
mod partition;
mod place;
mod shims;
mod simd;
mod target_features;

use rustc_codegen_ssa::traits::CodegenBackend;
use rustc_codegen_ssa::{CompiledModules, CrateInfo, TargetConfig};
use rustc_middle::dep_graph::WorkProductMap;
use rustc_middle::ty::TyCtxt;
use rustc_middle::util::Providers;
use rustc_session::config::OutputFilenames;
use rustc_session::{CodegenBackendInit, EarlySession, IncrCompSession, Session};
use rustc_span::sym;
use std::any::Any;

pub const UNSUPPORTED_PREFIX: &str = "nanorust: unsupported:";

pub struct NanorustBackend;

pub fn target_of(llvm_target: &str) -> Option<nanorust_backend::Target> {
    match llvm_target {
        "x86_64-unknown-linux-gnu" | "x86_64-unknown-linux-musl" => Some(nanorust_backend::Target::X86_64Linux),
        "aarch64-unknown-linux-musl" => Some(nanorust_backend::Target::Aarch64Linux),
        "aarch64-unknown-linux-gnu" => Some(nanorust_backend::Target::Aarch64Linux),
        "arm64-apple-macosx" | "aarch64-apple-darwin" => Some(nanorust_backend::Target::Aarch64Darwin),
        other if other.starts_with("arm64-apple-macosx") => Some(nanorust_backend::Target::Aarch64Darwin),
        _ => None,
    }
}

pub fn env_flag(name: &str) -> bool {
    std::env::var(name).is_ok_and(|value| !value.is_empty() && value != "0")
}

impl CodegenBackend for NanorustBackend {
    fn name(&self) -> &'static str {
        "nanorust"
    }

    fn init(&mut self, sess: &EarlySession) -> CodegenBackendInit {
        driver::STARTED.get_or_init(std::time::Instant::now);
        if let Ok(name) = std::env::var("NANORUST_CANARY")
            && let Some(canary) = nanorust_sim_core::Canary::from_name(&name)
            && canary == nanorust_sim_core::Canary::X86ForwardWrongTarget
        {
            nanorust_sim_core::arm(canary);
        }
        if target_of(&sess.target.llvm_target).is_none() {
            sess.dcx().fatal(format!("{UNSUPPORTED_PREFIX} target {}", sess.target.llvm_target));
        }
        CodegenBackendInit {
            global_backend_features: vec![],
            replaced_intrinsics: vec![],
            fallback_intrinsics: vec![sym::type_id_eq],
            thin_lto_supported: sess.opts.cg.lto == rustc_session::config::LtoCli::Thin
                || (sess.opts.cg.lto == rustc_session::config::LtoCli::Unspecified
                    && sess.opts.optimize != rustc_session::config::OptLevel::No
                    && sess.opts.incremental.is_none()
                    && sess.opts.crate_name.as_deref() != Some("build_script_build")),
        }
    }

    fn target_config(&self, sess: &EarlySession) -> TargetConfig {
        target_features::target_config(sess)
    }

    fn target_cpu(&self, sess: &Session) -> String {
        match sess.opts.cg.target_cpu {
            Some(ref name) => name.clone(),
            None => sess.target.cpu.as_ref().to_owned(),
        }
    }

    fn provide(&self, providers: &mut Providers) {
        partition::provide(providers);
    }

    fn codegen_crate(&self, tcx: TyCtxt<'_>) -> Box<dyn Any> {
        if let Some(dir) = export::requested() {
            export::run(tcx, &dir);
            front::prepare(tcx, &dir);
        }
        export::session(tcx);
        export::beside(tcx);
        front::write_panics(tcx);
        if tcx.sess.lto() != rustc_session::config::Lto::No {
            driver::since_start("front end done");
        }
        let _ = partition::mark_reusable_units as fn(TyCtxt<'_>);
        export::prepare_shards(tcx);
        let ongoing = driver::with_crate_pool(tcx, || {
            driver::prelower_units(tcx);
            Box::new(rustc_codegen_ssa::base::codegen_crate(driver::Driver, tcx))
        });
        export::shards(tcx);
        ongoing
    }

    fn join_codegen(
        &self,
        ongoing_codegen: Box<dyn Any>,
        sess: &Session,
        incr_comp_session: Option<&IncrCompSession>,
        _outputs: &OutputFilenames,
        crate_info: &CrateInfo,
    ) -> (CompiledModules, WorkProductMap) {
        let result = ongoing_codegen
            .downcast::<rustc_codegen_ssa::back::write::OngoingCodegen<driver::Driver>>()
            .expect("ongoing codegen of this backend")
            .join(sess, incr_comp_session, crate_info);
        fncache::flush();
        result
    }

    fn link(
        &self,
        sess: &Session,
        compiled_modules: CompiledModules,
        mut crate_info: CrateInfo,
        metadata: rustc_metadata::EncodedMetadata,
        outputs: &OutputFilenames,
    ) {
        keep_upstream_objects(sess, &mut crate_info);
        wait_for_native_archives(sess, &crate_info);
        let start = std::time::Instant::now();
        rustc_codegen_ssa::back::link::link_binary(
            sess,
            &NanorustArchiveBuilderBuilder,
            compiled_modules,
            crate_info,
            metadata,
            outputs,
            self.name(),
        );
        if sess.lto() != rustc_session::config::Lto::No {
            driver::timing("link", start);
        }
    }
}

#[unsafe(no_mangle)]
pub fn __rustc_codegen_backend() -> Box<dyn CodegenBackend> {
    if let Ok(name) = std::env::var("NANORUST_CANARY")
        && let Some(canary) = nanorust_sim_core::Canary::from_name(&name)
        && canary != nanorust_sim_core::Canary::None
    {
        nanorust_sim_core::arm(canary);
    }
    if env_flag("NANORUST_DELEGATE_LLVM") {
        return rustc_codegen_llvm::LlvmCodegenBackend::new();
    }
    Box::new(NanorustBackend)
}

struct NanorustArchiveBuilderBuilder;

impl rustc_codegen_ssa::back::archive::ArchiveBuilderBuilder for NanorustArchiveBuilderBuilder {
    fn new_archive_builder<'a>(&self, sess: &'a Session) -> Box<dyn rustc_codegen_ssa::back::archive::ArchiveBuilder + 'a> {
        let inner = rustc_codegen_ssa::back::archive::ArArchiveBuilderBuilder.new_archive_builder(sess);
        Box::new(NanorustArchiveBuilder { sess, inner })
    }
}

struct NanorustArchiveBuilder<'a> {
    sess: &'a Session,
    inner: Box<dyn rustc_codegen_ssa::back::archive::ArchiveBuilder + 'a>,
}

impl<'a> rustc_codegen_ssa::back::archive::ArchiveBuilder for NanorustArchiveBuilder<'a> {
    fn add_file(&mut self, path: &std::path::Path, kind: rustc_codegen_ssa::back::archive::ArchiveEntryKind) {
        self.inner.add_file(path, kind);
    }

    fn add_archive(
        &mut self,
        archive: &std::path::Path,
        kind: rustc_codegen_ssa::back::archive::AddArchiveKind<'_>,
    ) -> std::io::Result<()> {
        self.inner.add_archive(archive, kind)
    }

    fn build(self: Box<Self>, output: &std::path::Path, symbols: Option<rustc_codegen_ssa::back::archive::ArchiveSymbols>) -> bool {
        let sess = self.sess;
        let default_symbols = symbols.is_none();
        let any = self.inner.build(output, symbols);
        let strip_debug = sess.opts.cg.strip != rustc_session::config::Strip::None;
        let optimized = sess.opts.optimize != rustc_session::config::OptLevel::No;
        if any && default_symbols && (optimized || strip_debug) && output.extension().and_then(|ext| ext.to_str()) == Some("a") {
            strip_staticlib_archive(sess, output, strip_debug);
        }
        any
    }
}

fn parse_ar_members(data: &[u8]) -> Option<Vec<(String, &[u8])>> {
    const MAGIC: &[u8] = b"!<arch>\n";
    if !data.starts_with(MAGIC) {
        return None;
    }
    let mut pos = MAGIC.len();
    let mut longnames: &[u8] = &[];
    let mut members: Vec<(String, &[u8])> = Vec::new();
    while pos + 60 <= data.len() {
        let header = &data[pos..pos + 60];
        if &header[58..60] != b"`\n" {
            return None;
        }
        let raw_name = &header[0..16];
        let size_str = std::str::from_utf8(&header[48..58]).ok()?.trim();
        let size: usize = size_str.parse().ok()?;
        let body_start = pos + 60;
        let body_end = body_start.checked_add(size)?;
        if body_end > data.len() {
            return None;
        }
        let body = &data[body_start..body_end];
        pos = body_end + (size & 1);
        if raw_name.starts_with(b"/ ") || raw_name.starts_with(b"/SYM64/") {
            continue;
        }
        if raw_name.starts_with(b"//") {
            longnames = body;
            continue;
        }
        let name = if raw_name.starts_with(b"#1/") {
            let len_str = std::str::from_utf8(&raw_name[3..]).ok()?.trim();
            let name_len: usize = len_str.parse().ok()?;
            if name_len > body.len() {
                return None;
            }
            let name_bytes = &body[..name_len];
            let trimmed = name_bytes.iter().position(|&b| b == 0).map_or(name_bytes, |end| &name_bytes[..end]);
            let name = std::str::from_utf8(trimmed).ok()?.to_owned();
            members.push((name, &body[name_len..]));
            continue;
        } else if raw_name[0] == b'/' {
            let off_str = std::str::from_utf8(&raw_name[1..]).ok()?.trim();
            let off: usize = off_str.parse().ok()?;
            let rest = longnames.get(off..)?;
            let end = rest.iter().position(|&b| b == b'/' || b == b'\n' || b == 0).unwrap_or(rest.len());
            std::str::from_utf8(&rest[..end]).ok()?.to_owned()
        } else {
            let trimmed = std::str::from_utf8(raw_name).ok()?.trim_end();
            trimmed.strip_suffix('/').unwrap_or(trimmed).to_owned()
        };
        if name == "__.SYMDEF" || name == "__.SYMDEF SORTED" || name == "__.SYMDEF_64" || name == "__.SYMDEF_64 SORTED" {
            continue;
        }
        members.push((name, body));
    }
    Some(members)
}

fn sanitize_member_name(name: &str, index: usize) -> String {
    let base = name.rsplit(['/', '\\']).next().unwrap_or("");
    if base.is_empty() || base == "." || base == ".." {
        format!("member_{index}.o")
    } else {
        base.to_owned()
    }
}

fn strip_staticlib_archive(sess: &Session, output: &std::path::Path, strip_debug: bool) {
    let Ok(bytes) = std::fs::read(output) else {
        return;
    };
    let Some(members) = parse_ar_members(&bytes) else {
        return;
    };
    if members.is_empty() {
        return;
    }
    let options = nanorust_backend::StripOptions {
        strip_bitcode: true,
        strip_debug,
    };
    let threads = std::thread::available_parallelism()
        .map(|n| n.get())
        .unwrap_or(1)
        .min(members.len().max(1))
        .min(8);
    let mut stripped: Vec<Option<Vec<u8>>> = (0..members.len()).map(|_| None).collect();
    if threads <= 1 || members.len() < 4 {
        for (slot, (_, body)) in stripped.iter_mut().zip(members.iter()) {
            *slot = nanorust_backend::strip_elf_object(body, options);
        }
    } else {
        let next = std::sync::atomic::AtomicUsize::new(0);
        let members_ref = &members;
        let parts: Vec<Vec<(usize, Vec<u8>)>> = std::thread::scope(|scope| {
            let workers: Vec<_> = (0..threads)
                .map(|_| {
                    scope.spawn(|| {
                        let mut out = Vec::new();
                        loop {
                            let idx = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                            if idx >= members_ref.len() {
                                break;
                            }
                            if let Some(clean) = nanorust_backend::strip_elf_object(members_ref[idx].1, options) {
                                out.push((idx, clean));
                            }
                        }
                        out
                    })
                })
                .collect();
            workers.into_iter().filter_map(|w| w.join().ok()).collect()
        });
        for part in parts {
            for (idx, clean) in part {
                stripped[idx] = Some(clean);
            }
        }
    }
    if !stripped.iter().any(Option::is_some) {
        return;
    }
    let parent = output.parent().unwrap_or_else(|| std::path::Path::new("."));
    let pid = std::process::id();
    let seq = ARCHIVE_STRIP_SEQ.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let tmp_dir = parent.join(format!(".nanorust-strip-{pid}-{seq}"));
    if std::fs::create_dir_all(&tmp_dir).is_err() {
        return;
    }
    let mut paths: Vec<std::path::PathBuf> = Vec::with_capacity(members.len());
    let mut ok = true;
    for (idx, ((name, orig), clean)) in members.iter().zip(stripped.iter()).enumerate() {
        let sub = tmp_dir.join(format!("m{idx}"));
        if std::fs::create_dir(&sub).is_err() {
            ok = false;
            break;
        }
        let file_path = sub.join(sanitize_member_name(name, idx));
        let content: &[u8] = clean.as_deref().unwrap_or(orig);
        if std::fs::write(&file_path, content).is_err() {
            ok = false;
            break;
        }
        paths.push(file_path);
    }
    if ok {
        use rustc_codegen_ssa::back::archive::{ArchiveBuilderBuilder, ArchiveEntryKind};
        let mut rebuilt = rustc_codegen_ssa::back::archive::ArArchiveBuilderBuilder.new_archive_builder(sess);
        for path in &paths {
            rebuilt.add_file(path, ArchiveEntryKind::Other);
        }
        rebuilt.build(output, None);
    }
    let _ = std::fs::remove_dir_all(&tmp_dir);
}

static ARCHIVE_STRIP_SEQ: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);

pub const NATIVE_PENDING_SUFFIX: &str = ".nanorust-pending";
pub const NATIVE_FAILED_SUFFIX: &str = ".nanorust-failed";
pub const NATIVE_FAILED_BYTES_MAX: u64 = 64 * 1024;
pub const NATIVE_PENDING_POLL_MS: u64 = 20;
pub const NATIVE_PENDING_SECONDS_DEFAULT: u64 = 1800;

fn bundled_archives(sess: &Session, info: &CrateInfo) -> Option<Vec<String>> {
    use rustc_structures::{CrateType, NativeLibKind};
    if info.crate_types.iter().any(|kind| *kind != CrateType::Rlib) {
        return None;
    }
    let mut names: Vec<String> = sess
        .opts
        .libs
        .iter()
        .filter(|lib| matches!(lib.kind, NativeLibKind::Static { .. }))
        .map(|lib| format!("lib{}.a", lib.name))
        .collect();
    names.extend(
        info.used_libraries
            .iter()
            .filter(|lib| matches!(lib.kind, NativeLibKind::Static { .. }))
            .map(|lib| format!("lib{}.a", lib.name)),
    );
    names.sort();
    names.dedup();
    Some(names)
}

fn pending_markers(sess: &Session, wanted: Option<&[String]>) -> (Vec<std::path::PathBuf>, Vec<std::path::PathBuf>) {
    use rustc_session::search_paths::PathKind;
    let mut pending = Vec::new();
    let mut failed = Vec::new();
    for search in sess.opts.search_paths.iter() {
        if !matches!(search.kind, PathKind::Native | PathKind::All) {
            continue;
        }
        let Ok(entries) = std::fs::read_dir(&search.dir) else {
            continue;
        };
        for entry in entries.flatten() {
            let name = entry.file_name();
            let name = name.to_string_lossy();
            let relevant = wanted.is_none_or(|archives| {
                archives.iter().any(|archive| {
                    name.strip_prefix(archive.as_str())
                        .is_some_and(|rest| rest.starts_with(".nanorust-"))
                })
            });
            if !relevant {
                continue;
            }
            if name.ends_with(NATIVE_PENDING_SUFFIX) {
                pending.push(entry.path());
            } else if name.ends_with(NATIVE_FAILED_SUFFIX) {
                failed.push(entry.path());
            }
        }
    }
    pending.sort();
    failed.sort();
    (pending, failed)
}

fn wait_for_native_archives(sess: &Session, info: &CrateInfo) {
    if !env_flag("NANORUST_NATIVE_PENDING") {
        return;
    }
    let wanted = bundled_archives(sess, info);
    if wanted.as_ref().is_some_and(|archives| archives.is_empty()) {
        return;
    }
    let seconds = std::env::var("NANORUST_NATIVE_PENDING_SECONDS")
        .ok()
        .and_then(|value| value.parse::<u64>().ok())
        .unwrap_or(NATIVE_PENDING_SECONDS_DEFAULT);
    let start = std::time::Instant::now();
    loop {
        let (pending, failed) = pending_markers(sess, wanted.as_deref());
        if let Some(path) = failed.first() {
            let mut detail = String::new();
            if let Ok(file) = std::fs::File::open(path) {
                use std::io::Read;
                let _ = file.take(NATIVE_FAILED_BYTES_MAX).read_to_string(&mut detail);
            }
            sess.dcx().fatal(format!(
                "nanorust: building native archive failed ({}):
{detail}",
                path.display()
            ));
        }
        if pending.is_empty() {
            if start.elapsed().as_millis() > 50 {
                driver::timing("waited for native archives", start);
            }
            return;
        }
        if start.elapsed().as_secs() >= seconds {
            let list: Vec<String> = pending.iter().map(|path| path.display().to_string()).collect();
            sess.dcx().fatal(format!(
                "nanorust: native archives still pending after {seconds} s: {}",
                list.join(", ")
            ));
        }
        std::thread::sleep(std::time::Duration::from_millis(NATIVE_PENDING_POLL_MS));
    }
}

fn keep_upstream_objects(sess: &Session, info: &mut CrateInfo) {
    use rustc_middle::middle::dependency_format::Linkage;
    use rustc_structures::CrateType;
    let lto = sess.lto();
    let dropped =
        lto == rustc_session::config::Lto::Fat || (lto == rustc_session::config::Lto::Thin && !sess.opts.cg.linker_plugin_lto.enabled());
    if !dropped {
        return;
    }
    let mut kept = Vec::new();
    for ty in info.crate_types.iter().filter(|ty| **ty != CrateType::Rlib) {
        let Some(list) = info.dependency_formats.get(ty) else {
            continue;
        };
        for &cnum in &info.used_crates {
            if list.get(cnum) != Some(&Linkage::Static) || info.compiler_builtins == Some(cnum) || info.is_no_builtins.contains(&cnum) {
                continue;
            }
            let Some(rlib) = info.used_crate_source.get(&cnum).and_then(|source| source.rlib.as_ref()) else {
                continue;
            };
            if !kept.contains(&cnum) && !crate::lto::rlib_has_ir(rlib) {
                kept.push(cnum);
            }
        }
    }
    info.is_no_builtins.extend(kept);
}
