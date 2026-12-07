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

use rustc_codegen_ssa::traits::CodegenBackend;
use rustc_codegen_ssa::{CompiledModules, CrateInfo, TargetConfig};
use rustc_data_structures::unord::UnordSet;
use rustc_middle::dep_graph::WorkProductMap;
use rustc_middle::ty::TyCtxt;
use rustc_middle::util::Providers;
use rustc_session::config::OutputFilenames;
use rustc_session::{CodegenBackendInit, EarlySession, IncrCompSession, Session};
use rustc_span::{Symbol, sym};
use rustc_target::spec::Arch;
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
        let features = match sess.target.arch {
            Arch::X86_64 => vec![Symbol::intern("x87"), Symbol::intern("fxsr"), Symbol::intern("sse"), sym::sse2],
            Arch::AArch64 => vec![sym::neon, Symbol::intern("fp-armv8")],
            _ => vec![],
        };
        TargetConfig {
            internal_target_features: UnordSet::from_iter(features),
            has_reliable_f16: false,
            has_reliable_f16_math: false,
            has_reliable_f16b: false,
            has_reliable_f128: false,
            has_reliable_f128_math: false,
        }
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
        partition::mark_reusable_units(tcx);
        export::shards(tcx);
        driver::with_crate_pool(tcx, || {
            driver::prelower_units(tcx);
            Box::new(rustc_codegen_ssa::base::codegen_crate(driver::Driver, tcx))
        })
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
            &rustc_codegen_ssa::back::archive::ArArchiveBuilderBuilder,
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
