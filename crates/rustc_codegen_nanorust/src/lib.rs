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
mod fncache;
mod intrinsics;
mod lower;
mod lto;
mod module;
mod monocache;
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
            thin_lto_supported: sess.opts.cg.lto == rustc_session::config::LtoCli::Thin,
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
        if tcx.sess.lto() != rustc_session::config::Lto::No {
            driver::since_start("front end done");
        }
        partition::mark_reusable_units(tcx);
        Box::new(rustc_codegen_ssa::base::codegen_crate(driver::Driver, tcx))
    }

    fn join_codegen(
        &self,
        ongoing_codegen: Box<dyn Any>,
        sess: &Session,
        incr_comp_session: Option<&IncrCompSession>,
        _outputs: &OutputFilenames,
        crate_info: &CrateInfo,
    ) -> (CompiledModules, WorkProductMap) {
        ongoing_codegen
            .downcast::<rustc_codegen_ssa::back::write::OngoingCodegen<driver::Driver>>()
            .expect("ongoing codegen of this backend")
            .join(sess, incr_comp_session, crate_info)
    }

    fn link(
        &self,
        sess: &Session,
        compiled_modules: CompiledModules,
        mut crate_info: CrateInfo,
        metadata: rustc_metadata::EncodedMetadata,
        outputs: &OutputFilenames,
    ) {
        let staticlib_rlibs = upstream_rlibs(sess, &crate_info, Some(rustc_structures::CrateType::StaticLib));
        let crate_name = crate_info.local_crate_name;
        relink_upstream_objects(sess, &mut crate_info);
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
        if !staticlib_rlibs.is_empty() {
            restore_staticlib_objects(sess, outputs, crate_name, &staticlib_rlibs);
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

fn upstream_rlibs(sess: &Session, info: &CrateInfo, only: Option<rustc_structures::CrateType>) -> Vec<std::path::PathBuf> {
    use rustc_middle::middle::dependency_format::Linkage;
    use rustc_structures::CrateType;
    let lto = sess.lto();
    let dropped =
        lto == rustc_session::config::Lto::Fat || (lto == rustc_session::config::Lto::Thin && !sess.opts.cg.linker_plugin_lto.enabled());
    if !dropped {
        return Vec::new();
    }
    let mut rlibs: Vec<std::path::PathBuf> = Vec::new();
    for ty in info
        .crate_types
        .iter()
        .filter(|ty| **ty != CrateType::Rlib && only.is_none_or(|only| only == **ty))
    {
        let Some(list) = info.dependency_formats.get(ty) else {
            continue;
        };
        for &cnum in &info.used_crates {
            if list.get(cnum) != Some(&Linkage::Static) || info.compiler_builtins == Some(cnum) || info.is_no_builtins.contains(&cnum) {
                continue;
            }
            let Some(rlib) = info.used_crate_source.get(&cnum).and_then(|source| source.rlib.clone()) else {
                continue;
            };
            if !rlibs.contains(&rlib) && !crate::lto::rlib_has_ir(&rlib) {
                rlibs.push(rlib);
            }
        }
    }
    rlibs
}

fn restore_staticlib_objects(sess: &Session, outputs: &OutputFilenames, crate_name: Symbol, rlibs: &[std::path::PathBuf]) {
    use rustc_codegen_ssa::back::archive::{AddArchiveKind, ArchiveBuilderBuilder, ArchiveEntryKind};
    let rustc_session::config::OutFileName::Real(path) =
        rustc_session::output::out_filename(sess, rustc_structures::CrateType::StaticLib, outputs, crate_name)
    else {
        return;
    };
    let staged = path.with_extension("nanorust-lto.a");
    let mut builder = rustc_codegen_ssa::back::archive::ArArchiveBuilderBuilder.new_archive_builder(sess);
    if let Err(error) = builder.add_archive(&path, AddArchiveKind::Other) {
        sess.dcx()
            .fatal(format!("nanorust: reading {} to add upstream objects: {error}", path.display()));
    }
    let mut cache = rustc_codegen_ssa::back::rmeta_link::RmetaLinkCache::default();
    for rlib in rlibs {
        let keep_rust_objects = |_: &str, kind: ArchiveEntryKind| kind != ArchiveEntryKind::RustObj;
        if let Err(error) = builder.add_archive(rlib, AddArchiveKind::Rlib(&mut cache, &keep_rust_objects)) {
            sess.dcx()
                .fatal(format!("nanorust: adding {} to the staticlib: {error}", rlib.display()));
        }
    }
    if !builder.build(&staged, None) {
        sess.dcx().fatal(format!("nanorust: writing {}", staged.display()));
    }
    if let Err(error) = std::fs::rename(&staged, &path) {
        sess.dcx().fatal(format!("nanorust: replacing {}: {error}", path.display()));
    }
}

fn relink_upstream_objects(sess: &Session, info: &mut CrateInfo) {
    use rustc_structures::NativeLibKind;
    let rlibs = upstream_rlibs(sess, info, None);
    if rlibs.is_empty() {
        return;
    }
    let group = sess.target.binary_format == rustc_target::spec::BinaryFormat::Elf;
    let arg = |text: &str| rustc_codegen_ssa::NativeLib {
        kind: NativeLibKind::LinkArg,
        name: Symbol::intern(text),
        cfg: None,
        verbatim: false,
        dll_imports: Vec::new(),
    };
    if group {
        info.used_libraries.push(arg("--start-group"));
    }
    for rlib in &rlibs {
        info.used_libraries.push(arg(&rlib.to_string_lossy()));
    }
    if group {
        info.used_libraries.push(arg("--end-group"));
    }
}
