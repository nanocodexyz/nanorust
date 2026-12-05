#![feature(rustc_private)]

extern crate rustc_abi;
extern crate rustc_ast;
extern crate rustc_attr_ir;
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
extern crate rustc_session;
extern crate rustc_span;
extern crate rustc_symbol_mangling;
extern crate rustc_target;

mod abi;
mod asm;
mod constant;
mod driver;
mod intrinsics;
mod lower;
mod module;
mod num;
mod place;
mod shims;
mod simd;

use rustc_codegen_ssa::traits::CodegenBackend;
use rustc_codegen_ssa::{CompiledModules, CrateInfo, TargetConfig};
use rustc_data_structures::unord::UnordSet;
use rustc_middle::dep_graph::WorkProductMap;
use rustc_middle::ty::TyCtxt;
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
        if target_of(&sess.target.llvm_target).is_none() {
            sess.dcx().fatal(format!("{UNSUPPORTED_PREFIX} target {}", sess.target.llvm_target));
        }
        CodegenBackendInit {
            global_backend_features: vec![],
            replaced_intrinsics: vec![],
            fallback_intrinsics: vec![sym::type_id_eq],
            thin_lto_supported: false,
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

    fn codegen_crate(&self, tcx: TyCtxt<'_>) -> Box<dyn Any> {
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
        crate_info: CrateInfo,
        metadata: rustc_metadata::EncodedMetadata,
        outputs: &OutputFilenames,
    ) {
        rustc_codegen_ssa::back::link::link_binary(
            sess,
            &rustc_codegen_ssa::back::archive::ArArchiveBuilderBuilder,
            compiled_modules,
            crate_info,
            metadata,
            outputs,
            self.name(),
        );
    }
}

#[unsafe(no_mangle)]
pub fn __rustc_codegen_backend() -> Box<dyn CodegenBackend> {
    Box::new(NanorustBackend)
}
