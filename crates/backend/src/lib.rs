mod dedup;
mod tier;

pub use tier::{AutoTierSummary, FunctionTier, classify_function_tier, classify_module_tiers, is_cold_or_glue_symbol, summarize_tiers};

use nanorust_ir::{DataId, DataInit, FuncId, InstData, Linkage, Module, SymbolRef, VerifyError, Visibility, verify_module};
use nanorust_object::unwind::{CallSite, Cfi, Frame};
use nanorust_object::{Binding, Object, ObjectError, RelocKind, Relocation, SectionId, SectionKind, SymbolId, SymbolKind};
use std::any::Any;
use std::cell::{RefCell, UnsafeCell};
use std::collections::BTreeMap;
use std::fmt;
use std::panic::{AssertUnwindSafe, catch_unwind, resume_unwind};
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::{Condvar, Mutex, OnceLock};
use std::time::Instant;

pub use nanorust_object::RelocKind as ObjectRelocKind;
pub use nanorust_object::{StripOptions, Target, strip_elf_object};

pub const FUNCTION_ALIGN_BYTES_MAX: u64 = nanorust_object::SECTION_ALIGN_MAX_BYTES;
pub const COMPACT_FUNCTION_ALIGN_X86_64: u64 = 1;
pub const COMPACT_FUNCTION_ALIGN_AARCH64: u64 = 4;
pub const OPT_SIZE_SECTION: &str = ".nanorust.opt.size";
pub const EXTRA_SECTION_ALIGN_BYTES: u64 = 8;
pub const CODEGEN_CHUNK_FUNCTIONS: usize = 8;
const OBJECT_RESERVE_SLACK: usize = 16;
const EXTERN_LENGTH_WORDS: usize = 4;
const EXTERN_LINEAR_MAX: usize = 8;
const POOL_SHARDS: usize = 16;
const POOL_LIMIT_PER_SHARD: usize = 2;
const PARALLEL_MIN_WEIGHT: u64 = 128;
const PARALLEL_MIN_WEIGHT_FAST: u64 = 4096;
const PARALLEL_MIN_FUNCS_FAST: usize = 64;
const HEAVY_FN_WEIGHT: u32 = 32;
const LOCAL_BATCH_MAX: usize = 16;
const PARALLEL_TEXT_MIN_BYTES: usize = 262_144;
const POOL_SPIN_ITERS: usize = 64;
const MAX_POOL_WORKERS: usize = 256;

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
#[repr(u8)]
pub enum OptLevel {
    None = 0,
    Template = 1,
    Speed = 2,
    Size = 3,
    SizeMin = 4,
}

impl OptLevel {
    pub const fn is_optimized(self) -> bool {
        matches!(self, OptLevel::Speed | OptLevel::Size | OptLevel::SizeMin)
    }

    pub const fn is_size(self) -> bool {
        matches!(self, OptLevel::Size | OptLevel::SizeMin)
    }

    pub const fn is_min_size(self) -> bool {
        matches!(self, OptLevel::SizeMin)
    }

    pub const fn tag_byte(self) -> u8 {
        self as u8
    }

    pub const fn from_tag_byte(tag: u8) -> Option<OptLevel> {
        match tag {
            0 => Some(OptLevel::None),
            1 => Some(OptLevel::Template),
            2 => Some(OptLevel::Speed),
            3 => Some(OptLevel::Size),
            4 => Some(OptLevel::SizeMin),
            _ => None,
        }
    }

    pub const fn default_function_align(self, target: Target) -> u64 {
        if self.is_size() {
            match target {
                Target::X86_64Linux => COMPACT_FUNCTION_ALIGN_X86_64,
                Target::Aarch64Darwin | Target::Aarch64Linux => COMPACT_FUNCTION_ALIGN_AARCH64,
            }
        } else {
            match target {
                Target::X86_64Linux => nanorust_x86_64::compile::FUNCTION_ALIGN_BYTES,
                Target::Aarch64Darwin | Target::Aarch64Linux => nanorust_aarch64::compile::FUNCTION_ALIGN_BYTES,
            }
        }
    }
}

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum CodeTarget {
    Symbol(SymbolRef),
    Extern(String),
}

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct CodeReloc {
    pub offset: u64,
    pub kind: RelocKind,
    pub target: CodeTarget,
    pub addend: i64,
}

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct PrecompiledReloc {
    pub offset: u64,
    pub symbol: String,
    pub addend: i64,
    pub kind: RelocKind,
}

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct PrecompiledSymbol {
    pub name: String,
    pub offset: u64,
    pub size: u64,
    pub linkage: Linkage,
    pub visibility: Visibility,
}

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct Precompiled {
    pub code: Vec<u8>,
    pub relocs: Vec<PrecompiledReloc>,
    pub linkage: Linkage,
    pub visibility: Visibility,
    pub symbols: Vec<PrecompiledSymbol>,
}

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct CompiledFunction {
    pub code: Vec<u8>,
    pub align: u64,
    pub relocs: Vec<CodeReloc>,
    pub cfi: Vec<(u32, Cfi)>,
    pub call_sites: Vec<CallSite>,
    pub personality: Option<CodeTarget>,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub enum BackendError {
    Verify(VerifyError),
    Unsupported { symbol: String, what: String },
    BadCode { symbol: String, what: String },
    Object(ObjectError),
}

impl fmt::Display for BackendError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            BackendError::Verify(error) => write!(f, "invalid IR: {error}"),
            BackendError::Unsupported { symbol, what } => write!(f, "unsupported in {symbol}: {what}"),
            BackendError::BadCode { symbol, what } => write!(f, "bad code for {symbol}: {what}"),
            BackendError::Object(error) => write!(f, "object writer: {error:?}"),
        }
    }
}

impl std::error::Error for BackendError {}

pub trait CodeGenerator {
    fn compile_function(&mut self, module: &Module, func: FuncId, opt: OptLevel) -> Result<CompiledFunction, BackendError>;
}

static FULL_TIER: AtomicBool = AtomicBool::new(false);
static HOST_FAST_OPT: AtomicBool = AtomicBool::new(false);
static AUTO_TIER: AtomicBool = AtomicBool::new(false);

#[derive(Clone, Copy, PartialEq, Eq)]
enum EnvTierMode {
    Default,
    Auto,
    Speed,
}

#[inline]
fn env_tier_mode() -> EnvTierMode {
    static MODE: OnceLock<EnvTierMode> = OnceLock::new();
    *MODE.get_or_init(|| match std::env::var("NANORUST_TIER").as_deref() {
        Ok("auto") => EnvTierMode::Auto,
        Ok("speed") => EnvTierMode::Speed,
        _ => EnvTierMode::Default,
    })
}

pub fn set_full_tier(full: bool) {
    FULL_TIER.store(full, Ordering::Relaxed);
}

pub fn full_tier() -> bool {
    FULL_TIER.load(Ordering::Relaxed)
}

pub fn set_host_fast_opt(fast: bool) {
    HOST_FAST_OPT.store(fast, Ordering::Relaxed);
}

pub fn host_fast_opt() -> bool {
    HOST_FAST_OPT.load(Ordering::Relaxed)
}

pub fn set_auto_tier(auto: bool) {
    AUTO_TIER.store(auto, Ordering::Relaxed);
}

pub fn auto_tier() -> bool {
    AUTO_TIER.load(Ordering::Relaxed) || env_tier_mode() == EnvTierMode::Auto
}

#[inline]
fn effective_opt(opt: OptLevel) -> OptLevel {
    if opt == OptLevel::None && env_tier_mode() == EnvTierMode::Speed {
        OptLevel::Speed
    } else if opt == OptLevel::Speed && host_fast_opt() {
        OptLevel::Template
    } else {
        opt
    }
}

#[inline]
fn target_slot(target: Target) -> usize {
    match target {
        Target::X86_64Linux => 0,
        Target::Aarch64Linux => 1,
        Target::Aarch64Darwin => 2,
    }
}

#[derive(Clone, Copy)]
enum SlabTarget {
    Func(u32),
    Data(u32),
    Extern(u32),
}

#[derive(Clone, Copy)]
struct SlabReloc {
    offset: u32,
    kind: RelocKind,
    target: SlabTarget,
    addend: i64,
}

const OWNED_NONE: u32 = u32::MAX;
const OWNED_STANDARD_CFI: u32 = u32::MAX - 1;

#[derive(Clone, Copy)]
struct SlabFunc {
    code_start: u32,
    code_len: u32,
    owned_code: u32,
    reloc_start: u32,
    reloc_len: u32,
    cfi_start: u32,
    cfi_len: u32,
    owned_cfi: u32,
    cs_start: u32,
    cs_len: u32,
    align: u64,
    code_hash: u64,
    personality: Option<SlabTarget>,
    has_extern: bool,
}

struct CompiledSlab {
    code: Vec<u8>,
    owned_codes: Vec<Vec<u8>>,
    relocs: Vec<SlabReloc>,
    extern_names: Vec<&'static str>,
    cfi: Vec<(u32, Cfi)>,
    owned_cfis: Vec<Vec<(u32, Cfi)>>,
    call_sites: Vec<CallSite>,
    funcs: Vec<SlabFunc>,
}

const SLAB_POOL_MAX: usize = 8;
const SLAB_RETAIN_BYTES_MAX: usize = 64 * 1024 * 1024;
const OBJECT_SCRATCH_MAX_SECTIONS: usize = 32768;
const SLAB_NONE: (u16, u32) = (u16::MAX, 0);

impl CompiledSlab {
    const fn new() -> CompiledSlab {
        CompiledSlab {
            code: Vec::new(),
            owned_codes: Vec::new(),
            relocs: Vec::new(),
            extern_names: Vec::new(),
            cfi: Vec::new(),
            owned_cfis: Vec::new(),
            call_sites: Vec::new(),
            funcs: Vec::new(),
        }
    }

    fn clear(&mut self) {
        self.code.clear();
        self.owned_codes.clear();
        self.relocs.clear();
        self.extern_names.clear();
        self.cfi.clear();
        self.owned_cfis.clear();
        self.call_sites.clear();
        self.funcs.clear();
    }

    #[inline(always)]
    fn intern_extern(extern_names: &mut Vec<&'static str>, name: &'static str) -> u32 {
        for (i, &existing) in extern_names.iter().enumerate() {
            if std::ptr::eq(existing.as_ptr(), name.as_ptr()) && existing.len() == name.len() {
                return i as u32;
            }
        }
        let id = extern_names.len() as u32;
        extern_names.push(name);
        id
    }

    fn reserve_hint(&mut self, func_hint: usize) {
        if self.funcs.capacity() < func_hint {
            self.funcs.reserve(func_hint - self.funcs.len());
        }
        let reloc_hint = func_hint.saturating_mul(12).min(262_144);
        if self.relocs.capacity() < reloc_hint {
            self.relocs.reserve(reloc_hint - self.relocs.len());
        }
        let code_hint = func_hint.saturating_mul(2048).min(32 * 1024 * 1024);
        if self.code.capacity() < code_hint {
            self.code.reserve(code_hint - self.code.len());
        }
    }

    fn total_code_bytes(&self) -> usize {
        self.code.len() + self.owned_codes.iter().map(Vec::len).sum::<usize>()
    }

    fn approx_bytes(&self) -> usize {
        self.code.capacity()
            + self.owned_codes.capacity() * std::mem::size_of::<Vec<u8>>()
            + self.relocs.capacity() * std::mem::size_of::<SlabReloc>()
            + self.cfi.capacity() * std::mem::size_of::<(u32, Cfi)>()
            + self.owned_cfis.capacity() * std::mem::size_of::<Vec<(u32, Cfi)>>()
            + self.call_sites.capacity() * std::mem::size_of::<CallSite>()
            + self.funcs.capacity() * std::mem::size_of::<SlabFunc>()
    }

    #[allow(clippy::too_many_arguments)]
    fn push_x86_meta_only(
        relocs: &mut Vec<SlabReloc>,
        extern_names: &mut Vec<&'static str>,
        cfi_buf: &mut Vec<(u32, Cfi)>,
        call_sites_buf: &mut Vec<CallSite>,
        funcs: &mut Vec<SlabFunc>,
        symbol: &str,
        align: u64,
        cold: bool,
        compute_hash: bool,
        code_start: u32,
        code_slice: &[u8],
        raw_relocs: &[nanorust_x86_64::CodeReloc],
        cfi: &[(u32, Cfi)],
        call_sites: &[CallSite],
        personality: Option<nanorust_x86_64::RelocTarget>,
    ) -> Result<u32, BackendError> {
        if !align.is_power_of_two() || align > FUNCTION_ALIGN_BYTES_MAX {
            return Err(BackendError::BadCode {
                symbol: symbol.to_string(),
                what: format!("alignment {align}"),
            });
        }
        let code_len = code_slice.len() as u64;
        let reloc_start = relocs.len() as u32;
        let mut has_extern = false;
        if !raw_relocs.is_empty() {
            relocs.reserve(raw_relocs.len());
            for reloc in raw_relocs {
                let offset = u64::from(reloc.offset);
                if offset >= code_len {
                    relocs.truncate(reloc_start as usize);
                    return Err(BackendError::BadCode {
                        symbol: symbol.to_string(),
                        what: format!("relocation at {offset}"),
                    });
                }
                let target = match reloc.target {
                    nanorust_x86_64::RelocTarget::Symbol(SymbolRef::Func(f)) => SlabTarget::Func(f.0),
                    nanorust_x86_64::RelocTarget::Symbol(SymbolRef::Data(d)) => SlabTarget::Data(d.0),
                    nanorust_x86_64::RelocTarget::Extern(name) => {
                        has_extern = true;
                        SlabTarget::Extern(CompiledSlab::intern_extern(extern_names, name))
                    }
                };
                relocs.push(SlabReloc {
                    offset: reloc.offset,
                    kind: nanorust_x86_64::compile::object_reloc_kind(reloc.kind),
                    target,
                    addend: reloc.addend,
                });
            }
        }
        let (cfi_start, owned_cfi) =
            if std::ptr::eq(cfi.as_ptr(), nanorust_template::STANDARD_CFI.as_ptr()) && cfi.len() == nanorust_template::STANDARD_CFI.len() {
                (0u32, OWNED_STANDARD_CFI)
            } else {
                let start = cfi_buf.len() as u32;
                if !cfi.is_empty() && cfi_buf.capacity() < cfi_buf.len() + cfi.len() {
                    cfi_buf.reserve(cfi.len().max(1024));
                }
                cfi_buf.extend_from_slice(cfi);
                (start, OWNED_NONE)
            };
        let cs_start = call_sites_buf.len() as u32;
        if !call_sites.is_empty() && call_sites_buf.capacity() < call_sites_buf.len() + call_sites.len() {
            call_sites_buf.reserve(call_sites.len().max(512));
        }
        call_sites_buf.extend_from_slice(call_sites);
        let personality = personality.map(|target| match target {
            nanorust_x86_64::RelocTarget::Symbol(SymbolRef::Func(f)) => SlabTarget::Func(f.0),
            nanorust_x86_64::RelocTarget::Symbol(SymbolRef::Data(d)) => SlabTarget::Data(d.0),
            nanorust_x86_64::RelocTarget::Extern(name) => {
                has_extern = true;
                SlabTarget::Extern(CompiledSlab::intern_extern(extern_names, name))
            }
        });
        let code_hash = if compute_hash {
            icf_func_code_prefix_hash(align, cold, code_slice)
        } else {
            0
        };
        let idx = funcs.len() as u32;
        funcs.push(SlabFunc {
            code_start,
            code_len: code_len as u32,
            owned_code: OWNED_NONE,
            reloc_start,
            reloc_len: raw_relocs.len() as u32,
            cfi_start,
            cfi_len: cfi.len() as u32,
            owned_cfi,
            cs_start,
            cs_len: call_sites.len() as u32,
            align,
            code_hash,
            personality,
            has_extern,
        });
        Ok(idx)
    }

    fn push_x86_owned(
        &mut self,
        symbol: &str,
        align: u64,
        cold: bool,
        compute_hash: bool,
        compiled: nanorust_x86_64::CompiledCode,
    ) -> Result<u32, BackendError> {
        if !align.is_power_of_two() || align > FUNCTION_ALIGN_BYTES_MAX {
            return Err(BackendError::BadCode {
                symbol: symbol.to_string(),
                what: format!("alignment {align}"),
            });
        }
        let code_len = compiled.code.len() as u64;
        let reloc_start = self.relocs.len() as u32;
        let reloc_len = compiled.relocs.len() as u32;
        let mut has_extern = false;
        if !compiled.relocs.is_empty() {
            self.relocs.reserve(compiled.relocs.len());
            for reloc in &compiled.relocs {
                let offset = u64::from(reloc.offset);
                if offset >= code_len {
                    return Err(BackendError::BadCode {
                        symbol: symbol.to_string(),
                        what: format!("relocation at {offset}"),
                    });
                }
                let target = match reloc.target {
                    nanorust_x86_64::RelocTarget::Symbol(SymbolRef::Func(f)) => SlabTarget::Func(f.0),
                    nanorust_x86_64::RelocTarget::Symbol(SymbolRef::Data(d)) => SlabTarget::Data(d.0),
                    nanorust_x86_64::RelocTarget::Extern(name) => {
                        has_extern = true;
                        SlabTarget::Extern(CompiledSlab::intern_extern(&mut self.extern_names, name))
                    }
                };
                self.relocs.push(SlabReloc {
                    offset: reloc.offset,
                    kind: nanorust_x86_64::compile::object_reloc_kind(reloc.kind),
                    target,
                    addend: reloc.addend,
                });
            }
        }
        let code_hash = if compute_hash {
            icf_func_code_prefix_hash(align, cold, &compiled.code)
        } else {
            0
        };
        let owned_code = self.owned_codes.len() as u32;
        self.owned_codes.push(compiled.code);
        let (owned_cfi, cfi_len) = if compiled.cfi.is_empty() {
            (OWNED_NONE, 0u32)
        } else {
            let len = compiled.cfi.len() as u32;
            let id = self.owned_cfis.len() as u32;
            self.owned_cfis.push(compiled.cfi);
            (id, len)
        };
        let cs_start = self.call_sites.len() as u32;
        let cs_len = compiled.call_sites.len() as u32;
        if !compiled.call_sites.is_empty() && self.call_sites.capacity() < self.call_sites.len() + compiled.call_sites.len() {
            self.call_sites.reserve(compiled.call_sites.len().max(512));
        }
        self.call_sites.extend_from_slice(&compiled.call_sites);
        let personality = compiled.personality.map(|target| match target {
            nanorust_x86_64::RelocTarget::Symbol(SymbolRef::Func(f)) => SlabTarget::Func(f.0),
            nanorust_x86_64::RelocTarget::Symbol(SymbolRef::Data(d)) => SlabTarget::Data(d.0),
            nanorust_x86_64::RelocTarget::Extern(name) => {
                has_extern = true;
                SlabTarget::Extern(CompiledSlab::intern_extern(&mut self.extern_names, name))
            }
        });
        let idx = self.funcs.len() as u32;
        self.funcs.push(SlabFunc {
            code_start: 0,
            code_len: code_len as u32,
            owned_code,
            reloc_start,
            reloc_len,
            cfi_start: 0,
            cfi_len,
            owned_cfi,
            cs_start,
            cs_len,
            align,
            code_hash,
            personality,
            has_extern,
        });
        Ok(idx)
    }

    #[allow(clippy::too_many_arguments)]
    fn push_a64_borrowed(
        &mut self,
        symbol: &str,
        align: u64,
        cold: bool,
        compute_hash: bool,
        code: &[u8],
        raw_relocs: &[nanorust_aarch64::CodeReloc],
        cfi: &[(u32, Cfi)],
        call_sites: &[CallSite],
        personality: Option<nanorust_aarch64::RelocTarget>,
    ) -> Result<u32, BackendError> {
        if !align.is_power_of_two() || align > FUNCTION_ALIGN_BYTES_MAX {
            return Err(BackendError::BadCode {
                symbol: symbol.to_string(),
                what: format!("alignment {align}"),
            });
        }
        let code_len = code.len() as u64;
        let code_start = self.code.len() as u32;
        if self.code.capacity() < self.code.len() + code.len() {
            self.code.reserve(code.len().max(65536));
        }
        self.code.extend_from_slice(code);
        let reloc_start = self.relocs.len() as u32;
        let mut has_extern = false;
        if !raw_relocs.is_empty() {
            self.relocs.reserve(raw_relocs.len());
            for reloc in raw_relocs {
                let offset = u64::from(reloc.offset);
                if offset >= code_len {
                    return Err(BackendError::BadCode {
                        symbol: symbol.to_string(),
                        what: format!("relocation at {offset}"),
                    });
                }
                let target = match reloc.target {
                    nanorust_aarch64::RelocTarget::Symbol(SymbolRef::Func(f)) => SlabTarget::Func(f.0),
                    nanorust_aarch64::RelocTarget::Symbol(SymbolRef::Data(d)) => SlabTarget::Data(d.0),
                    nanorust_aarch64::RelocTarget::Extern(name) => {
                        has_extern = true;
                        SlabTarget::Extern(CompiledSlab::intern_extern(&mut self.extern_names, name))
                    }
                };
                self.relocs.push(SlabReloc {
                    offset: reloc.offset,
                    kind: reloc.kind,
                    target,
                    addend: reloc.addend,
                });
            }
        }
        let cfi_start = self.cfi.len() as u32;
        self.cfi.extend_from_slice(cfi);
        let cs_start = self.call_sites.len() as u32;
        self.call_sites.extend_from_slice(call_sites);
        let personality = personality.map(|target| match target {
            nanorust_aarch64::RelocTarget::Symbol(SymbolRef::Func(f)) => SlabTarget::Func(f.0),
            nanorust_aarch64::RelocTarget::Symbol(SymbolRef::Data(d)) => SlabTarget::Data(d.0),
            nanorust_aarch64::RelocTarget::Extern(name) => {
                has_extern = true;
                SlabTarget::Extern(CompiledSlab::intern_extern(&mut self.extern_names, name))
            }
        });
        let code_hash = if compute_hash {
            icf_func_code_prefix_hash(align, cold, code)
        } else {
            0
        };
        let idx = self.funcs.len() as u32;
        self.funcs.push(SlabFunc {
            code_start,
            code_len: code.len() as u32,
            owned_code: OWNED_NONE,
            reloc_start,
            reloc_len: raw_relocs.len() as u32,
            cfi_start,
            cfi_len: cfi.len() as u32,
            owned_cfi: OWNED_NONE,
            cs_start,
            cs_len: call_sites.len() as u32,
            align,
            code_hash,
            personality,
            has_extern,
        });
        Ok(idx)
    }

    fn push_a64_owned(
        &mut self,
        symbol: &str,
        align: u64,
        cold: bool,
        compute_hash: bool,
        compiled: nanorust_aarch64::CompiledCode,
    ) -> Result<u32, BackendError> {
        if !align.is_power_of_two() || align > FUNCTION_ALIGN_BYTES_MAX {
            return Err(BackendError::BadCode {
                symbol: symbol.to_string(),
                what: format!("alignment {align}"),
            });
        }
        let code_len = compiled.code.len() as u64;
        let reloc_start = self.relocs.len() as u32;
        let reloc_len = compiled.relocs.len() as u32;
        let mut has_extern = false;
        if !compiled.relocs.is_empty() {
            self.relocs.reserve(compiled.relocs.len());
            for reloc in &compiled.relocs {
                let offset = u64::from(reloc.offset);
                if offset >= code_len {
                    return Err(BackendError::BadCode {
                        symbol: symbol.to_string(),
                        what: format!("relocation at {offset}"),
                    });
                }
                let target = match reloc.target {
                    nanorust_aarch64::RelocTarget::Symbol(SymbolRef::Func(f)) => SlabTarget::Func(f.0),
                    nanorust_aarch64::RelocTarget::Symbol(SymbolRef::Data(d)) => SlabTarget::Data(d.0),
                    nanorust_aarch64::RelocTarget::Extern(name) => {
                        has_extern = true;
                        SlabTarget::Extern(CompiledSlab::intern_extern(&mut self.extern_names, name))
                    }
                };
                self.relocs.push(SlabReloc {
                    offset: reloc.offset,
                    kind: reloc.kind,
                    target,
                    addend: reloc.addend,
                });
            }
        }
        let code_hash = if compute_hash {
            icf_func_code_prefix_hash(align, cold, &compiled.code)
        } else {
            0
        };
        let owned_code = self.owned_codes.len() as u32;
        self.owned_codes.push(compiled.code);
        let (owned_cfi, cfi_len) = if compiled.cfi.is_empty() {
            (OWNED_NONE, 0u32)
        } else {
            let len = compiled.cfi.len() as u32;
            let id = self.owned_cfis.len() as u32;
            self.owned_cfis.push(compiled.cfi);
            (id, len)
        };
        let cs_start = self.call_sites.len() as u32;
        let cs_len = compiled.call_sites.len() as u32;
        self.call_sites.extend_from_slice(&compiled.call_sites);
        let personality = compiled.personality.map(|target| match target {
            nanorust_aarch64::RelocTarget::Symbol(SymbolRef::Func(f)) => SlabTarget::Func(f.0),
            nanorust_aarch64::RelocTarget::Symbol(SymbolRef::Data(d)) => SlabTarget::Data(d.0),
            nanorust_aarch64::RelocTarget::Extern(name) => {
                has_extern = true;
                SlabTarget::Extern(CompiledSlab::intern_extern(&mut self.extern_names, name))
            }
        });
        let idx = self.funcs.len() as u32;
        self.funcs.push(SlabFunc {
            code_start: 0,
            code_len: code_len as u32,
            owned_code,
            reloc_start,
            reloc_len,
            cfi_start: 0,
            cfi_len,
            owned_cfi,
            cs_start,
            cs_len,
            align,
            code_hash,
            personality,
            has_extern,
        });
        Ok(idx)
    }
}

static WORKER_SLAB_POOL: OnceLock<Mutex<Vec<CompiledSlab>>> = OnceLock::new();

fn worker_slab_pool() -> &'static Mutex<Vec<CompiledSlab>> {
    WORKER_SLAB_POOL.get_or_init(|| Mutex::new(Vec::new()))
}

thread_local! {
    static LOCAL_SLAB: std::cell::RefCell<Option<CompiledSlab>> = const { std::cell::RefCell::new(None) };
    static LOCAL_SLAB_MAP: std::cell::RefCell<Vec<(u16, u32)>> = const { std::cell::RefCell::new(Vec::new()) };
}

fn take_worker_slab(keep_local: bool) -> CompiledSlab {
    if keep_local && let Ok(Some(mut slab)) = LOCAL_SLAB.try_with(|cell| cell.try_borrow_mut().ok().and_then(|mut s| s.take())) {
        slab.clear();
        return slab;
    }
    if let Ok(mut pool) = worker_slab_pool().lock()
        && let Some(mut slab) = pool.pop()
    {
        slab.clear();
        return slab;
    }
    CompiledSlab::new()
}

fn return_worker_slab(mut slab: CompiledSlab, keep_local: bool) {
    if slab.approx_bytes() > SLAB_RETAIN_BYTES_MAX {
        return;
    }
    slab.clear();
    if keep_local {
        let returned = LOCAL_SLAB.try_with(|cell| {
            if let Ok(mut slot) = cell.try_borrow_mut()
                && slot.is_none()
            {
                *slot = Some(slab);
                return None;
            }
            Some(slab)
        });
        match returned {
            Ok(None) => return,
            Ok(Some(s)) => slab = s,
            Err(_) => return,
        }
    }
    if let Ok(mut pool) = worker_slab_pool().lock()
        && pool.len() < SLAB_POOL_MAX
    {
        pool.push(slab);
    }
}

struct X86Generator {
    compiler: Option<nanorust_x86_64::Compiler>,
}

impl X86Generator {
    fn new() -> X86Generator {
        X86Generator { compiler: None }
    }

    #[inline]
    fn compiler_mut(&mut self) -> &mut nanorust_x86_64::Compiler {
        self.compiler.get_or_insert_with(nanorust_x86_64::Compiler::new)
    }

    #[inline]
    #[allow(clippy::too_many_arguments)]
    fn compile_into_slab_with_emitter(
        &mut self,
        emitter: &mut nanorust_template::TemplateEmitter<'_>,
        module: &Module,
        func: FuncId,
        opt: OptLevel,
        use_template: bool,
        force_local: bool,
        slab: &mut CompiledSlab,
    ) -> Result<u32, BackendError> {
        let f = module.func(func);
        let symbol = f.name.as_str();
        let cold = f.cold;
        let compute_hash = opt.is_optimized();
        if use_template {
            let debug = opt == OptLevel::None;
            let code_start = slab.code.len() as u32;
            let slab_code = &mut slab.code;
            let slab_relocs = &mut slab.relocs;
            let slab_extern_names = &mut slab.extern_names;
            let slab_cfi = &mut slab.cfi;
            let slab_call_sites = &mut slab.call_sites;
            let slab_funcs = &mut slab.funcs;
            match emitter.compile_into_buf(
                module,
                func,
                debug,
                slab_code,
                |code_slice, raw_relocs, cfi, call_sites, personality| {
                    CompiledSlab::push_x86_meta_only(
                        slab_relocs,
                        slab_extern_names,
                        slab_cfi,
                        slab_call_sites,
                        slab_funcs,
                        symbol,
                        nanorust_x86_64::compile::FUNCTION_ALIGN_BYTES,
                        cold,
                        compute_hash,
                        code_start,
                        code_slice,
                        raw_relocs,
                        cfi,
                        call_sites,
                        personality,
                    )
                },
            ) {
                Ok(Ok(idx)) => return Ok(idx),
                Ok(Err(err)) => {
                    slab.code.truncate(code_start as usize);
                    return Err(err);
                }
                Err(_) => {
                    slab.code.truncate(code_start as usize);
                }
            }
        }
        let is_local = force_local || matches!(opt, OptLevel::None | OptLevel::Template);
        let compiler = self.compiler_mut();
        compiler.local = is_local;
        let compiled = compiler.compile_function(module, func).map_err(|error| BackendError::Unsupported {
            symbol: module.func(func).name.clone(),
            what: error.what,
        })?;
        let align = if opt.is_size() {
            opt.default_function_align(Target::X86_64Linux)
        } else {
            compiled.align.max(opt.default_function_align(Target::X86_64Linux))
        };
        slab.push_x86_owned(symbol, align, cold, compute_hash, compiled)
    }

    #[inline]
    fn compile(&mut self, module: &Module, func: FuncId, opt: OptLevel) -> Result<CompiledFunction, BackendError> {
        self.compile_mode(module, func, opt, false)
    }

    #[inline]
    fn compile_mode(&mut self, module: &Module, func: FuncId, opt: OptLevel, force_local: bool) -> Result<CompiledFunction, BackendError> {
        let opt = effective_opt(opt);
        if opt == OptLevel::Template || (opt == OptLevel::None && !full_tier()) {
            let debug = opt == OptLevel::None;
            if let Ok(compiled) =
                nanorust_template::compile_function_with(module, func, debug, |code, raw_relocs, cfi, call_sites, personality| {
                    let mut relocs = Vec::with_capacity(raw_relocs.len());
                    for reloc in raw_relocs {
                        relocs.push(CodeReloc {
                            offset: u64::from(reloc.offset),
                            kind: nanorust_x86_64::compile::object_reloc_kind(reloc.kind),
                            target: match reloc.target {
                                nanorust_x86_64::RelocTarget::Symbol(symbol) => CodeTarget::Symbol(symbol),
                                nanorust_x86_64::RelocTarget::Extern(name) => CodeTarget::Extern(name.to_string()),
                            },
                            addend: reloc.addend,
                        });
                    }
                    let personality = personality.map(|target| match target {
                        nanorust_x86_64::RelocTarget::Symbol(symbol) => CodeTarget::Symbol(symbol),
                        nanorust_x86_64::RelocTarget::Extern(name) => CodeTarget::Extern(name.to_string()),
                    });
                    CompiledFunction {
                        code: code.to_vec(),
                        align: nanorust_x86_64::compile::FUNCTION_ALIGN_BYTES,
                        relocs,
                        cfi,
                        call_sites,
                        personality,
                    }
                })
            {
                return Ok(compiled);
            }
        }
        let is_local = force_local || matches!(opt, OptLevel::None | OptLevel::Template);
        let compiler = self.compiler_mut();
        compiler.local = is_local;
        let compiled = compiler.compile_function(module, func).map_err(|error| BackendError::Unsupported {
            symbol: module.func(func).name.clone(),
            what: error.what,
        })?;
        let mut relocs = Vec::with_capacity(compiled.relocs.len());
        for reloc in compiled.relocs {
            relocs.push(CodeReloc {
                offset: u64::from(reloc.offset),
                kind: nanorust_x86_64::compile::object_reloc_kind(reloc.kind),
                target: match reloc.target {
                    nanorust_x86_64::RelocTarget::Symbol(symbol) => CodeTarget::Symbol(symbol),
                    nanorust_x86_64::RelocTarget::Extern(name) => CodeTarget::Extern(name.to_string()),
                },
                addend: reloc.addend,
            });
        }
        let personality = compiled.personality.map(|target| match target {
            nanorust_x86_64::RelocTarget::Symbol(symbol) => CodeTarget::Symbol(symbol),
            nanorust_x86_64::RelocTarget::Extern(name) => CodeTarget::Extern(name.to_string()),
        });
        let align = if opt.is_size() {
            opt.default_function_align(Target::X86_64Linux)
        } else {
            compiled.align.max(opt.default_function_align(Target::X86_64Linux))
        };
        Ok(CompiledFunction {
            code: compiled.code,
            align,
            relocs,
            cfi: compiled.cfi,
            call_sites: compiled.call_sites,
            personality,
        })
    }
}

impl CodeGenerator for X86Generator {
    fn compile_function(&mut self, module: &Module, func: FuncId, opt: OptLevel) -> Result<CompiledFunction, BackendError> {
        self.compile(module, func, opt)
    }
}

struct Aarch64Generator {
    abi: nanorust_aarch64::Abi,
    compiler: Option<nanorust_aarch64::Compiler>,
    template: Option<nanorust_template::a64::Compiler>,
}

impl Aarch64Generator {
    fn new(abi: nanorust_aarch64::Abi, with_template: bool) -> Aarch64Generator {
        Aarch64Generator {
            abi,
            compiler: None,
            template: with_template.then(nanorust_template::a64::Compiler::new),
        }
    }

    #[inline]
    fn compiler_mut(&mut self) -> &mut nanorust_aarch64::Compiler {
        let abi = self.abi;
        self.compiler.get_or_insert_with(|| nanorust_aarch64::Compiler::new(abi))
    }

    #[inline]
    fn compile_into_slab(&mut self, module: &Module, func: FuncId, opt: OptLevel, slab: &mut CompiledSlab) -> Result<u32, BackendError> {
        let opt = effective_opt(opt);
        let f = module.func(func);
        let symbol = f.name.as_str();
        let cold = f.cold;
        let align = opt.default_function_align(Target::Aarch64Linux);
        let compute_hash = opt.is_optimized();
        if opt == OptLevel::Template
            && let Some(template) = self.template.as_mut()
            && let Ok(res) = template.compile_into_borrowed(module, func, |code, raw_relocs, cfi| {
                slab.push_a64_borrowed(symbol, align, cold, compute_hash, code, raw_relocs, cfi, &[], None)
            })
        {
            return res;
        }
        let is_local = matches!(opt, OptLevel::None | OptLevel::Template);
        let compiler = self.compiler_mut();
        compiler.local = is_local;
        let compiled = compiler.compile_function(module, func).map_err(|error| BackendError::Unsupported {
            symbol: module.func(func).name.clone(),
            what: error.what,
        })?;
        let align = if opt.is_size() { align } else { compiled.align.max(align) };
        slab.push_a64_owned(symbol, align, cold, compute_hash, compiled)
    }

    #[inline]
    fn compile(&mut self, module: &Module, func: FuncId, opt: OptLevel) -> Result<CompiledFunction, BackendError> {
        let opt = effective_opt(opt);
        let templated = match (&mut self.template, opt) {
            (Some(template), OptLevel::Template) => template.compile_function(module, func).ok(),
            _ => None,
        };
        let compiled = match templated {
            Some(compiled) => compiled,
            None => {
                let is_local = matches!(opt, OptLevel::None | OptLevel::Template);
                let compiler = self.compiler_mut();
                compiler.local = is_local;
                compiler.compile_function(module, func).map_err(|error| BackendError::Unsupported {
                    symbol: module.func(func).name.clone(),
                    what: error.what,
                })?
            }
        };
        let target_of = |target: nanorust_aarch64::RelocTarget| match target {
            nanorust_aarch64::RelocTarget::Symbol(symbol) => CodeTarget::Symbol(symbol),
            nanorust_aarch64::RelocTarget::Extern(name) => CodeTarget::Extern(name.to_string()),
        };
        let mut relocs = Vec::with_capacity(compiled.relocs.len());
        for reloc in &compiled.relocs {
            relocs.push(CodeReloc {
                offset: u64::from(reloc.offset),
                kind: reloc.kind,
                target: target_of(reloc.target),
                addend: reloc.addend,
            });
        }
        Ok(CompiledFunction {
            code: compiled.code,
            align: if opt.is_size() {
                opt.default_function_align(Target::Aarch64Linux)
            } else {
                compiled.align.max(opt.default_function_align(Target::Aarch64Linux))
            },
            relocs,
            cfi: compiled.cfi,
            call_sites: compiled.call_sites,
            personality: compiled.personality.map(target_of),
        })
    }
}

impl CodeGenerator for Aarch64Generator {
    fn compile_function(&mut self, module: &Module, func: FuncId, opt: OptLevel) -> Result<CompiledFunction, BackendError> {
        self.compile(module, func, opt)
    }
}

enum Generator {
    X86(Box<X86Generator>),
    Aarch64(Box<Aarch64Generator>),
}

impl Generator {
    fn new(target: Target) -> Generator {
        match target {
            Target::X86_64Linux => Generator::X86(Box::new(X86Generator::new())),
            Target::Aarch64Linux => Generator::Aarch64(Box::new(Aarch64Generator::new(nanorust_aarch64::Abi::Aapcs64, true))),
            Target::Aarch64Darwin => Generator::Aarch64(Box::new(Aarch64Generator::new(nanorust_aarch64::Abi::Darwin, false))),
        }
    }

    #[inline]
    fn compile_function(&mut self, module: &Module, func: FuncId, opt: OptLevel) -> Result<CompiledFunction, BackendError> {
        match self {
            Generator::X86(generator) => generator.compile(module, func, opt),
            Generator::Aarch64(generator) => generator.compile(module, func, opt),
        }
    }

    #[inline]
    fn compile_function_auto(
        &mut self,
        module: &Module,
        func: FuncId,
        opt: OptLevel,
        warm: bool,
    ) -> Result<CompiledFunction, BackendError> {
        match self {
            Generator::X86(generator) => generator.compile_mode(module, func, opt, warm),
            Generator::Aarch64(generator) => generator.compile(module, func, opt),
        }
    }

    #[inline]
    #[allow(clippy::too_many_arguments)]
    fn compile_into_slab_with_emitter(
        &mut self,
        emitter: &mut nanorust_template::TemplateEmitter<'_>,
        module: &Module,
        func: FuncId,
        opt: OptLevel,
        use_template: bool,
        warm: bool,
        slab: &mut CompiledSlab,
    ) -> Result<u32, BackendError> {
        match self {
            Generator::X86(generator) => generator.compile_into_slab_with_emitter(emitter, module, func, opt, use_template, warm, slab),
            Generator::Aarch64(generator) => generator.compile_into_slab(module, func, opt, slab),
        }
    }
}

impl CodeGenerator for Generator {
    fn compile_function(&mut self, module: &Module, func: FuncId, opt: OptLevel) -> Result<CompiledFunction, BackendError> {
        Generator::compile_function(self, module, func, opt)
    }
}

#[repr(align(128))]
struct GeneratorShard {
    slots: [Mutex<Vec<Generator>>; 3],
}

impl GeneratorShard {
    fn new() -> GeneratorShard {
        GeneratorShard {
            slots: [Mutex::new(Vec::new()), Mutex::new(Vec::new()), Mutex::new(Vec::new())],
        }
    }
}

struct GeneratorPool {
    shards: [GeneratorShard; POOL_SHARDS],
}

impl GeneratorPool {
    fn new() -> GeneratorPool {
        GeneratorPool {
            shards: std::array::from_fn(|_| GeneratorShard::new()),
        }
    }

    fn take(&self, target: Target, shard_hint: usize) -> Generator {
        let target_idx = target_slot(target);
        let primary = shard_hint & (POOL_SHARDS - 1);
        if let Ok(mut guard) = self.shards[primary].slots[target_idx].lock()
            && let Some(generator) = guard.pop()
        {
            return generator;
        }
        for offset in 1..POOL_SHARDS {
            let idx = (primary + offset) & (POOL_SHARDS - 1);
            if let Ok(mut guard) = self.shards[idx].slots[target_idx].try_lock()
                && let Some(generator) = guard.pop()
            {
                return generator;
            }
        }
        Generator::new(target)
    }

    fn put(&self, target: Target, shard_hint: usize, generator: Generator) {
        let target_idx = target_slot(target);
        let primary = shard_hint & (POOL_SHARDS - 1);
        if let Ok(mut guard) = self.shards[primary].slots[target_idx].lock()
            && guard.len() < POOL_LIMIT_PER_SHARD
        {
            guard.push(generator);
        }
    }
}

fn generator_pool() -> &'static GeneratorPool {
    static POOL: OnceLock<GeneratorPool> = OnceLock::new();
    POOL.get_or_init(GeneratorPool::new)
}

thread_local! {
    static LOCAL_GENERATORS: RefCell<[Option<Generator>; 3]> = const { RefCell::new([None, None, None]) };
}

fn with_worker_generator<R>(target: Target, worker_id: usize, keep_local: bool, f: impl FnOnce(&mut Generator) -> R) -> R {
    let slot = target_slot(target);
    let taken = if keep_local {
        LOCAL_GENERATORS.with(|cell| cell.borrow_mut()[slot].take())
    } else {
        None
    };
    let mut generator = taken.unwrap_or_else(|| generator_pool().take(target, worker_id));
    let result = catch_unwind(AssertUnwindSafe(|| f(&mut generator)));
    if keep_local {
        LOCAL_GENERATORS.with(|cell| {
            cell.borrow_mut()[slot] = Some(generator);
        });
    } else {
        generator_pool().put(target, worker_id, generator);
    }
    match result {
        Ok(value) => value,
        Err(payload) => resume_unwind(payload),
    }
}

fn with_local_generator<R>(target: Target, f: impl FnOnce(&mut Generator) -> R) -> R {
    with_worker_generator(target, 0, true, f)
}

fn stats_enabled() -> bool {
    static ENABLED: OnceLock<bool> = OnceLock::new();
    *ENABLED.get_or_init(|| std::env::var_os("NANORUST_STATS").is_some_and(|v| v == "1"))
}

#[allow(clippy::too_many_arguments)]
fn report_stats(
    target: Target,
    opt: OptLevel,
    threads: usize,
    funcs: usize,
    code_bytes: usize,
    verify_ns: u128,
    opt_ns: u128,
    codegen_ns: u128,
    object_ns: u128,
) {
    let total_ns = verify_ns + opt_ns + codegen_ns + object_ns;
    eprintln!(
        "nanorust-backend: target={} opt={:?} threads={} funcs={} code_bytes={} verify_ms={:.2} opt_ms={:.2} codegen_ms={:.2} object_ms={:.2} total_ms={:.2}",
        target.name(),
        opt,
        threads,
        funcs,
        code_bytes,
        verify_ns as f64 / 1e6,
        opt_ns as f64 / 1e6,
        codegen_ns as f64 / 1e6,
        object_ns as f64 / 1e6,
        total_ns as f64 / 1e6,
    );
}

#[derive(Clone, Copy)]
struct ScopedJob {
    run: fn(*const (), usize, bool),
    data: *const (),
    active_workers: usize,
}

unsafe impl Send for ScopedJob {}
unsafe impl Sync for ScopedJob {}

struct PoolState {
    spawned: usize,
    epoch: u64,
    job: Option<ScopedJob>,
    panic: Option<Box<dyn Any + Send + 'static>>,
}

struct WorkerPool {
    claimed: AtomicBool,
    remaining: AtomicUsize,
    state: Mutex<PoolState>,
    wake: Condvar,
    done: Condvar,
}

struct PoolClaimGuard<'a> {
    pool: &'a WorkerPool,
}

impl Drop for PoolClaimGuard<'_> {
    fn drop(&mut self) {
        self.pool.claimed.store(false, Ordering::Release);
    }
}

impl WorkerPool {
    fn new() -> WorkerPool {
        WorkerPool {
            claimed: AtomicBool::new(false),
            remaining: AtomicUsize::new(0),
            state: Mutex::new(PoolState {
                spawned: 0,
                epoch: 0,
                job: None,
                panic: None,
            }),
            wake: Condvar::new(),
            done: Condvar::new(),
        }
    }

    fn worker_loop(&'static self, worker_id: usize, mut seen_epoch: u64) {
        loop {
            let job = {
                let mut guard = self.state.lock().unwrap_or_else(|e| e.into_inner());
                while guard.epoch == seen_epoch {
                    guard = self.wake.wait(guard).unwrap_or_else(|e| e.into_inner());
                }
                seen_epoch = guard.epoch;
                let Some(job) = guard.job else {
                    continue;
                };
                if worker_id >= job.active_workers {
                    continue;
                }
                job
            };
            let result = catch_unwind(AssertUnwindSafe(|| (job.run)(job.data, worker_id, true)));
            if let Err(payload) = result {
                let mut guard = self.state.lock().unwrap_or_else(|e| e.into_inner());
                if guard.panic.is_none() {
                    guard.panic = Some(payload);
                }
            }
            if self.remaining.fetch_sub(1, Ordering::AcqRel) == 1 {
                let _guard = self.state.lock().unwrap_or_else(|e| e.into_inner());
                self.done.notify_one();
            }
        }
    }

    fn run_scoped<F: Fn(usize, bool) + Sync>(&'static self, workers: usize, work: &F) {
        assert!(workers >= 1);
        if workers == 1 {
            work(0, true);
            return;
        }
        let capped = workers.min(MAX_POOL_WORKERS);
        if self
            .claimed
            .compare_exchange(false, true, Ordering::Acquire, Ordering::Relaxed)
            .is_err()
        {
            std::thread::scope(|scope| {
                for worker_id in 1..capped {
                    scope.spawn(move || work(worker_id, false));
                }
                work(0, true);
            });
            return;
        }
        let _claim = PoolClaimGuard { pool: self };
        fn trampoline<F: Fn(usize, bool) + Sync>(data: *const (), worker_id: usize, keep_local: bool) {
            let work = unsafe { &*(data as *const F) };
            work(worker_id, keep_local);
        }
        let need_daemons = capped - 1;
        {
            let mut guard = self.state.lock().unwrap_or_else(|e| e.into_inner());
            let prev_epoch = guard.epoch;
            while guard.spawned < need_daemons {
                let id = guard.spawned + 1;
                guard.spawned += 1;
                let spawn_epoch = prev_epoch;
                std::thread::Builder::new()
                    .name(format!("nr-worker-{id}"))
                    .spawn(move || self.worker_loop(id, spawn_epoch))
                    .expect("spawn backend worker");
            }
            guard.job = Some(ScopedJob {
                run: trampoline::<F>,
                data: (work as *const F).cast(),
                active_workers: capped,
            });
            guard.panic = None;
            self.remaining.store(need_daemons, Ordering::Release);
            guard.epoch = prev_epoch.wrapping_add(1);
            self.wake.notify_all();
        }
        let local_result = catch_unwind(AssertUnwindSafe(|| work(0, true)));
        for _ in 0..POOL_SPIN_ITERS {
            if self.remaining.load(Ordering::Acquire) == 0 {
                break;
            }
            std::hint::spin_loop();
        }
        let worker_panic = {
            let mut guard = self.state.lock().unwrap_or_else(|e| e.into_inner());
            while self.remaining.load(Ordering::Acquire) > 0 {
                guard = self.done.wait(guard).unwrap_or_else(|e| e.into_inner());
            }
            guard.job = None;
            guard.panic.take()
        };
        if let Err(payload) = local_result {
            resume_unwind(payload);
        }
        if let Some(payload) = worker_panic {
            resume_unwind(payload);
        }
    }
}

const WORKER_POOLS_COUNT: usize = 4;

fn worker_pools() -> &'static [WorkerPool; WORKER_POOLS_COUNT] {
    static POOLS: OnceLock<[WorkerPool; WORKER_POOLS_COUNT]> = OnceLock::new();
    POOLS.get_or_init(|| [WorkerPool::new(), WorkerPool::new(), WorkerPool::new(), WorkerPool::new()])
}

fn worker_pool() -> &'static WorkerPool {
    let pools = worker_pools();
    for pool in pools {
        if !pool.claimed.load(Ordering::Relaxed) {
            return pool;
        }
    }
    &pools[0]
}

pub fn run_scoped_workers<F: Fn(usize, bool) + Sync>(workers: usize, work: &F) {
    worker_pool().run_scoped(workers, work);
}

pub fn with_pooled_generator<R>(target: Target, worker_id: usize, keep_local: bool, f: impl FnOnce(&mut dyn CodeGenerator) -> R) -> R {
    with_worker_generator(target, worker_id, keep_local, |generator| f(generator))
}

pub fn code_generator(target: Target) -> Box<dyn CodeGenerator> {
    match target {
        Target::X86_64Linux => Box::new(X86Generator::new()),
        Target::Aarch64Linux => Box::new(Aarch64Generator::new(nanorust_aarch64::Abi::Aapcs64, true)),
        Target::Aarch64Darwin => Box::new(Aarch64Generator::new(nanorust_aarch64::Abi::Darwin, false)),
    }
}

fn module_needs_kernel_bodies(module: &Module) -> bool {
    for function in module.funcs.iter() {
        let Some(body) = &function.body else {
            continue;
        };
        for inst in body.insts.iter() {
            if let InstData::Kernel { kernel, .. } = inst
                && let Some(name) = kernel.info().body
                && module.func_by_name(name).is_none_or(|id| module.funcs[id].body.is_none())
            {
                return true;
            }
        }
    }
    false
}

fn prepare_kernel_bodies(module: &mut Module) {
    if module_needs_kernel_bodies(module) {
        nanorust_kernel_bodies::add_used(module);
    }
}

fn with_kernel_bodies<T>(module: &Module, compile: impl FnOnce(&Module) -> Result<T, BackendError>) -> Result<T, BackendError> {
    if !module_needs_kernel_bodies(module) {
        return compile(module);
    }
    let mut owned = module.clone();
    nanorust_kernel_bodies::add_used(&mut owned);
    compile(&owned)
}

pub fn compile_module(module: &Module, target: Target, opt: OptLevel) -> Result<Vec<u8>, BackendError> {
    compile_module_precompiled(module, target, opt, &BTreeMap::new())
}
#[allow(clippy::too_many_arguments)]
fn report_auto_stats(
    target: Target,
    threads: usize,
    fast_funcs: usize,
    warm_funcs: usize,
    hot_funcs: usize,
    code_bytes: usize,
    verify_ns: u128,
    opt_ns: u128,
    codegen_ns: u128,
    object_ns: u128,
) {
    let total_ns = verify_ns + opt_ns + codegen_ns + object_ns;
    let funcs = fast_funcs + warm_funcs + hot_funcs;
    eprintln!(
        "nanorust-backend: target={} opt=Auto threads={} funcs={} fast_funcs={} hot_funcs={} warm_funcs={} code_bytes={} verify_ms={:.2} opt_ms={:.2} codegen_ms={:.2} object_ms={:.2} total_ms={:.2}",
        target.name(),
        threads,
        funcs,
        fast_funcs,
        hot_funcs,
        warm_funcs,
        code_bytes,
        verify_ns as f64 / 1e6,
        opt_ns as f64 / 1e6,
        codegen_ns as f64 / 1e6,
        object_ns as f64 / 1e6,
        total_ns as f64 / 1e6,
    );
}

fn compile_all_auto_local_into_slab(
    fast_module: &Module,
    hot_module: Option<&Module>,
    tiers: &[FunctionTier],
    target: Target,
    slab: &mut CompiledSlab,
    map: &mut Vec<(u16, u32)>,
) -> Result<(), BackendError> {
    slab.clear();
    slab.reserve_hint(fast_module.funcs.len());
    map.clear();
    map.reserve(fast_module.funcs.len());
    let fast_opt = effective_opt(OptLevel::None);
    let fast_use_template = fast_opt == OptLevel::Template || (fast_opt == OptLevel::None && !full_tier());
    let speed_opt = effective_opt(OptLevel::Speed);
    let speed_use_template = speed_opt == OptLevel::Template || (speed_opt == OptLevel::None && !full_tier());
    let (warm_opt, warm_use_template) = if !full_tier() && speed_opt == OptLevel::Speed {
        (OptLevel::Template, true)
    } else {
        (speed_opt, speed_use_template)
    };
    with_local_generator(target, |generator| {
        nanorust_template::with_emitter(|emitter| {
            for (index, function) in fast_module.funcs.iter().enumerate() {
                if function.body.is_none() {
                    map.push(SLAB_NONE);
                    continue;
                }
                let tier = tiers.get(index).copied().unwrap_or(FunctionTier::Fast);
                let (src_mod, fn_opt, use_tmpl) = match (tier, hot_module) {
                    (FunctionTier::Hot, Some(hm)) => (hm, speed_opt, speed_use_template),
                    (FunctionTier::Hot, None) => (fast_module, speed_opt, speed_use_template),
                    (FunctionTier::Warm, Some(hm)) => (hm, warm_opt, warm_use_template),
                    (FunctionTier::Warm, None) => (fast_module, warm_opt, warm_use_template),
                    (FunctionTier::Fast, _) => (fast_module, fast_opt, fast_use_template),
                };
                let local_idx = generator.compile_into_slab_with_emitter(
                    emitter,
                    src_mod,
                    FuncId::new(index),
                    fn_opt,
                    use_tmpl,
                    tier == FunctionTier::Warm,
                    slab,
                )?;
                map.push((0, local_idx));
            }
            Ok(())
        })
    })
}

fn generate_slabs_auto_threads(
    fast_module: &Module,
    hot_module: Option<&Module>,
    tiers: &[FunctionTier],
    target: Target,
    threads: usize,
) -> Result<ParallelSlabs, BackendError> {
    assert!(threads >= 1);
    let count = fast_module.funcs.len();
    if threads == 1 || count <= 1 {
        let mut slab = take_worker_slab(true);
        let mut map = Vec::with_capacity(count);
        if let Err(err) = compile_all_auto_local_into_slab(fast_module, hot_module, tiers, target, &mut slab, &mut map) {
            return_worker_slab(slab, true);
            return Err(err);
        }
        return Ok((vec![slab], map));
    }
    let mut defined: Vec<(u32, u32)> = Vec::with_capacity(count);
    let mut total_weight = 0u64;
    let mut any_hot = false;
    for (index, function) in fast_module.funcs.iter().enumerate() {
        if function.body.is_none() {
            continue;
        }
        let tier = tiers.get(index).copied().unwrap_or(FunctionTier::Fast);
        let body = match (tier, hot_module) {
            (FunctionTier::Hot | FunctionTier::Warm, Some(hm)) => {
                any_hot = true;
                hm.funcs.raw[index]
                    .body
                    .as_ref()
                    .unwrap_or_else(|| function.body.as_ref().expect("body"))
            }
            (FunctionTier::Hot | FunctionTier::Warm, None) => {
                any_hot = true;
                function.body.as_ref().expect("body")
            }
            (FunctionTier::Fast, _) => function.body.as_ref().expect("body"),
        };
        let base = (body.insts.len() + body.blocks.len()).max(1) as u32;
        let weight = match tier {
            FunctionTier::Hot => base.saturating_mul(8),
            FunctionTier::Warm => base.saturating_mul(4),
            FunctionTier::Fast => base,
        };
        total_weight += u64::from(weight);
        defined.push((index as u32, weight));
    }
    if defined.is_empty() {
        return Ok((Vec::new(), vec![SLAB_NONE; count]));
    }
    let fast_small = !any_hot && (defined.len() < PARALLEL_MIN_FUNCS_FAST || total_weight < PARALLEL_MIN_WEIGHT_FAST);
    if defined.len() == 1 || total_weight < PARALLEL_MIN_WEIGHT || fast_small {
        let mut slab = take_worker_slab(true);
        let mut map = Vec::with_capacity(count);
        if let Err(err) = compile_all_auto_local_into_slab(fast_module, hot_module, tiers, target, &mut slab, &mut map) {
            return_worker_slab(slab, true);
            return Err(err);
        }
        return Ok((vec![slab], map));
    }

    defined.sort_unstable_by(|a, b| b.1.cmp(&a.1).then_with(|| a.0.cmp(&b.0)));
    let workers = threads.min(defined.len()).min(u16::MAX as usize - 1);
    let heavy_end = defined.partition_point(|&(_, weight)| weight >= HEAVY_FN_WEIGHT);
    let heavy_next = PaddedAtomic {
        value: AtomicUsize::new(0),
    };
    let tail_next = PaddedAtomic {
        value: AtomicUsize::new(heavy_end),
    };
    let func_map = DisjointSlots::<(u16, u32)>::new(count);
    let worker_slabs = DisjointSlots::<CompiledSlab>::new(workers);
    let first_err_idx = AtomicUsize::new(usize::MAX);
    let first_error: Mutex<Option<(usize, BackendError)>> = Mutex::new(None);
    let defined_slice = defined.as_slice();

    let per_worker_hint = (defined_slice.len() / workers).max(16);
    let fast_opt = effective_opt(OptLevel::None);
    let fast_use_template = fast_opt == OptLevel::Template || (fast_opt == OptLevel::None && !full_tier());
    let speed_opt = effective_opt(OptLevel::Speed);
    let speed_use_template = speed_opt == OptLevel::Template || (speed_opt == OptLevel::None && !full_tier());
    let (warm_opt, warm_use_template) = if !full_tier() && speed_opt == OptLevel::Speed {
        (OptLevel::Template, true)
    } else {
        (speed_opt, speed_use_template)
    };
    let run_worker = |worker_id: usize, keep_local: bool| {
        let mut slab = take_worker_slab(keep_local);
        slab.reserve_hint(per_worker_hint);
        with_worker_generator(target, worker_id, keep_local, |generator| {
            nanorust_template::with_emitter(|emitter| {
                let compile_range = |generator: &mut Generator,
                                     emitter: &mut nanorust_template::TemplateEmitter<'_>,
                                     slab: &mut CompiledSlab,
                                     start: usize,
                                     stop: usize| {
                    for &(index_u32, _) in &defined_slice[start..stop] {
                        let index = index_u32 as usize;
                        if index > first_err_idx.load(Ordering::Relaxed) {
                            continue;
                        }
                        let tier = tiers.get(index).copied().unwrap_or(FunctionTier::Fast);
                        let (src_mod, fn_opt, use_tmpl) = match (tier, hot_module) {
                            (FunctionTier::Hot, Some(hm)) => (hm, speed_opt, speed_use_template),
                            (FunctionTier::Hot, None) => (fast_module, speed_opt, speed_use_template),
                            (FunctionTier::Warm, Some(hm)) => (hm, warm_opt, warm_use_template),
                            (FunctionTier::Warm, None) => (fast_module, warm_opt, warm_use_template),
                            (FunctionTier::Fast, _) => (fast_module, fast_opt, fast_use_template),
                        };
                        match generator.compile_into_slab_with_emitter(
                            emitter,
                            src_mod,
                            FuncId::new(index),
                            fn_opt,
                            use_tmpl,
                            tier == FunctionTier::Warm,
                            slab,
                        ) {
                            Ok(local_idx) => func_map.write(index, (worker_id as u16, local_idx)),
                            Err(error) => {
                                first_err_idx.fetch_min(index, Ordering::Relaxed);
                                let mut slot = first_error.lock().expect("backend error lock");
                                match &*slot {
                                    Some((best, _)) if *best <= index => {}
                                    _ => *slot = Some((index, error)),
                                }
                            }
                        }
                    }
                };

                loop {
                    let pos = heavy_next.value.fetch_add(1, Ordering::Relaxed);
                    if pos >= heavy_end {
                        break;
                    }
                    compile_range(generator, emitter, &mut slab, pos, pos + 1);
                }

                loop {
                    let cur = tail_next.value.load(Ordering::Relaxed);
                    if cur >= defined_slice.len() {
                        break;
                    }
                    let rem = defined_slice.len() - cur;
                    let step = (rem / (workers * 2)).clamp(1, LOCAL_BATCH_MAX);
                    let start = tail_next.value.fetch_add(step, Ordering::Relaxed);
                    if start >= defined_slice.len() {
                        break;
                    }
                    let stop = (start + step).min(defined_slice.len());
                    compile_range(generator, emitter, &mut slab, start, stop);
                }
            });
        });
        worker_slabs.write(worker_id, slab);
    };

    worker_pool().run_scoped(workers, &run_worker);

    let slabs: Vec<CompiledSlab> = worker_slabs
        .into_vec()
        .into_iter()
        .map(|s| s.unwrap_or_else(CompiledSlab::new))
        .collect();
    if let Some((_, error)) = first_error.into_inner().expect("backend error lock") {
        for (i, slab) in slabs.into_iter().enumerate() {
            return_worker_slab(slab, i == 0);
        }
        return Err(error);
    }
    let map: Vec<(u16, u32)> = func_map.into_vec().into_iter().map(|entry| entry.unwrap_or(SLAB_NONE)).collect();
    Ok((slabs, map))
}

fn optimize_hot_functions_parallel(
    module: &Module,
    tiers: &[FunctionTier],
    threads: usize,
    verify: bool,
) -> Result<Option<Module>, BackendError> {
    let count = module.funcs.len();
    let mut work: Vec<(u32, u32, bool)> = Vec::new();
    let mut has_warm = false;
    for (idx, func) in module.funcs.iter().enumerate() {
        let Some(body) = &func.body else {
            continue;
        };
        match tiers.get(idx).copied().unwrap_or(FunctionTier::Fast) {
            FunctionTier::Hot => {
                let weight = ((body.insts.len() + body.blocks.len()).max(1) as u32).saturating_mul(4);
                work.push((idx as u32, weight, true));
            }
            FunctionTier::Warm => {
                has_warm = true;
                let weight = (body.insts.len() + body.blocks.len()).max(1) as u32;
                work.push((idx as u32, weight, false));
            }
            FunctionTier::Fast => {}
        }
    }
    if work.is_empty() {
        return Ok(None);
    }
    let bodies: Vec<Option<nanorust_ir::Body>> = if threads <= 1 || work.len() == 1 {
        let mut out: Vec<Option<nanorust_ir::Body>> = vec![None; count];
        for &(idx_u32, _, is_hot) in &work {
            let idx = idx_u32 as usize;
            let opt_body = if is_hot {
                tier::optimize_hot_function_isolated(module, tiers, idx, verify).map_err(BackendError::Verify)?
            } else {
                tier::optimize_warm_function_isolated(module, idx)
            };
            out[idx] = Some(opt_body);
        }
        out
    } else {
        work.sort_unstable_by(|a, b| b.1.cmp(&a.1).then_with(|| a.0.cmp(&b.0)));
        let workers = threads.min(work.len());
        let next = PaddedAtomic {
            value: AtomicUsize::new(0),
        };
        let slots = DisjointSlots::<nanorust_ir::Body>::new(count);
        let first_err_idx = AtomicUsize::new(usize::MAX);
        let first_error: Mutex<Option<(usize, VerifyError)>> = Mutex::new(None);
        let work_slice = work.as_slice();
        let run_worker = |_worker_id: usize, _keep_local: bool| {
            loop {
                let pos = next.value.fetch_add(1, Ordering::Relaxed);
                if pos >= work_slice.len() {
                    break;
                }
                let (idx_u32, _, is_hot) = work_slice[pos];
                let idx = idx_u32 as usize;
                if idx > first_err_idx.load(Ordering::Relaxed) {
                    continue;
                }
                if is_hot {
                    match tier::optimize_hot_function_isolated(module, tiers, idx, verify) {
                        Ok(opt_body) => slots.write(idx, opt_body),
                        Err(err) => {
                            first_err_idx.fetch_min(idx, Ordering::Relaxed);
                            let mut guard = first_error.lock().expect("hot opt error lock");
                            match &*guard {
                                Some((best, _)) if *best <= idx => {}
                                _ => *guard = Some((idx, err)),
                            }
                        }
                    }
                } else {
                    slots.write(idx, tier::optimize_warm_function_isolated(module, idx));
                }
            }
        };
        worker_pool().run_scoped(workers, &run_worker);
        if let Some((_, err)) = first_error.into_inner().expect("hot opt error lock") {
            return Err(BackendError::Verify(err));
        }
        slots.into_vec()
    };
    let hm = tier::build_hot_codegen_module(module, bodies);
    if verify && has_warm {
        for &(idx_u32, _, is_hot) in &work {
            if !is_hot {
                nanorust_ir::verify_function(&hm, FuncId::new(idx_u32 as usize)).map_err(BackendError::Verify)?;
            }
        }
    }
    Ok(Some(hm))
}

fn compile_module_auto_mode(
    module: &Module,
    target: Target,
    precompiled: &BTreeMap<String, Precompiled>,
    threads: usize,
    verify: bool,
) -> Result<Vec<u8>, BackendError> {
    assert!(threads >= 1);
    let stats = stats_enabled();
    let t0 = stats.then(Instant::now);
    if verify {
        if threads > 1 {
            nanorust_ir::verify_module_threads(module, threads).map_err(BackendError::Verify)?;
        } else {
            verify_module(module).map_err(BackendError::Verify)?;
        }
    }
    let t1 = stats.then(Instant::now);
    let tiers = classify_module_tiers(module);
    let summary = summarize_tiers(module, &tiers);
    let hot_module = if summary.hot_funcs + summary.warm_funcs > 0 {
        optimize_hot_functions_parallel(module, &tiers, threads, verify)?
    } else {
        None
    };
    let t2 = stats.then(Instant::now);
    let (mut slabs, map) = generate_slabs_auto_threads(module, hot_module.as_ref(), &tiers, target, threads)?;
    let t3 = stats.then(Instant::now);
    let code_bytes = if stats {
        slabs.iter().map(CompiledSlab::total_code_bytes).sum()
    } else {
        0
    };
    let res = write_object_core(
        module,
        target,
        CompiledSlice::Slabs {
            slabs: &mut slabs,
            map: &map,
        },
        precompiled,
        false,
        false,
        false,
        &[],
        threads,
        verify,
    );
    for (i, slab) in slabs.into_iter().enumerate() {
        return_worker_slab(slab, i == 0);
    }
    let bytes = res?;
    if let (Some(t0), Some(t1), Some(t2), Some(t3)) = (t0, t1, t2, t3) {
        let t4 = Instant::now();
        report_auto_stats(
            target,
            threads,
            summary.fast_funcs,
            summary.warm_funcs,
            summary.hot_funcs,
            code_bytes,
            (t1 - t0).as_nanos(),
            (t2 - t1).as_nanos(),
            (t3 - t2).as_nanos(),
            (t4 - t3).as_nanos(),
        );
    }
    Ok(bytes)
}

pub fn compile_module_auto(module: &Module, target: Target) -> Result<Vec<u8>, BackendError> {
    with_kernel_bodies(module, |module| compile_module_auto_mode(module, target, &BTreeMap::new(), 1, true))
}

pub fn compile_module_auto_threads(
    module: &Module,
    target: Target,
    precompiled: &BTreeMap<String, Precompiled>,
    threads: usize,
) -> Result<Vec<u8>, BackendError> {
    with_kernel_bodies(module, |module| {
        compile_module_auto_mode(module, target, precompiled, threads, true)
    })
}

pub fn compile_verified_module_auto_threads(
    module: &Module,
    target: Target,
    precompiled: &BTreeMap<String, Precompiled>,
    threads: usize,
) -> Result<Vec<u8>, BackendError> {
    with_kernel_bodies(module, |module| {
        compile_module_auto_mode(module, target, precompiled, threads, false)
    })
}

pub fn compile_module_auto_in_place(
    module: &mut Module,
    target: Target,
    precompiled: &BTreeMap<String, Precompiled>,
    verify: bool,
    threads: usize,
) -> Result<Vec<u8>, BackendError> {
    prepare_kernel_bodies(module);
    compile_module_auto_mode(module, target, precompiled, threads, verify)
}

pub fn generate_functions_auto_threads(
    module: &Module,
    target: Target,
    threads: usize,
) -> Result<Vec<Option<CompiledFunction>>, BackendError> {
    assert!(threads >= 1);
    let tiers = classify_module_tiers(module);
    let summary = summarize_tiers(module, &tiers);
    let hot_module = if summary.hot_funcs + summary.warm_funcs > 0 {
        optimize_hot_functions_parallel(module, &tiers, threads, false)?
    } else {
        None
    };
    let count = module.funcs.len();
    if threads <= 1 || count <= 1 {
        let mut compiled: Vec<Option<CompiledFunction>> = Vec::with_capacity(count);
        return with_local_generator(target, |generator| {
            for (index, function) in module.funcs.iter().enumerate() {
                if function.body.is_none() {
                    compiled.push(None);
                    continue;
                }
                let tier = tiers[index];
                let (src_mod, fn_opt) = match (tier, hot_module.as_ref()) {
                    (FunctionTier::Hot | FunctionTier::Warm, Some(hm)) => (hm, OptLevel::Speed),
                    (FunctionTier::Hot | FunctionTier::Warm, None) => (module, OptLevel::Speed),
                    (FunctionTier::Fast, _) => (module, OptLevel::None),
                };
                let code = generator.compile_function_auto(src_mod, FuncId::new(index), fn_opt, tier == FunctionTier::Warm)?;
                check_code(&function.name, &code)?;
                compiled.push(Some(code));
            }
            Ok(compiled)
        });
    }
    let mut defined: Vec<(u32, u32)> = Vec::with_capacity(count);
    for (index, function) in module.funcs.iter().enumerate() {
        if let Some(body) = &function.body {
            let tier = tiers[index];
            let base = (body.insts.len() + body.blocks.len()).max(1) as u32;
            let weight = match tier {
                FunctionTier::Hot => base.saturating_mul(8),
                FunctionTier::Warm => base.saturating_mul(4),
                FunctionTier::Fast => base,
            };
            defined.push((index as u32, weight));
        }
    }
    if defined.is_empty() {
        return Ok(vec![None; count]);
    }
    defined.sort_unstable_by(|a, b| b.1.cmp(&a.1).then_with(|| a.0.cmp(&b.0)));
    let workers = threads.min(defined.len());
    let next = PaddedAtomic {
        value: AtomicUsize::new(0),
    };
    let slots = DisjointSlots::<CompiledFunction>::new(count);
    let first_err_idx = AtomicUsize::new(usize::MAX);
    let first_error: Mutex<Option<(usize, BackendError)>> = Mutex::new(None);
    let defined_slice = defined.as_slice();
    let hm_ref = hot_module.as_ref();
    let run_worker = |worker_id: usize, keep_local: bool| {
        with_worker_generator(target, worker_id, keep_local, |generator| {
            loop {
                let pos = next.value.fetch_add(1, Ordering::Relaxed);
                if pos >= defined_slice.len() {
                    break;
                }
                let index = defined_slice[pos].0 as usize;
                if index > first_err_idx.load(Ordering::Relaxed) {
                    continue;
                }
                let tier = tiers[index];
                let (src_mod, fn_opt) = match (tier, hm_ref) {
                    (FunctionTier::Hot | FunctionTier::Warm, Some(hm)) => (hm, OptLevel::Speed),
                    (FunctionTier::Hot | FunctionTier::Warm, None) => (module, OptLevel::Speed),
                    (FunctionTier::Fast, _) => (module, OptLevel::None),
                };
                match generator
                    .compile_function_auto(src_mod, FuncId::new(index), fn_opt, tier == FunctionTier::Warm)
                    .and_then(|code| {
                        check_code(&module.funcs.raw[index].name, &code)?;
                        Ok(code)
                    }) {
                    Ok(code) => slots.write(index, code),
                    Err(error) => {
                        first_err_idx.fetch_min(index, Ordering::Relaxed);
                        let mut slot = first_error.lock().expect("backend error lock");
                        match &*slot {
                            Some((best, _)) if *best <= index => {}
                            _ => *slot = Some((index, error)),
                        }
                    }
                }
            }
        });
    };
    worker_pool().run_scoped(workers, &run_worker);
    if let Some((_, error)) = first_error.into_inner().expect("backend error lock") {
        return Err(error);
    }
    Ok(slots.into_vec())
}

fn custom_section_is_zero_fill(target: Target, name: &str) -> bool {
    match target.format() {
        nanorust_object::Format::MachO => {
            if name.contains(',') {
                let mut parts = name.split(',');
                let _seg = parts.next();
                let sec = parts.next().unwrap_or("").trim();
                let mut explicit: Option<bool> = None;
                for part in parts {
                    match part.trim() {
                        "zerofill" | "thread_local_zerofill" => explicit = Some(true),
                        "regular"
                        | "cstring_literals"
                        | "4byte_literals"
                        | "8byte_literals"
                        | "literal_pointers"
                        | "mod_init_funcs"
                        | "mod_term_funcs"
                        | "coalesced"
                        | "interposing"
                        | "16byte_literals"
                        | "thread_local_regular"
                        | "thread_local_variables" => explicit = Some(false),
                        _ => {}
                    }
                }
                explicit.unwrap_or(matches!(sec, "__bss" | "__common" | "__thread_bss"))
            } else {
                false
            }
        }
        nanorust_object::Format::Elf => name == ".bss" || name.starts_with(".bss.") || name == ".tbss" || name.starts_with(".tbss."),
    }
}

fn binding(linkage: Linkage) -> Binding {
    match linkage {
        Linkage::Import | Linkage::Export => Binding::Global,
        Linkage::Local => Binding::Local,
        Linkage::Weak => Binding::Weak,
    }
}

fn precompiled_definition_linkage(linkage: Linkage) -> Linkage {
    if linkage == Linkage::Import { Linkage::Export } else { linkage }
}

fn visibility(visibility: Visibility) -> nanorust_object::Visibility {
    match visibility {
        Visibility::Default => nanorust_object::Visibility::Default,
        Visibility::Hidden => nanorust_object::Visibility::Hidden,
        Visibility::Protected => nanorust_object::Visibility::Protected,
    }
}

static ARM_DARWIN_O0_REFUSE: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

pub fn arm_darwin_o0_refuse(armed: bool) {
    ARM_DARWIN_O0_REFUSE.store(armed, std::sync::atomic::Ordering::Relaxed);
}

pub fn compile_module_precompiled(
    module: &Module,
    target: Target,
    opt: OptLevel,
    precompiled: &BTreeMap<String, Precompiled>,
) -> Result<Vec<u8>, BackendError> {
    with_kernel_bodies(module, |module| {
        compile_module_precompiled_mode(module, target, opt, precompiled, true)
    })
}

fn compile_module_precompiled_mode(
    module: &Module,
    target: Target,
    opt: OptLevel,
    precompiled: &BTreeMap<String, Precompiled>,
    verify: bool,
) -> Result<Vec<u8>, BackendError> {
    if auto_tier() && matches!(opt, OptLevel::None | OptLevel::Template | OptLevel::Speed) {
        return compile_module_auto_mode(module, target, precompiled, 1, verify);
    }
    let opt = effective_opt(opt);
    if target == Target::Aarch64Darwin && opt == OptLevel::None && ARM_DARWIN_O0_REFUSE.load(std::sync::atomic::Ordering::Relaxed) {
        return Err(BackendError::Unsupported {
            symbol: String::new(),
            what: "aarch64 darwin opt=none disabled".to_string(),
        });
    }
    let stats = stats_enabled();
    let t0 = stats.then(Instant::now);
    if verify {
        verify_module(module).map_err(BackendError::Verify)?;
    }
    let t1 = stats.then(Instant::now);
    let optimized;
    let module = if opt.is_optimized() {
        let mut copy = module.clone();
        run_optimizer_single(&mut copy, opt);
        verify_module(&copy).map_err(BackendError::Verify)?;
        optimized = copy;
        &optimized
    } else {
        module
    };
    let t2 = stats.then(Instant::now);
    let mut slab = take_worker_slab(true);
    let mut map = LOCAL_SLAB_MAP
        .try_with(|cell| cell.try_borrow_mut().ok().map(|mut m| std::mem::take(&mut *m)))
        .ok()
        .flatten()
        .unwrap_or_default();
    let compile_res = compile_all_local_into_slab(module, target, opt, &mut slab, &mut map);
    let t3 = stats.then(Instant::now);
    let (funcs, code_bytes) = if stats && compile_res.is_ok() {
        (slab.funcs.len(), slab.total_code_bytes())
    } else {
        (0, 0)
    };
    let extra = size_marker_extra(target, opt);
    let bytes = match compile_res {
        Ok(()) => {
            let mut slabs = [slab];
            let res = write_object_core(
                module,
                target,
                CompiledSlice::Slabs {
                    slabs: &mut slabs,
                    map: &map,
                },
                precompiled,
                false,
                opt.is_optimized(),
                opt != OptLevel::None,
                extra,
                1,
                verify,
            );
            let [slab] = slabs;
            return_worker_slab(slab, true);
            let _ = LOCAL_SLAB_MAP.try_with(|cell| {
                if let Ok(mut slot) = cell.try_borrow_mut() {
                    map.clear();
                    *slot = map;
                }
            });
            res?
        }
        Err(err) => {
            return_worker_slab(slab, true);
            let _ = LOCAL_SLAB_MAP.try_with(|cell| {
                if let Ok(mut slot) = cell.try_borrow_mut() {
                    map.clear();
                    *slot = map;
                }
            });
            return Err(err);
        }
    };
    if let (Some(t0), Some(t1), Some(t2), Some(t3)) = (t0, t1, t2, t3) {
        let t4 = Instant::now();
        report_stats(
            target,
            opt,
            1,
            funcs,
            code_bytes,
            (t1 - t0).as_nanos(),
            (t2 - t1).as_nanos(),
            (t3 - t2).as_nanos(),
            (t4 - t3).as_nanos(),
        );
    }
    Ok(bytes)
}

fn compile_all_local_into_slab(
    module: &Module,
    target: Target,
    opt: OptLevel,
    slab: &mut CompiledSlab,
    map: &mut Vec<(u16, u32)>,
) -> Result<(), BackendError> {
    slab.clear();
    slab.reserve_hint(module.funcs.len());
    map.clear();
    map.reserve(module.funcs.len());
    let eff_opt = effective_opt(opt);
    let use_tmpl = eff_opt == OptLevel::Template || (eff_opt == OptLevel::None && !full_tier());
    with_local_generator(target, |generator| {
        nanorust_template::with_emitter(|emitter| {
            for (index, function) in module.funcs.iter().enumerate() {
                if function.body.is_none() {
                    map.push(SLAB_NONE);
                    continue;
                }
                let local_idx =
                    generator.compile_into_slab_with_emitter(emitter, module, FuncId::new(index), eff_opt, use_tmpl, false, slab)?;
                map.push((0, local_idx));
            }
            Ok(())
        })
    })
}

type ParallelSlabs = (Vec<CompiledSlab>, Vec<(u16, u32)>);

fn generate_slabs_threads(module: &Module, target: Target, opt: OptLevel, threads: usize) -> Result<ParallelSlabs, BackendError> {
    assert!(threads >= 1);
    let count = module.funcs.len();
    if threads == 1 || count <= 1 {
        let mut slab = take_worker_slab(true);
        let mut map = Vec::with_capacity(count);
        if let Err(err) = compile_all_local_into_slab(module, target, opt, &mut slab, &mut map) {
            return_worker_slab(slab, true);
            return Err(err);
        }
        return Ok((vec![slab], map));
    }
    let mut defined: Vec<(u32, u32)> = Vec::with_capacity(count);
    let mut total_weight = 0u64;
    for (index, function) in module.funcs.iter().enumerate() {
        if let Some(body) = &function.body {
            let weight = (body.insts.len() + body.blocks.len()).max(1) as u32;
            total_weight += u64::from(weight);
            defined.push((index as u32, weight));
        }
    }
    if defined.is_empty() {
        return Ok((Vec::new(), vec![SLAB_NONE; count]));
    }
    let planted_order = threads > 1 && defined.len() >= 2 && nanorust_sim_core::armed(nanorust_sim_core::Canary::BackendParallelOrder);
    let planted_skip = threads > 1 && defined.len() >= 2 && nanorust_sim_core::armed(nanorust_sim_core::Canary::BackendShardStealSkip);
    let fast_small = !opt.is_optimized() && (defined.len() < PARALLEL_MIN_FUNCS_FAST || total_weight < PARALLEL_MIN_WEIGHT_FAST);
    if threads == 1 || defined.len() == 1 || ((total_weight < PARALLEL_MIN_WEIGHT || fast_small) && !planted_order && !planted_skip) {
        let mut slab = take_worker_slab(true);
        let mut map = Vec::with_capacity(count);
        if let Err(err) = compile_all_local_into_slab(module, target, opt, &mut slab, &mut map) {
            return_worker_slab(slab, true);
            return Err(err);
        }
        return Ok((vec![slab], map));
    }

    defined.sort_unstable_by(|a, b| b.1.cmp(&a.1).then_with(|| a.0.cmp(&b.0)));
    let workers = threads.min(defined.len()).min(u16::MAX as usize - 1);
    let heavy_end = defined.partition_point(|&(_, weight)| weight >= HEAVY_FN_WEIGHT);
    let heavy_next = PaddedAtomic {
        value: AtomicUsize::new(0),
    };
    let tail_next = PaddedAtomic {
        value: AtomicUsize::new(heavy_end),
    };
    let func_map = DisjointSlots::<(u16, u32)>::new(count);
    let worker_slabs = DisjointSlots::<CompiledSlab>::new(workers);
    let first_err_idx = AtomicUsize::new(usize::MAX);
    let first_error: Mutex<Option<(usize, BackendError)>> = Mutex::new(None);
    let defined_slice = defined.as_slice();

    let eff_opt = effective_opt(opt);
    let use_tmpl = eff_opt == OptLevel::Template || (eff_opt == OptLevel::None && !full_tier());
    let per_worker_hint = (defined_slice.len() / workers).max(16);
    let run_worker = |worker_id: usize, keep_local: bool| {
        let mut slab = take_worker_slab(keep_local);
        slab.reserve_hint(per_worker_hint);
        with_worker_generator(target, worker_id, keep_local, |generator| {
            nanorust_template::with_emitter(|emitter| {
                let compile_range = |generator: &mut Generator,
                                     emitter: &mut nanorust_template::TemplateEmitter<'_>,
                                     slab: &mut CompiledSlab,
                                     start: usize,
                                     stop: usize| {
                    for &(index_u32, _) in &defined_slice[start..stop] {
                        let index = index_u32 as usize;
                        if index > first_err_idx.load(Ordering::Relaxed) {
                            continue;
                        }
                        match generator.compile_into_slab_with_emitter(emitter, module, FuncId::new(index), eff_opt, use_tmpl, false, slab)
                        {
                            Ok(local_idx) => func_map.write(index, (worker_id as u16, local_idx)),
                            Err(error) => {
                                first_err_idx.fetch_min(index, Ordering::Relaxed);
                                let mut slot = first_error.lock().expect("backend error lock");
                                match &*slot {
                                    Some((best, _)) if *best <= index => {}
                                    _ => *slot = Some((index, error)),
                                }
                            }
                        }
                    }
                };

                loop {
                    let pos = heavy_next.value.fetch_add(1, Ordering::Relaxed);
                    if pos >= heavy_end {
                        break;
                    }
                    compile_range(generator, emitter, &mut slab, pos, pos + 1);
                }

                loop {
                    let cur = tail_next.value.load(Ordering::Relaxed);
                    if cur >= defined_slice.len() {
                        break;
                    }
                    let rem = defined_slice.len() - cur;
                    let step = (rem / (workers * 2)).clamp(1, LOCAL_BATCH_MAX);
                    let start = tail_next.value.fetch_add(step, Ordering::Relaxed);
                    if start >= defined_slice.len() {
                        break;
                    }
                    let stop = (start + step).min(defined_slice.len());
                    compile_range(generator, emitter, &mut slab, start, stop);
                }
            });
        });
        worker_slabs.write(worker_id, slab);
    };

    worker_pool().run_scoped(workers, &run_worker);

    let mut slabs: Vec<CompiledSlab> = worker_slabs
        .into_vec()
        .into_iter()
        .map(|s| s.unwrap_or_else(CompiledSlab::new))
        .collect();
    if let Some((_, error)) = first_error.into_inner().expect("backend error lock") {
        for (i, slab) in slabs.into_iter().enumerate() {
            return_worker_slab(slab, i == 0);
        }
        return Err(error);
    }
    let mut map: Vec<(u16, u32)> = func_map.into_vec().into_iter().map(|entry| entry.unwrap_or(SLAB_NONE)).collect();
    if planted_order {
        let a = defined[0].0 as usize;
        let b = defined[1].0 as usize;
        map.swap(a, b);
    }
    if planted_skip {
        let victim = defined[defined.len() - 1].0 as usize;
        let (sid, fidx) = map[victim];
        if sid != u16::MAX {
            let sf = slabs[sid as usize].funcs[fidx as usize];
            if sf.code_len > 0 {
                let cold = module.funcs.raw[victim].cold;
                if sf.owned_code != OWNED_NONE {
                    let buf = &mut slabs[sid as usize].owned_codes[sf.owned_code as usize];
                    buf[0] ^= 0xff;
                    let h = icf_func_code_prefix_hash(sf.align, cold, buf);
                    slabs[sid as usize].funcs[fidx as usize].code_hash = h;
                } else {
                    let start = sf.code_start as usize;
                    let end = start + sf.code_len as usize;
                    slabs[sid as usize].code[start] ^= 0xff;
                    let h = icf_func_code_prefix_hash(sf.align, cold, &slabs[sid as usize].code[start..end]);
                    slabs[sid as usize].funcs[fidx as usize].code_hash = h;
                }
            }
        }
    }
    Ok((slabs, map))
}

fn compile_all_local(module: &Module, target: Target, opt: OptLevel) -> Result<Vec<Option<CompiledFunction>>, BackendError> {
    let mut compiled: Vec<Option<CompiledFunction>> = Vec::with_capacity(module.funcs.len());
    with_local_generator(target, |generator| {
        for (index, function) in module.funcs.iter().enumerate() {
            if function.body.is_none() {
                compiled.push(None);
                continue;
            }
            let code = generator.compile_function(module, FuncId::new(index), opt)?;
            check_code(&function.name, &code)?;
            compiled.push(Some(code));
        }
        Ok(compiled)
    })
}

pub fn write_ir_object(target: Target, section_name: &str, payload: &[u8]) -> Result<Vec<u8>, BackendError> {
    let mut object = Object::new(target);
    let section = object.add_section(section_name, SectionKind::Unallocated, 1);
    object.append(section, payload, 1);
    object.into_bytes().map_err(BackendError::Object)
}

pub fn compile_module_threads(
    module: &Module,
    target: Target,
    opt: OptLevel,
    precompiled: &BTreeMap<String, Precompiled>,
    threads: usize,
) -> Result<Vec<u8>, BackendError> {
    with_kernel_bodies(module, |module| {
        compile_module_threads_mode(module, target, opt, precompiled, threads, true)
    })
}

pub fn compile_verified_module_threads(
    module: &Module,
    target: Target,
    opt: OptLevel,
    precompiled: &BTreeMap<String, Precompiled>,
    threads: usize,
) -> Result<Vec<u8>, BackendError> {
    with_kernel_bodies(module, |module| {
        compile_module_threads_mode(module, target, opt, precompiled, threads, false)
    })
}

fn compile_module_threads_mode(
    module: &Module,
    target: Target,
    opt: OptLevel,
    precompiled: &BTreeMap<String, Precompiled>,
    threads: usize,
    verify: bool,
) -> Result<Vec<u8>, BackendError> {
    assert!(threads >= 1);
    if auto_tier() && matches!(opt, OptLevel::None | OptLevel::Template | OptLevel::Speed) {
        return compile_module_auto_mode(module, target, precompiled, threads, verify);
    }
    let opt = effective_opt(opt);
    if threads == 1 {
        return compile_module_precompiled_mode(module, target, opt, precompiled, verify);
    }
    let stats = stats_enabled();
    let t0 = stats.then(Instant::now);
    let optimized;
    let target_module = if opt.is_optimized() {
        let mut owned = module.clone();
        optimize_module_threads(&mut owned, opt, threads)?;
        optimized = owned;
        &optimized
    } else {
        if verify {
            nanorust_ir::verify_module_threads(module, threads).map_err(BackendError::Verify)?;
        }
        module
    };
    let t1 = stats.then(Instant::now);
    let (mut slabs, map) = generate_slabs_threads(target_module, target, opt, threads)?;
    let t2 = stats.then(Instant::now);
    let (funcs, code_bytes) = if stats {
        slabs
            .iter()
            .fold((0usize, 0usize), |(n, b), s| (n + s.funcs.len(), b + s.total_code_bytes()))
    } else {
        (0, 0)
    };
    let extra = size_marker_extra(target, opt);
    let res = write_object_core(
        target_module,
        target,
        CompiledSlice::Slabs {
            slabs: &mut slabs,
            map: &map,
        },
        precompiled,
        false,
        opt.is_optimized(),
        opt != OptLevel::None,
        extra,
        threads,
        verify,
    );
    for (i, slab) in slabs.into_iter().enumerate() {
        return_worker_slab(slab, i == 0);
    }
    let bytes = res?;
    if let (Some(t0), Some(t1), Some(t2)) = (t0, t1, t2) {
        let t3 = Instant::now();
        let (verify_ns, opt_ns) = if opt.is_optimized() {
            (0, (t1 - t0).as_nanos())
        } else {
            ((t1 - t0).as_nanos(), 0)
        };
        report_stats(
            target,
            opt,
            threads,
            funcs,
            code_bytes,
            verify_ns,
            opt_ns,
            (t2 - t1).as_nanos(),
            (t3 - t2).as_nanos(),
        );
    }
    Ok(bytes)
}

pub fn optimize_module_threads(module: &mut Module, opt: OptLevel, threads: usize) -> Result<(), BackendError> {
    optimize_module_marked(module, opt, threads, &mut || {})
}

pub fn size_marker_extra(target: Target, opt: OptLevel) -> &'static [(&'static str, &'static [u8])] {
    if opt.is_size() && target.format() == nanorust_object::Format::Elf {
        &[(OPT_SIZE_SECTION, &[])]
    } else {
        &[]
    }
}

fn opt_profile(opt: OptLevel) -> Option<nanorust_opt::OptProfile> {
    match opt {
        OptLevel::None | OptLevel::Template => None,
        OptLevel::Speed => Some(nanorust_opt::OptProfile::Speed),
        OptLevel::Size => Some(nanorust_opt::OptProfile::Size),
        OptLevel::SizeMin => Some(nanorust_opt::OptProfile::SizeMin),
    }
}

fn run_optimizer_single(module: &mut Module, opt: OptLevel) {
    if let Some(profile) = opt_profile(opt) {
        nanorust_opt::optimize_with_profile(module, profile);
    }
}

fn run_optimizer_threads_marked(module: &mut Module, opt: OptLevel, threads: usize, after_inline: &mut dyn FnMut()) {
    if let Some(profile) = opt_profile(opt) {
        nanorust_opt::optimize_threads_marked_with_profile(module, threads, profile, after_inline);
    }
}

pub fn optimize_module_marked(
    module: &mut Module,
    opt: OptLevel,
    threads: usize,
    after_inline: &mut dyn FnMut(),
) -> Result<(), BackendError> {
    let opt = effective_opt(opt);
    nanorust_ir::verify_module_threads(module, threads).map_err(BackendError::Verify)?;
    if opt.is_optimized() {
        let plan = dedup::dedup_before_opt(module);
        run_optimizer_threads_marked(module, opt, threads, after_inline);
        dedup::restore_after_opt(module, plan);
        nanorust_ir::verify_module_threads(module, threads).map_err(BackendError::Verify)?;
    }
    Ok(())
}

pub fn optimize_module_unchecked(module: &mut Module, opt: OptLevel, threads: usize, after_inline: &mut dyn FnMut()) {
    let opt = effective_opt(opt);
    if opt.is_optimized() {
        let plan = dedup::dedup_before_opt(module);
        run_optimizer_threads_marked(module, opt, threads, after_inline);
        dedup::restore_after_opt(module, plan);
    }
}

pub fn compile_module_in_place(
    module: &mut Module,
    target: Target,
    opt: OptLevel,
    precompiled: &BTreeMap<String, Precompiled>,
    verify: bool,
    threads: usize,
) -> Result<Vec<u8>, BackendError> {
    prepare_kernel_bodies(module);
    assert!(threads >= 1);
    if auto_tier() && matches!(opt, OptLevel::None | OptLevel::Template | OptLevel::Speed) {
        return compile_module_auto_mode(module, target, precompiled, threads, verify);
    }
    let opt = effective_opt(opt);
    let stats = stats_enabled();
    let t0 = stats.then(Instant::now);
    if verify {
        nanorust_ir::verify_module_threads(module, threads).map_err(BackendError::Verify)?;
    }
    let t1 = stats.then(Instant::now);
    if opt.is_optimized() {
        let plan = dedup::dedup_before_opt(module);
        run_optimizer_threads_marked(module, opt, threads, &mut || {});
        dedup::restore_after_opt(module, plan);
        if verify {
            nanorust_ir::verify_module_threads(module, threads).map_err(BackendError::Verify)?;
        }
    }
    let t2 = stats.then(Instant::now);
    let (mut slabs, map) = generate_slabs_threads(module, target, opt, threads)?;
    let t3 = stats.then(Instant::now);
    let (funcs, code_bytes) = if stats {
        slabs
            .iter()
            .fold((0usize, 0usize), |(n, b), s| (n + s.funcs.len(), b + s.total_code_bytes()))
    } else {
        (0, 0)
    };
    let extra = size_marker_extra(target, opt);
    let res = write_object_core(
        module,
        target,
        CompiledSlice::Slabs {
            slabs: &mut slabs,
            map: &map,
        },
        precompiled,
        false,
        opt.is_optimized(),
        opt != OptLevel::None,
        extra,
        threads,
        true,
    );
    for (i, slab) in slabs.into_iter().enumerate() {
        return_worker_slab(slab, i == 0);
    }
    let bytes = res?;
    if let (Some(t0), Some(t1), Some(t2), Some(t3)) = (t0, t1, t2, t3) {
        let t4 = Instant::now();
        report_stats(
            target,
            opt,
            threads,
            funcs,
            code_bytes,
            (t1 - t0).as_nanos(),
            (t2 - t1).as_nanos(),
            (t3 - t2).as_nanos(),
            (t4 - t3).as_nanos(),
        );
    }
    Ok(bytes)
}

pub fn generate_module_threads(
    module: &Module,
    target: Target,
    opt: OptLevel,
    precompiled: &BTreeMap<String, Precompiled>,
    threads: usize,
) -> Result<Vec<u8>, BackendError> {
    with_kernel_bodies(module, |module| {
        generate_module_threads_prepared(module, target, opt, precompiled, threads)
    })
}

fn generate_module_threads_prepared(
    module: &Module,
    target: Target,
    opt: OptLevel,
    precompiled: &BTreeMap<String, Precompiled>,
    threads: usize,
) -> Result<Vec<u8>, BackendError> {
    let opt = effective_opt(opt);
    let (mut slabs, map) = generate_slabs_threads(module, target, opt, threads)?;
    let res = write_object_core(
        module,
        target,
        CompiledSlice::Slabs {
            slabs: &mut slabs,
            map: &map,
        },
        precompiled,
        false,
        opt.is_optimized(),
        opt != OptLevel::None,
        &[],
        threads,
        true,
    );
    for (i, slab) in slabs.into_iter().enumerate() {
        return_worker_slab(slab, i == 0);
    }
    res
}

#[repr(align(128))]
struct PaddedAtomic {
    value: AtomicUsize,
}

struct DisjointSlots<T> {
    cells: Vec<UnsafeCell<Option<T>>>,
}

unsafe impl<T: Send> Sync for DisjointSlots<T> {}

impl<T> DisjointSlots<T> {
    fn new(len: usize) -> DisjointSlots<T> {
        let mut cells = Vec::with_capacity(len);
        for _ in 0..len {
            cells.push(UnsafeCell::new(None));
        }
        DisjointSlots { cells }
    }

    #[inline]
    fn write(&self, index: usize, value: T) {
        unsafe {
            *self.cells[index].get() = Some(value);
        }
    }

    fn into_vec(self) -> Vec<Option<T>> {
        self.cells.into_iter().map(UnsafeCell::into_inner).collect()
    }
}

pub fn generate_functions_threads(
    module: &Module,
    target: Target,
    opt: OptLevel,
    threads: usize,
) -> Result<Vec<Option<CompiledFunction>>, BackendError> {
    assert!(threads >= 1);
    if auto_tier() && matches!(opt, OptLevel::None | OptLevel::Template | OptLevel::Speed) {
        return generate_functions_auto_threads(module, target, threads);
    }
    let count = module.funcs.len();
    if threads == 1 || count <= 1 {
        return compile_all_local(module, target, opt);
    }
    let mut defined: Vec<(u32, u32)> = Vec::with_capacity(count);
    let mut total_weight = 0u64;
    for (index, function) in module.funcs.iter().enumerate() {
        if let Some(body) = &function.body {
            let weight = (body.insts.len() + body.blocks.len()).max(1) as u32;
            total_weight += u64::from(weight);
            defined.push((index as u32, weight));
        }
    }
    if defined.is_empty() {
        return Ok(vec![None; count]);
    }
    let planted_order = threads > 1 && defined.len() >= 2 && nanorust_sim_core::armed(nanorust_sim_core::Canary::BackendParallelOrder);
    let planted_skip = threads > 1 && defined.len() >= 2 && nanorust_sim_core::armed(nanorust_sim_core::Canary::BackendShardStealSkip);
    if threads == 1 || defined.len() == 1 || (total_weight < PARALLEL_MIN_WEIGHT && !planted_order && !planted_skip) {
        return compile_all_local(module, target, opt);
    }

    defined.sort_unstable_by(|a, b| b.1.cmp(&a.1).then_with(|| a.0.cmp(&b.0)));
    let workers = threads.min(defined.len());
    let heavy_end = defined.partition_point(|&(_, weight)| weight >= HEAVY_FN_WEIGHT);
    let heavy_next = PaddedAtomic {
        value: AtomicUsize::new(0),
    };
    let tail_next = PaddedAtomic {
        value: AtomicUsize::new(heavy_end),
    };
    let slots = DisjointSlots::<CompiledFunction>::new(count);
    let first_err_idx = AtomicUsize::new(usize::MAX);
    let first_error: Mutex<Option<(usize, BackendError)>> = Mutex::new(None);
    let defined_slice = defined.as_slice();

    let run_worker = |worker_id: usize, keep_local: bool| {
        with_worker_generator(target, worker_id, keep_local, |generator| {
            let compile_range = |generator: &mut Generator, start: usize, stop: usize| {
                for &(index_u32, _) in &defined_slice[start..stop] {
                    let index = index_u32 as usize;
                    if index > first_err_idx.load(Ordering::Relaxed) {
                        continue;
                    }
                    match generator.compile_function(module, FuncId::new(index), opt).and_then(|code| {
                        check_code(&module.funcs[FuncId::new(index)].name, &code)?;
                        Ok(code)
                    }) {
                        Ok(code) => slots.write(index, code),
                        Err(error) => {
                            first_err_idx.fetch_min(index, Ordering::Relaxed);
                            let mut slot = first_error.lock().expect("backend error lock");
                            match &*slot {
                                Some((best, _)) if *best <= index => {}
                                _ => *slot = Some((index, error)),
                            }
                        }
                    }
                }
            };

            loop {
                let pos = heavy_next.value.fetch_add(1, Ordering::Relaxed);
                if pos >= heavy_end {
                    break;
                }
                compile_range(generator, pos, pos + 1);
            }

            loop {
                let cur = tail_next.value.load(Ordering::Relaxed);
                if cur >= defined_slice.len() {
                    break;
                }
                let rem = defined_slice.len() - cur;
                let step = (rem / (workers * 2)).clamp(1, LOCAL_BATCH_MAX);
                let start = tail_next.value.fetch_add(step, Ordering::Relaxed);
                if start >= defined_slice.len() {
                    break;
                }
                let stop = (start + step).min(defined_slice.len());
                compile_range(generator, start, stop);
            }
        });
    };

    worker_pool().run_scoped(workers, &run_worker);

    if let Some((_, error)) = first_error.into_inner().expect("backend error lock") {
        return Err(error);
    }
    let mut compiled = slots.into_vec();
    if planted_order {
        let a = defined[0].0 as usize;
        let b = defined[1].0 as usize;
        compiled.swap(a, b);
    }
    if planted_skip {
        let victim = defined[defined.len() - 1].0 as usize;
        if let Some(code) = compiled[victim].as_mut()
            && !code.code.is_empty()
        {
            code.code[0] ^= 0xff;
        }
    }
    Ok(compiled)
}

fn check_code(symbol: &str, code: &CompiledFunction) -> Result<(), BackendError> {
    if !code.align.is_power_of_two() || code.align > FUNCTION_ALIGN_BYTES_MAX {
        return Err(BackendError::BadCode {
            symbol: symbol.to_string(),
            what: format!("alignment {}", code.align),
        });
    }
    for reloc in &code.relocs {
        if reloc.offset >= code.code.len() as u64 {
            return Err(BackendError::BadCode {
                symbol: symbol.to_string(),
                what: format!("relocation at {}", reloc.offset),
            });
        }
    }
    Ok(())
}

pub fn compile_module_with(
    module: &Module,
    target: Target,
    opt: OptLevel,
    generator: &mut dyn CodeGenerator,
) -> Result<Vec<u8>, BackendError> {
    with_kernel_bodies(module, |module| {
        compile_module_inner(module, target, opt, generator, &BTreeMap::new())
    })
}

fn compile_module_inner(
    module: &Module,
    target: Target,
    opt: OptLevel,
    generator: &mut dyn CodeGenerator,
    precompiled: &BTreeMap<String, Precompiled>,
) -> Result<Vec<u8>, BackendError> {
    let opt = effective_opt(opt);
    verify_module(module).map_err(BackendError::Verify)?;
    let optimized;
    let module = if opt.is_optimized() {
        let mut copy = module.clone();
        run_optimizer_single(&mut copy, opt);
        verify_module(&copy).map_err(BackendError::Verify)?;
        optimized = copy;
        &optimized
    } else {
        module
    };
    let mut compiled: Vec<Option<CompiledFunction>> = Vec::with_capacity(module.funcs.len());
    for (index, function) in module.funcs.iter().enumerate() {
        if function.body.is_none() {
            compiled.push(None);
            continue;
        }
        let code = generator.compile_function(module, FuncId::new(index), opt)?;
        check_code(&function.name, &code)?;
        compiled.push(Some(code));
    }
    let extra = size_marker_extra(target, opt);
    write_object_owned_for_opt(module, target, compiled, precompiled, false, opt, extra)
}

pub fn write_object(module: &Module, target: Target, compiled: &[Option<CompiledFunction>]) -> Result<Vec<u8>, BackendError> {
    write_object_with(module, target, compiled, &BTreeMap::new())
}

pub fn write_object_with(
    module: &Module,
    target: Target,
    compiled: &[Option<CompiledFunction>],
    precompiled: &BTreeMap<String, Precompiled>,
) -> Result<Vec<u8>, BackendError> {
    write_object_sections(module, target, compiled, precompiled, false)
}

fn resolve(
    object: &mut Object,
    module: &Module,
    func_symbols: &mut [Option<SymbolId>],
    data_symbols: &mut [Option<SymbolId>],
    target: SymbolRef,
) -> SymbolId {
    match target {
        SymbolRef::Func(func) => {
            *func_symbols[func.index()].get_or_insert_with(|| object.import(&module.funcs[func].name, SymbolKind::Func))
        }
        SymbolRef::Data(data) => {
            let declared = &module.datas[data];
            let kind = if declared.tls { SymbolKind::Tls } else { SymbolKind::Data };
            *data_symbols[data.index()].get_or_insert_with(|| object.import(&declared.name, kind))
        }
    }
}

struct Sections<'a> {
    merged: bool,
    text: Option<SectionId>,
    rodata: Option<SectionId>,
    data: Option<SectionId>,
    data_rel_ro: Option<SectionId>,
    bss: Option<SectionId>,
    tdata: Option<SectionId>,
    tbss: Option<SectionId>,
    except_table: Option<SectionId>,
    shared: Vec<(&'a str, SectionId)>,
}

impl<'a> Sections<'a> {
    fn new(merged: bool) -> Sections<'a> {
        Sections {
            merged,
            text: None,
            rodata: None,
            data: None,
            data_rel_ro: None,
            bss: None,
            tdata: None,
            tbss: None,
            except_table: None,
            shared: Vec::new(),
        }
    }

    fn slot_mut(&mut self, merged_name: &str) -> Option<&mut Option<SectionId>> {
        match merged_name {
            ".text" => Some(&mut self.text),
            ".rodata" => Some(&mut self.rodata),
            ".data" => Some(&mut self.data),
            ".data.rel.ro" => Some(&mut self.data_rel_ro),
            ".bss" => Some(&mut self.bss),
            ".tdata" => Some(&mut self.tdata),
            ".tbss" => Some(&mut self.tbss),
            ".gcc_except_table" => Some(&mut self.except_table),
            _ => None,
        }
    }

    fn get_prefixed(
        &mut self,
        object: &mut Object,
        merged_name: &'a str,
        prefix: &str,
        suffix: &str,
        kind: SectionKind,
        align: u64,
    ) -> SectionId {
        if !self.merged {
            return object.add_section_prefixed(prefix, suffix, kind, align);
        }
        self.get_merged(object, merged_name, kind, align)
    }

    fn get_named(&mut self, object: &mut Object, name: &'a str, kind: SectionKind, align: u64) -> SectionId {
        if !self.merged {
            return object.add_section(name, kind, align);
        }
        self.get_merged(object, name, kind, align)
    }

    fn get_merged(&mut self, object: &mut Object, merged_name: &'a str, kind: SectionKind, align: u64) -> SectionId {
        if let Some(slot) = self.slot_mut(merged_name) {
            if let Some(id) = *slot {
                let section = object.section_mut(id);
                section.align_bytes = section.align_bytes.max(align);
                return id;
            }
            let id = object.add_section(merged_name, kind, align);
            *slot = Some(id);
            return id;
        }
        for &(name, id) in &self.shared {
            if name == merged_name {
                let section = object.section_mut(id);
                section.align_bytes = section.align_bytes.max(align);
                return id;
            }
        }
        let id = object.add_section(merged_name, kind, align);
        self.shared.push((merged_name, id));
        id
    }
}

struct FlatExternTable {
    name_bytes: Vec<u8>,
    name_ranges: Vec<(u32, u32)>,
    heads: Vec<u32>,
    stamps: Vec<u32>,
    next: Vec<u32>,
    hashes: Vec<u64>,
    stamp: u32,
    mask: usize,
    hashed: bool,
}

impl FlatExternTable {
    const fn new() -> FlatExternTable {
        FlatExternTable {
            name_bytes: Vec::new(),
            name_ranges: Vec::new(),
            heads: Vec::new(),
            stamps: Vec::new(),
            next: Vec::new(),
            hashes: Vec::new(),
            stamp: 0,
            mask: 0,
            hashed: false,
        }
    }

    fn clear(&mut self) {
        self.name_bytes.clear();
        self.name_ranges.clear();
        self.next.clear();
        self.hashes.clear();
        self.hashed = false;
    }

    #[inline(always)]
    fn len(&self) -> usize {
        self.name_ranges.len()
    }

    #[inline(always)]
    fn is_empty(&self) -> bool {
        self.name_ranges.is_empty()
    }

    #[inline(always)]
    fn name_at(&self, index: usize) -> &str {
        let (start, len) = self.name_ranges[index];
        let slice = &self.name_bytes[start as usize..(start + len) as usize];
        unsafe { std::str::from_utf8_unchecked(slice) }
    }

    #[inline(always)]
    fn hash_str(name: &str) -> u64 {
        icf_hash_bytes(0x517c_c1b7_2722_0a95, name.as_bytes())
    }

    fn rebuild_hash(&mut self, min_entries: usize) {
        let cap = (min_entries.saturating_mul(2).max(32)).next_power_of_two();
        if self.heads.len() < cap {
            self.heads.resize(cap, ICF_EMPTY);
            self.stamps.resize(cap, 0);
        }
        self.mask = cap - 1;
        self.stamp = self.stamp.wrapping_add(1);
        if self.stamp == 0 {
            self.stamps.fill(0);
            self.stamp = 1;
        }
        let count = self.name_ranges.len();
        self.next.clear();
        self.next.resize(count, ICF_EMPTY);
        self.hashes.clear();
        self.hashes.reserve(count);
        for i in 0..count {
            let (s, l) = self.name_ranges[i];
            let h = icf_hash_bytes(0x517c_c1b7_2722_0a95, &self.name_bytes[s as usize..(s + l) as usize]);
            self.hashes.push(h);
            let slot = (h as usize) & self.mask;
            let prev = if self.stamps[slot] == self.stamp {
                self.heads[slot]
            } else {
                self.stamps[slot] = self.stamp;
                ICF_EMPTY
            };
            self.next[i] = prev;
            self.heads[slot] = i as u32;
        }
        self.hashed = true;
    }

    #[inline]
    fn insert(&mut self, name: &str) {
        if self.hashed {
            let h = Self::hash_str(name);
            let slot = (h as usize) & self.mask;
            if self.stamps[slot] == self.stamp {
                let mut cur = self.heads[slot];
                while cur != ICF_EMPTY {
                    let ci = cur as usize;
                    if self.hashes[ci] == h && self.name_at(ci) == name {
                        return;
                    }
                    cur = self.next[ci];
                }
            }
            let idx = self.name_ranges.len();
            let start = self.name_bytes.len() as u32;
            self.name_bytes.extend_from_slice(name.as_bytes());
            self.name_ranges.push((start, name.len() as u32));
            if (idx + 1).saturating_mul(2) > self.mask + 1 {
                self.rebuild_hash(idx + 1);
            } else {
                let prev = if self.stamps[slot] == self.stamp {
                    self.heads[slot]
                } else {
                    self.stamps[slot] = self.stamp;
                    ICF_EMPTY
                };
                self.hashes.push(h);
                self.next.push(prev);
                self.heads[slot] = idx as u32;
            }
            return;
        }
        let nb = name.as_bytes();
        for &(s, l) in &self.name_ranges {
            if l as usize == nb.len() && &self.name_bytes[s as usize..(s + l) as usize] == nb {
                return;
            }
        }
        let start = self.name_bytes.len() as u32;
        self.name_bytes.extend_from_slice(nb);
        self.name_ranges.push((start, nb.len() as u32));
        if self.name_ranges.len() > EXTERN_LINEAR_MAX {
            self.rebuild_hash(self.name_ranges.len());
        }
    }

    #[inline]
    fn get(&self, name: &str) -> Option<usize> {
        let nb = name.as_bytes();
        if self.hashed {
            let h = Self::hash_str(name);
            let slot = (h as usize) & self.mask;
            if self.stamps[slot] != self.stamp {
                return None;
            }
            let mut cur = self.heads[slot];
            while cur != ICF_EMPTY {
                let ci = cur as usize;
                if self.hashes[ci] == h {
                    let (s, l) = self.name_ranges[ci];
                    if l as usize == nb.len() && &self.name_bytes[s as usize..(s + l) as usize] == nb {
                        return Some(ci);
                    }
                }
                cur = self.next[ci];
            }
            None
        } else {
            for (i, &(s, l)) in self.name_ranges.iter().enumerate() {
                if l as usize == nb.len() && &self.name_bytes[s as usize..(s + l) as usize] == nb {
                    return Some(i);
                }
            }
            None
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum TargetRef<'a> {
    Symbol(SymbolRef),
    Extern(&'a str),
}

#[derive(Clone, Copy)]
enum FuncRef<'a> {
    Owned(&'a CompiledFunction),
    Slab {
        slab: &'a CompiledSlab,
        func: SlabFunc,
        slab_idx: u16,
    },
}

impl<'a> FuncRef<'a> {
    #[inline(always)]
    fn code(self) -> &'a [u8] {
        match self {
            FuncRef::Owned(c) => c.code.as_slice(),
            FuncRef::Slab { slab, func, .. } => {
                if func.owned_code != OWNED_NONE {
                    slab.owned_codes[func.owned_code as usize].as_slice()
                } else {
                    &slab.code[func.code_start as usize..(func.code_start + func.code_len) as usize]
                }
            }
        }
    }

    #[inline(always)]
    fn align(self) -> u64 {
        match self {
            FuncRef::Owned(c) => c.align,
            FuncRef::Slab { func, .. } => func.align,
        }
    }

    #[inline(always)]
    fn slab_code_hash(self) -> Option<u64> {
        match self {
            FuncRef::Owned(_) => None,
            FuncRef::Slab { func, .. } => Some(func.code_hash),
        }
    }

    #[inline(always)]
    fn may_have_extern(self) -> bool {
        match self {
            FuncRef::Owned(_) => true,
            FuncRef::Slab { func, .. } => func.has_extern,
        }
    }

    #[inline(always)]
    fn reloc_len(self) -> usize {
        match self {
            FuncRef::Owned(c) => c.relocs.len(),
            FuncRef::Slab { func, .. } => func.reloc_len as usize,
        }
    }

    #[inline(always)]
    fn reloc_at(self, i: usize) -> (u64, RelocKind, TargetRef<'a>, i64) {
        match self {
            FuncRef::Owned(c) => {
                let r = &c.relocs[i];
                let t = match &r.target {
                    CodeTarget::Symbol(s) => TargetRef::Symbol(*s),
                    CodeTarget::Extern(n) => TargetRef::Extern(n.as_str()),
                };
                (r.offset, r.kind, t, r.addend)
            }
            FuncRef::Slab { slab, func, .. } => {
                let r = slab.relocs[func.reloc_start as usize + i];
                let t = match r.target {
                    SlabTarget::Func(f) => TargetRef::Symbol(SymbolRef::Func(FuncId(f))),
                    SlabTarget::Data(d) => TargetRef::Symbol(SymbolRef::Data(nanorust_ir::DataId(d))),
                    SlabTarget::Extern(e) => TargetRef::Extern(slab.extern_names[e as usize]),
                };
                (u64::from(r.offset), r.kind, t, r.addend)
            }
        }
    }

    #[inline(always)]
    fn cfi(self) -> &'a [(u32, Cfi)] {
        match self {
            FuncRef::Owned(c) => c.cfi.as_slice(),
            FuncRef::Slab { slab, func, .. } => {
                if func.owned_cfi == OWNED_STANDARD_CFI {
                    &nanorust_template::STANDARD_CFI
                } else if func.owned_cfi != OWNED_NONE {
                    slab.owned_cfis[func.owned_cfi as usize].as_slice()
                } else {
                    &slab.cfi[func.cfi_start as usize..(func.cfi_start + func.cfi_len) as usize]
                }
            }
        }
    }

    #[inline(always)]
    fn call_sites(self) -> &'a [CallSite] {
        match self {
            FuncRef::Owned(c) => c.call_sites.as_slice(),
            FuncRef::Slab { slab, func, .. } => &slab.call_sites[func.cs_start as usize..(func.cs_start + func.cs_len) as usize],
        }
    }

    #[inline(always)]
    fn personality(self) -> Option<TargetRef<'a>> {
        match self {
            FuncRef::Owned(c) => c.personality.as_ref().map(|t| match t {
                CodeTarget::Symbol(s) => TargetRef::Symbol(*s),
                CodeTarget::Extern(n) => TargetRef::Extern(n.as_str()),
            }),
            FuncRef::Slab { slab, func, .. } => func.personality.map(|t| match t {
                SlabTarget::Func(f) => TargetRef::Symbol(SymbolRef::Func(FuncId(f))),
                SlabTarget::Data(d) => TargetRef::Symbol(SymbolRef::Data(nanorust_ir::DataId(d))),
                SlabTarget::Extern(e) => TargetRef::Extern(slab.extern_names[e as usize]),
            }),
        }
    }
}

enum CompiledSlice<'a> {
    Owned(Vec<Option<CompiledFunction>>),
    Borrowed(&'a [Option<CompiledFunction>]),
    Slabs {
        slabs: &'a mut [CompiledSlab],
        map: &'a [(u16, u32)],
    },
}

impl CompiledSlice<'_> {
    #[inline(always)]
    fn len(&self) -> usize {
        match self {
            CompiledSlice::Owned(vec) => vec.len(),
            CompiledSlice::Borrowed(slice) => slice.len(),
            CompiledSlice::Slabs { map, .. } => map.len(),
        }
    }

    #[inline(always)]
    fn get(&self, index: usize) -> Option<FuncRef<'_>> {
        match self {
            CompiledSlice::Owned(vec) => vec[index].as_ref().map(FuncRef::Owned),
            CompiledSlice::Borrowed(slice) => slice[index].as_ref().map(FuncRef::Owned),
            CompiledSlice::Slabs { slabs, map } => {
                let (sid, fidx) = map[index];
                if sid == u16::MAX {
                    None
                } else {
                    let slab = &slabs[sid as usize];
                    Some(FuncRef::Slab {
                        slab,
                        func: slab.funcs[fidx as usize],
                        slab_idx: sid,
                    })
                }
            }
        }
    }

    #[inline]
    fn try_take_code(&mut self, index: usize) -> Option<Vec<u8>> {
        match self {
            CompiledSlice::Owned(vec) => Some(std::mem::take(&mut vec[index].as_mut().expect("compiled function").code)),
            CompiledSlice::Slabs { slabs, map } => {
                let (sid, fidx) = map[index];
                let slab = &mut slabs[sid as usize];
                let oc = slab.funcs[fidx as usize].owned_code;
                if oc != OWNED_NONE {
                    Some(std::mem::take(&mut slab.owned_codes[oc as usize]))
                } else {
                    None
                }
            }
            CompiledSlice::Borrowed(_) => None,
        }
    }

    #[inline]
    fn try_take_cfi(&mut self, index: usize) -> Option<Vec<(u32, Cfi)>> {
        match self {
            CompiledSlice::Owned(vec) => Some(std::mem::take(&mut vec[index].as_mut().expect("compiled function").cfi)),
            CompiledSlice::Slabs { slabs, map } => {
                let (sid, fidx) = map[index];
                let slab = &mut slabs[sid as usize];
                let oc = slab.funcs[fidx as usize].owned_cfi;
                if oc != OWNED_NONE {
                    Some(std::mem::take(&mut slab.owned_cfis[oc as usize]))
                } else {
                    None
                }
            }
            CompiledSlice::Borrowed(_) => None,
        }
    }
}

pub fn write_object_sections(
    module: &Module,
    target: Target,
    compiled: &[Option<CompiledFunction>],
    precompiled: &BTreeMap<String, Precompiled>,
    merged: bool,
) -> Result<Vec<u8>, BackendError> {
    write_object_extra(module, target, compiled, precompiled, merged, &[])
}

pub fn write_object_owned_with(
    module: &Module,
    target: Target,
    compiled: Vec<Option<CompiledFunction>>,
    precompiled: &BTreeMap<String, Precompiled>,
) -> Result<Vec<u8>, BackendError> {
    write_object_owned_extra(module, target, compiled, precompiled, false, &[])
}

pub fn write_object_owned_sections(
    module: &Module,
    target: Target,
    compiled: Vec<Option<CompiledFunction>>,
    precompiled: &BTreeMap<String, Precompiled>,
    merged: bool,
) -> Result<Vec<u8>, BackendError> {
    write_object_owned_extra(module, target, compiled, precompiled, merged, &[])
}

pub fn write_object_owned_extra(
    module: &Module,
    target: Target,
    compiled: Vec<Option<CompiledFunction>>,
    precompiled: &BTreeMap<String, Precompiled>,
    merged: bool,
    extra: &[(&str, &[u8])],
) -> Result<Vec<u8>, BackendError> {
    write_object_core(
        module,
        target,
        CompiledSlice::Owned(compiled),
        precompiled,
        merged,
        false,
        true,
        extra,
        1,
        true,
    )
}

pub fn write_object_owned_for_opt(
    module: &Module,
    target: Target,
    compiled: Vec<Option<CompiledFunction>>,
    precompiled: &BTreeMap<String, Precompiled>,
    merged: bool,
    opt: OptLevel,
    extra: &[(&str, &[u8])],
) -> Result<Vec<u8>, BackendError> {
    let opt = effective_opt(opt);
    write_object_core(
        module,
        target,
        CompiledSlice::Owned(compiled),
        precompiled,
        merged,
        opt.is_optimized(),
        opt != OptLevel::None,
        extra,
        1,
        true,
    )
}

pub fn write_object_extra(
    module: &Module,
    target: Target,
    compiled: &[Option<CompiledFunction>],
    precompiled: &BTreeMap<String, Precompiled>,
    merged: bool,
    extra: &[(&str, &[u8])],
) -> Result<Vec<u8>, BackendError> {
    write_object_core(
        module,
        target,
        CompiledSlice::Borrowed(compiled),
        precompiled,
        merged,
        false,
        true,
        extra,
        1,
        true,
    )
}

pub fn write_object_for_opt(
    module: &Module,
    target: Target,
    compiled: &[Option<CompiledFunction>],
    precompiled: &BTreeMap<String, Precompiled>,
    merged: bool,
    opt: OptLevel,
    extra: &[(&str, &[u8])],
) -> Result<Vec<u8>, BackendError> {
    let opt = effective_opt(opt);
    write_object_core(
        module,
        target,
        CompiledSlice::Borrowed(compiled),
        precompiled,
        merged,
        opt.is_optimized(),
        opt != OptLevel::None,
        extra,
        1,
        true,
    )
}

#[inline]
fn align_up_u64(value: u64, align: u64) -> u64 {
    debug_assert!(align.is_power_of_two());
    (value + (align - 1)) & !(align - 1)
}

struct SendMutPtr(*mut u8);
unsafe impl Send for SendMutPtr {}
unsafe impl Sync for SendMutPtr {}

impl SendMutPtr {
    #[inline]
    fn as_ptr(&self) -> *mut u8 {
        self.0
    }
}

const ICF_MAX_ROUNDS: usize = 4;
const ICF_STUB_MIN_BYTES: usize = 24;
const ICF_STUB_MIN_BYTES_COLD: usize = 12;
const ICF_STUB_MIN_BYTES_SIZE: usize = 8;

fn is_mergeable_cstring(bytes: &[u8]) -> bool {
    bytes.len() >= 2 && bytes.last() == Some(&0) && !bytes[..bytes.len() - 1].contains(&0)
}
const ICF_ALLOC_PREFIX: &str = "__nanorust_alloc.";
const ICF_EMPTY: u32 = u32::MAX;
const COPY_JOB_COMPILED: u32 = u32::MAX;
const COPY_JOB_STUB: u32 = u32::MAX - 1;
const X86_JMP_STUB: [u8; 5] = [0xe9, 0x00, 0x00, 0x00, 0x00];
const A64_B_STUB: [u8; 4] = 0x1400_0000u32.to_le_bytes();

fn format_indexed_name<'a>(prefix: &str, index: usize, buf: &'a mut [u8; 48]) -> &'a str {
    let mut digits = [0u8; 20];
    let mut n = index;
    let mut pos = digits.len();
    loop {
        pos -= 1;
        digits[pos] = b'0' + (n % 10) as u8;
        n /= 10;
        if n == 0 {
            break;
        }
    }
    let suffix = &digits[pos..];
    let plen = prefix.len();
    let total = plen + suffix.len();
    buf[..plen].copy_from_slice(prefix.as_bytes());
    buf[plen..total].copy_from_slice(suffix);
    unsafe { std::str::from_utf8_unchecked(&buf[..total]) }
}

#[inline(always)]
fn icf_mix(state: u64, word: u64) -> u64 {
    (state.rotate_left(5) ^ word).wrapping_mul(0x517c_c1b7_2722_0a95)
}

#[inline]
fn icf_hash_bytes(mut state: u64, bytes: &[u8]) -> u64 {
    state = icf_mix(state, bytes.len() as u64);
    let (chunks, tail) = bytes.as_chunks::<8>();
    for chunk in chunks {
        state = icf_mix(state, u64::from_le_bytes(*chunk));
    }
    if !tail.is_empty() {
        let mut word = [0u8; 8];
        word[..tail.len()].copy_from_slice(tail);
        state = icf_mix(state, u64::from_le_bytes(word));
    }
    state
}

#[inline]
fn icf_func_code_prefix_hash(align: u64, cold: bool, bytes: &[u8]) -> u64 {
    let mut h = icf_mix(0x517c_c1b7_2722_0a95, align);
    h = icf_mix(h, u64::from(cold));
    icf_hash_bytes(h, bytes)
}

#[inline(always)]
fn is_direct_branch_reloc(kind: RelocKind) -> bool {
    matches!(kind, RelocKind::X86Plt32 | RelocKind::A64Call26 | RelocKind::A64Jump26)
}

#[inline(always)]
fn is_self_branch_reloc(kind: RelocKind) -> bool {
    matches!(
        kind,
        RelocKind::X86Plt32 | RelocKind::Pc32 | RelocKind::A64Call26 | RelocKind::A64Jump26
    )
}

#[inline(always)]
fn resolve_alias(aliases: &[u32], mut idx: usize) -> usize {
    while aliases[idx] as usize != idx {
        idx = aliases[idx] as usize;
    }
    idx
}

struct FlatIcfTable {
    heads: Vec<u32>,
    stamps: Vec<u32>,
    next: Vec<u32>,
    hashes: Vec<u64>,
    stamp: u32,
    mask: usize,
}

impl FlatIcfTable {
    const fn new() -> Self {
        Self {
            heads: Vec::new(),
            stamps: Vec::new(),
            next: Vec::new(),
            hashes: Vec::new(),
            stamp: 0,
            mask: 0,
        }
    }

    fn reset(&mut self, item_count: usize) {
        let cap = (item_count.saturating_mul(2).max(16)).next_power_of_two();
        if self.heads.len() < cap {
            self.heads.resize(cap, ICF_EMPTY);
            self.stamps.resize(cap, 0);
        }
        self.mask = cap - 1;
        self.stamp = self.stamp.wrapping_add(1);
        if self.stamp == 0 {
            self.stamps.fill(0);
            self.stamp = 1;
        }
        self.next.clear();
        self.next.resize(item_count, ICF_EMPTY);
        self.hashes.clear();
        self.hashes.resize(item_count, 0);
    }

    #[inline(always)]
    fn bucket_head(&self, hash: u64) -> u32 {
        let slot = (hash as usize) & self.mask;
        if self.stamps[slot] == self.stamp {
            self.heads[slot]
        } else {
            ICF_EMPTY
        }
    }

    #[inline(always)]
    fn insert(&mut self, index: u32, hash: u64) {
        let slot = (hash as usize) & self.mask;
        let prev = if self.stamps[slot] == self.stamp {
            self.heads[slot]
        } else {
            self.stamps[slot] = self.stamp;
            ICF_EMPTY
        };
        self.hashes[index as usize] = hash;
        self.next[index as usize] = prev;
        self.heads[slot] = index;
    }
}

struct IcfScratch {
    data_alias: Vec<u32>,
    func_alias: Vec<u32>,
    func_stub: Vec<u32>,
    func_addr_taken: Vec<bool>,
    data_extern_ref: Vec<bool>,
    data_base_hash: Vec<u64>,
    func_base_hash: Vec<u64>,
    func_last_hash: Vec<u64>,
    local_aliases: Vec<Option<SymbolId>>,
    table: FlatIcfTable,
    externs: FlatExternTable,
}

impl IcfScratch {
    const fn new() -> Self {
        Self {
            data_alias: Vec::new(),
            func_alias: Vec::new(),
            func_stub: Vec::new(),
            func_addr_taken: Vec::new(),
            data_extern_ref: Vec::new(),
            data_base_hash: Vec::new(),
            func_base_hash: Vec::new(),
            func_last_hash: Vec::new(),
            local_aliases: Vec::new(),
            table: FlatIcfTable::new(),
            externs: FlatExternTable::new(),
        }
    }
}

fn icf_hash_data_with_base(module: &Module, index: usize, base_hash: u64, func_alias: &[u32], data_alias: &[u32]) -> u64 {
    let data = &module.datas[DataId::new(index)];
    let mut h = base_hash;
    if let Some(DataInit::Bytes { relocs, .. }) = &data.init {
        h = icf_mix(h, relocs.len() as u64);
        for reloc in relocs {
            h = icf_mix(h, u64::from(reloc.offset));
            h = icf_mix(h, reloc.addend as u64);
            match reloc.target {
                SymbolRef::Func(f) => {
                    h = icf_mix(h, (resolve_alias(func_alias, f.index()) as u64) << 1);
                }
                SymbolRef::Data(d) => {
                    h = icf_mix(h, ((resolve_alias(data_alias, d.index()) as u64) << 1) | 1);
                }
            }
        }
    }
    h
}

fn icf_datas_equal(module: &Module, a_idx: usize, b_idx: usize, func_alias: &[u32], data_alias: &[u32]) -> bool {
    let a = &module.datas[DataId::new(a_idx)];
    let b = &module.datas[DataId::new(b_idx)];
    if a.align != b.align {
        return false;
    }
    let (Some(DataInit::Bytes { bytes: ab, relocs: ar }), Some(DataInit::Bytes { bytes: bb, relocs: br })) = (&a.init, &b.init) else {
        return false;
    };
    if ab != bb || ar.len() != br.len() {
        return false;
    }
    for (x, y) in ar.iter().zip(br.iter()) {
        if x.offset != y.offset || x.addend != y.addend {
            return false;
        }
        let same = match (x.target, y.target) {
            (SymbolRef::Func(fx), SymbolRef::Func(fy)) => resolve_alias(func_alias, fx.index()) == resolve_alias(func_alias, fy.index()),
            (SymbolRef::Data(dx), SymbolRef::Data(dy)) => resolve_alias(data_alias, dx.index()) == resolve_alias(data_alias, dy.index()),
            _ => false,
        };
        if !same {
            return false;
        }
    }
    true
}

fn icf_hash_func_with_base(compiled: &CompiledSlice<'_>, index: usize, base_hash: u64, func_alias: &[u32], data_alias: &[u32]) -> u64 {
    let code = compiled.get(index).expect("compiled function");
    let mut h = base_hash;
    let rlen = code.reloc_len();
    h = icf_mix(h, rlen as u64);
    for ri in 0..rlen {
        let (offset, kind, target, addend) = code.reloc_at(ri);
        h = icf_mix(h, offset);
        h = icf_mix(h, kind as u64);
        h = icf_mix(h, addend as u64);
        match target {
            TargetRef::Symbol(SymbolRef::Func(f)) => {
                if f.index() == index && is_self_branch_reloc(kind) {
                    h = icf_mix(h, u64::MAX - 3);
                } else {
                    h = icf_mix(h, (resolve_alias(func_alias, f.index()) as u64) << 2);
                }
            }
            TargetRef::Symbol(SymbolRef::Data(d)) => {
                h = icf_mix(h, ((resolve_alias(data_alias, d.index()) as u64) << 2) | 1);
            }
            TargetRef::Extern(name) => {
                h = icf_hash_bytes(icf_mix(h, 2), name.as_bytes());
            }
        }
    }
    h = icf_mix(h, code.cfi().len() as u64);
    h = icf_mix(h, code.call_sites().len() as u64);
    if let Some(personality) = code.personality() {
        match personality {
            TargetRef::Symbol(SymbolRef::Func(f)) => {
                h = icf_mix(h, ((resolve_alias(func_alias, f.index()) as u64) << 2) | 3);
            }
            TargetRef::Symbol(SymbolRef::Data(d)) => {
                h = icf_mix(h, ((resolve_alias(data_alias, d.index()) as u64) << 2) | 1);
            }
            TargetRef::Extern(name) => {
                h = icf_hash_bytes(icf_mix(h, 5), name.as_bytes());
            }
        }
    }
    h
}

fn icf_funcs_equal(
    module: &Module,
    compiled: &CompiledSlice<'_>,
    a_idx: usize,
    b_idx: usize,
    func_alias: &[u32],
    data_alias: &[u32],
) -> bool {
    if module.funcs[FuncId::new(a_idx)].cold != module.funcs[FuncId::new(b_idx)].cold {
        return false;
    }
    let a = compiled.get(a_idx).expect("compiled function");
    let b = compiled.get(b_idx).expect("compiled function");
    if a.align() != b.align()
        || a.code() != b.code()
        || a.reloc_len() != b.reloc_len()
        || a.cfi() != b.cfi()
        || a.call_sites() != b.call_sites()
    {
        return false;
    }
    let same_personality = match (a.personality(), b.personality()) {
        (None, None) => true,
        (Some(TargetRef::Extern(x)), Some(TargetRef::Extern(y))) => x == y,
        (Some(TargetRef::Symbol(SymbolRef::Func(fx))), Some(TargetRef::Symbol(SymbolRef::Func(fy)))) => {
            resolve_alias(func_alias, fx.index()) == resolve_alias(func_alias, fy.index())
        }
        (Some(TargetRef::Symbol(SymbolRef::Data(dx))), Some(TargetRef::Symbol(SymbolRef::Data(dy)))) => {
            resolve_alias(data_alias, dx.index()) == resolve_alias(data_alias, dy.index())
        }
        _ => false,
    };
    if !same_personality {
        return false;
    }
    let rlen = a.reloc_len();
    for ri in 0..rlen {
        let (xo, xk, xt, xa) = a.reloc_at(ri);
        let (yo, yk, yt, ya) = b.reloc_at(ri);
        if xo != yo || xk != yk || xa != ya {
            return false;
        }
        let same = match (xt, yt) {
            (TargetRef::Extern(nx), TargetRef::Extern(ny)) => nx == ny,
            (TargetRef::Symbol(SymbolRef::Data(dx)), TargetRef::Symbol(SymbolRef::Data(dy))) => {
                resolve_alias(data_alias, dx.index()) == resolve_alias(data_alias, dy.index())
            }
            (TargetRef::Symbol(SymbolRef::Func(fx)), TargetRef::Symbol(SymbolRef::Func(fy))) => {
                let x_self = fx.index() == a_idx && is_self_branch_reloc(xk);
                let y_self = fy.index() == b_idx && is_self_branch_reloc(yk);
                if x_self || y_self {
                    x_self && y_self
                } else {
                    resolve_alias(func_alias, fx.index()) == resolve_alias(func_alias, fy.index())
                }
            }
            _ => false,
        };
        if !same {
            return false;
        }
    }
    true
}

fn run_object_icf(
    icf: &mut IcfScratch,
    data_order: &[usize],
    module: &Module,
    target: Target,
    compiled: &CompiledSlice<'_>,
    precompiled: &BTreeMap<String, Precompiled>,
) -> bool {
    let n_funcs = module.funcs.len();
    let n_datas = module.datas.len();
    icf.func_alias.clear();
    icf.func_alias.reserve(n_funcs);
    for i in 0..n_funcs {
        icf.func_alias.push(i as u32);
    }
    icf.data_alias.clear();
    icf.data_alias.reserve(n_datas);
    for i in 0..n_datas {
        icf.data_alias.push(i as u32);
    }
    icf.func_stub.clear();
    icf.func_stub.resize(n_funcs, ICF_EMPTY);
    if n_funcs < 2 && n_datas < 2 {
        return false;
    }

    icf.func_addr_taken.clear();
    icf.func_addr_taken.resize(n_funcs, false);
    icf.data_extern_ref.clear();
    icf.data_extern_ref.resize(n_datas, false);

    icf.externs.clear();
    for i in 0..compiled.len() {
        let Some(code) = compiled.get(i) else {
            continue;
        };
        for ri in 0..code.reloc_len() {
            let (_, kind, target, _) = code.reloc_at(ri);
            match target {
                TargetRef::Symbol(SymbolRef::Func(f)) => {
                    if !is_direct_branch_reloc(kind) {
                        icf.func_addr_taken[f.index()] = true;
                    }
                }
                TargetRef::Extern(name) => icf.externs.insert(name),
                _ => {}
            }
        }
        if let Some(personality) = code.personality() {
            match personality {
                TargetRef::Symbol(SymbolRef::Func(f)) => icf.func_addr_taken[f.index()] = true,
                TargetRef::Extern(name) => icf.externs.insert(name),
                _ => {}
            }
        }
    }
    for (name, helper) in precompiled {
        icf.externs.insert(name.as_str());
        for reloc in &helper.relocs {
            icf.externs.insert(reloc.symbol.as_str());
        }
    }
    for data in &module.datas {
        match &data.init {
            Some(DataInit::Bytes { relocs, .. }) => {
                for reloc in relocs {
                    if let SymbolRef::Func(f) = reloc.target {
                        icf.func_addr_taken[f.index()] = true;
                    }
                }
            }
            Some(DataInit::Alias(target)) => {
                let resolved = module.resolve_data_alias(*target);
                if resolved.index() < n_datas {
                    icf.data_extern_ref[resolved.index()] = true;
                }
            }
            _ => {}
        }
    }
    if !icf.externs.is_empty() {
        for (i, func) in module.funcs.iter().enumerate() {
            if icf.externs.get(&func.name).is_some() {
                icf.func_addr_taken[i] = true;
            }
        }
        for (i, data) in module.datas.iter().enumerate() {
            if icf.externs.get(&data.name).is_some() {
                icf.data_extern_ref[i] = true;
            }
        }
    }

    let can_elim_data = |d: usize, ext_ref: bool| -> bool {
        let data = &module.datas[DataId::new(d)];
        !ext_ref
            && data.linkage == Linkage::Local
            && !data.mutable
            && !data.tls
            && data.section.is_none()
            && data.name.starts_with(ICF_ALLOC_PREFIX)
            && matches!(data.init, Some(DataInit::Bytes { .. }))
    };

    icf.data_base_hash.clear();
    if n_datas >= 2 {
        icf.data_base_hash.resize(n_datas, 0);
        for &d in data_order {
            let data = &module.datas.raw[d];
            if data.mutable || data.tls || data.section.is_some() {
                continue;
            }
            if let Some(DataInit::Bytes { bytes, .. }) = &data.init {
                let h = icf_mix(0x9e37_79b9_7f4a_7c15, u64::from(data.align));
                icf.data_base_hash[d] = icf_hash_bytes(h, bytes);
            }
        }
    }
    icf.func_base_hash.clear();
    icf.func_last_hash.clear();
    if n_funcs >= 2 {
        icf.func_base_hash.resize(n_funcs, 0);
        icf.func_last_hash.resize(n_funcs, 0);
        for f in 0..n_funcs {
            if let Some(code) = compiled.get(f) {
                icf.func_base_hash[f] = code
                    .slab_code_hash()
                    .unwrap_or_else(|| icf_func_code_prefix_hash(code.align(), module.funcs.raw[f].cold, code.code()));
            }
        }
    }

    let mut final_hashes_valid = false;
    for _round in 0..ICF_MAX_ROUNDS {
        let mut merged = 0usize;

        if n_datas >= 2 {
            icf.table.reset(n_datas);
            for &d in data_order {
                if icf.data_alias[d] as usize != d {
                    continue;
                }
                let data = &module.datas[DataId::new(d)];
                if data.mutable || data.tls || data.section.is_some() {
                    continue;
                }
                if !matches!(data.init, Some(DataInit::Bytes { .. })) {
                    continue;
                }
                let elim = can_elim_data(d, icf.data_extern_ref[d]);
                let hash = icf_hash_data_with_base(module, d, icf.data_base_hash[d], &icf.func_alias, &icf.data_alias);
                let mut matched = ICF_EMPTY;
                let mut cur = icf.table.bucket_head(hash);
                while cur != ICF_EMPTY {
                    if icf.table.hashes[cur as usize] == hash && icf_datas_equal(module, cur as usize, d, &icf.func_alias, &icf.data_alias)
                    {
                        matched = cur;
                        break;
                    }
                    cur = icf.table.next[cur as usize];
                }
                if matched != ICF_EMPTY {
                    let rep = matched as usize;
                    if elim && module.datas[DataId::new(rep)].linkage != Linkage::Weak {
                        icf.data_alias[d] = rep as u32;
                        merged += 1;
                        continue;
                    }
                    if can_elim_data(rep, icf.data_extern_ref[rep]) && data.linkage != Linkage::Weak {
                        icf.data_alias[rep] = d as u32;
                        merged += 1;
                    }
                }
                if data.linkage != Linkage::Weak {
                    icf.table.insert(d as u32, hash);
                }
            }
            if merged > 0 {
                for d in 0..n_datas {
                    icf.data_alias[d] = resolve_alias(&icf.data_alias, d) as u32;
                }
            }
        }

        if n_funcs >= 2 {
            let mut func_merged = 0usize;
            icf.table.reset(n_funcs);
            for f in 0..n_funcs {
                if icf.func_alias[f] as usize != f {
                    continue;
                }
                let Some(code) = compiled.get(f) else {
                    continue;
                };
                if code.code().is_empty() {
                    continue;
                }
                let func = &module.funcs[FuncId::new(f)];
                let elim = func.linkage == Linkage::Local && !icf.func_addr_taken[f];
                let hash = icf_hash_func_with_base(compiled, f, icf.func_base_hash[f], &icf.func_alias, &icf.data_alias);
                icf.func_last_hash[f] = hash;
                let mut matched = ICF_EMPTY;
                let mut cur = icf.table.bucket_head(hash);
                while cur != ICF_EMPTY {
                    let r = cur as usize;
                    if icf.func_alias[r] as usize == r
                        && icf.table.hashes[r] == hash
                        && icf_funcs_equal(module, compiled, r, f, &icf.func_alias, &icf.data_alias)
                    {
                        matched = cur;
                        break;
                    }
                    cur = icf.table.next[r];
                }
                if matched != ICF_EMPTY {
                    let rep = matched as usize;
                    if elim && module.funcs[FuncId::new(rep)].linkage != Linkage::Weak {
                        icf.func_alias[f] = rep as u32;
                        func_merged += 1;
                        continue;
                    }
                    if module.funcs[FuncId::new(rep)].linkage == Linkage::Local
                        && !icf.func_addr_taken[rep]
                        && func.linkage != Linkage::Weak
                    {
                        icf.func_alias[rep] = f as u32;
                        func_merged += 1;
                    }
                }
                if func.linkage != Linkage::Weak {
                    icf.table.insert(f as u32, hash);
                }
            }
            if func_merged > 0 {
                merged += func_merged;
                for f in 0..n_funcs {
                    icf.func_alias[f] = resolve_alias(&icf.func_alias, f) as u32;
                }
            }
        }

        if merged == 0 {
            final_hashes_valid = true;
            break;
        }
    }

    if n_funcs >= 2 {
        let is_elf = target.format() == nanorust_object::Format::Elf;
        icf.table.reset(n_funcs);
        for f in 0..n_funcs {
            if icf.func_alias[f] as usize != f {
                continue;
            }
            let Some(code) = compiled.get(f) else {
                continue;
            };
            let func = &module.funcs[FuncId::new(f)];
            let min_bytes = if code.align() <= COMPACT_FUNCTION_ALIGN_AARCH64 {
                ICF_STUB_MIN_BYTES_SIZE
            } else if func.cold {
                ICF_STUB_MIN_BYTES_COLD
            } else {
                ICF_STUB_MIN_BYTES
            };
            if code.code().len() < min_bytes {
                continue;
            }
            let hash = if final_hashes_valid {
                icf.func_last_hash[f]
            } else {
                icf_hash_func_with_base(compiled, f, icf.func_base_hash[f], &icf.func_alias, &icf.data_alias)
            };
            let mut matched = ICF_EMPTY;
            let mut cur = icf.table.bucket_head(hash);
            while cur != ICF_EMPTY {
                let r = cur as usize;
                if icf.table.hashes[r] == hash && icf_funcs_equal(module, compiled, r, f, &icf.func_alias, &icf.data_alias) {
                    matched = cur;
                    break;
                }
                cur = icf.table.next[r];
            }
            if matched != ICF_EMPTY {
                let rep = matched as usize;
                let rep_fn = &module.funcs[FuncId::new(rep)];
                let rep_ok = rep_fn.linkage != Linkage::Weak
                    && (is_elf || rep_fn.linkage == Linkage::Local || rep_fn.visibility == Visibility::Hidden);
                if rep_ok {
                    icf.func_stub[f] = rep as u32;
                    continue;
                }
            }
            let can_be_rep =
                func.linkage != Linkage::Weak && (is_elf || func.linkage == Linkage::Local || func.visibility == Visibility::Hidden);
            if can_be_rep {
                icf.table.insert(f as u32, hash);
            }
        }
    }
    true
}

#[derive(Clone, Copy)]
enum BorrowedSrc {
    None,
    Compiled(u32),
    Data(u32),
    Stub,
    Precompiled(u32),
}

struct ObjectScratch {
    object: Option<Object>,
    func_symbols: Vec<Option<SymbolId>>,
    func_sections: Vec<Option<(SectionId, u64, u64)>>,
    copy_jobs: Vec<(usize, u32, usize)>,
    copy_order: Vec<(usize, usize)>,
    data_order: Vec<usize>,
    icf_data_order: Vec<usize>,
    data_symbols: Vec<Option<SymbolId>>,
    data_sym_addends: Vec<i64>,
    data_sections: Vec<Option<(SectionId, u64)>>,
    matched: Vec<Option<SymbolId>>,
    extern_symbols: Vec<SymbolId>,
    slab_extern_names: Vec<&'static str>,
    slab_extern_offsets: Vec<usize>,
    slab_extern_syms: Vec<SymbolId>,
    borrowed_src: Vec<BorrowedSrc>,
    externs: FlatExternTable,
    icf: IcfScratch,
}

impl ObjectScratch {
    const fn new() -> Self {
        Self {
            object: None,
            func_symbols: Vec::new(),
            func_sections: Vec::new(),
            copy_jobs: Vec::new(),
            copy_order: Vec::new(),
            data_order: Vec::new(),
            icf_data_order: Vec::new(),
            data_symbols: Vec::new(),
            data_sym_addends: Vec::new(),
            data_sections: Vec::new(),
            matched: Vec::new(),
            extern_symbols: Vec::new(),
            slab_extern_names: Vec::new(),
            slab_extern_offsets: Vec::new(),
            slab_extern_syms: Vec::new(),
            borrowed_src: Vec::new(),
            externs: FlatExternTable::new(),
            icf: IcfScratch::new(),
        }
    }
}

thread_local! {
    static OBJECT_SCRATCH: std::cell::RefCell<ObjectScratch> = const { std::cell::RefCell::new(ObjectScratch::new()) };
}

#[allow(clippy::too_many_arguments)]
fn write_object_core(
    module: &Module,
    target: Target,
    compiled: CompiledSlice<'_>,
    precompiled: &BTreeMap<String, Precompiled>,
    merged: bool,
    merge_strings: bool,
    enable_icf: bool,
    extra: &[(&str, &[u8])],
    threads: usize,
    validate_object: bool,
) -> Result<Vec<u8>, BackendError> {
    OBJECT_SCRATCH.with(|cell| {
        if let Ok(mut scratch) = cell.try_borrow_mut() {
            write_object_with_scratch(
                &mut scratch,
                module,
                target,
                compiled,
                precompiled,
                merged,
                merge_strings,
                enable_icf,
                extra,
                threads,
                validate_object,
            )
        } else {
            let mut scratch = ObjectScratch::new();
            write_object_with_scratch(
                &mut scratch,
                module,
                target,
                compiled,
                precompiled,
                merged,
                merge_strings,
                enable_icf,
                extra,
                threads,
                validate_object,
            )
        }
    })
}

#[allow(clippy::too_many_arguments)]
fn write_object_with_scratch(
    scratch: &mut ObjectScratch,
    module: &Module,
    target: Target,
    mut compiled: CompiledSlice<'_>,
    precompiled: &BTreeMap<String, Precompiled>,
    merged: bool,
    merge_strings: bool,
    enable_icf: bool,
    extra: &[(&str, &[u8])],
    threads: usize,
    validate_object: bool,
) -> Result<Vec<u8>, BackendError> {
    assert!(compiled.len() == module.funcs.len(), "one compile result per function");
    let data_order = &mut scratch.data_order;
    data_order.clear();
    data_order.reserve(module.datas.len());
    let icf_data_order = &mut scratch.icf_data_order;
    icf_data_order.clear();
    let mut prev_alloc: Option<&str> = None;
    let mut alloc_sorted = true;
    for (index, data) in module.datas.iter().enumerate() {
        if data.section.is_none() && data.name.starts_with(ICF_ALLOC_PREFIX) {
            if alloc_sorted
                && let Some(prev) = prev_alloc
                && prev > data.name.as_str()
            {
                alloc_sorted = false;
            }
            prev_alloc = Some(data.name.as_str());
            icf_data_order.push(index);
        } else {
            data_order.push(index);
        }
    }
    if !alloc_sorted && icf_data_order.len() > 1 {
        icf_data_order.sort_unstable_by(|&a, &b| {
            module.datas[DataId::new(a)]
                .name
                .cmp(&module.datas[DataId::new(b)].name)
                .then_with(|| a.cmp(&b))
        });
    }
    data_order.extend_from_slice(icf_data_order);
    let icf_scanned = if enable_icf {
        run_object_icf(&mut scratch.icf, data_order, module, target, &compiled, precompiled)
    } else {
        scratch.icf.externs.clear();
        false
    };
    let local_branches = target.arch() == nanorust_object::Arch::X86_64;
    let is_elf = target.format() == nanorust_object::Format::Elf;
    let stub_bytes: &[u8] = if local_branches { &X86_JMP_STUB } else { &A64_B_STUB };
    let stub_align: u64 = if local_branches { 1 } else { 4 };
    let mut object = match scratch.object.take() {
        Some(mut obj) => {
            obj.clear_for_target(target);
            obj
        }
        None => Object::new(target),
    };
    let defined = module.funcs.len() + module.datas.len();
    let section_cap = if merged {
        8 + extra.len() + OBJECT_RESERVE_SLACK
    } else {
        module.funcs.len() + 64 + extra.len() + OBJECT_RESERVE_SLACK
    };
    object.reserve(section_cap, defined + OBJECT_RESERVE_SLACK);
    object.reserve_frames(module.funcs.len());
    let mut sections = Sections::new(merged);
    scratch.func_symbols.clear();
    scratch.func_symbols.reserve(module.funcs.len());
    scratch.func_sections.clear();
    scratch.func_sections.reserve(module.funcs.len());
    let mut precompiled_sections: Vec<(SectionId, u64, &Precompiled)> = if precompiled.is_empty() {
        Vec::new()
    } else {
        Vec::with_capacity(precompiled.len())
    };
    let mut precompiled_symbols: BTreeMap<&str, SymbolId> = BTreeMap::new();
    let mut any_cfi = false;
    let mut any_relocs = false;
    let borrow_elf = is_elf && !merged;
    let borrowed_src = &mut scratch.borrowed_src;
    borrowed_src.clear();
    if borrow_elf && borrowed_src.capacity() < section_cap {
        borrowed_src.reserve(section_cap);
    }

    if merged {
        let mut text_section: Option<SectionId> = None;
        let mut cursor = 0u64;
        let mut max_align = 1u64;
        let mut total_relocs = 0usize;
        scratch.copy_jobs.clear();
        scratch.copy_jobs.reserve(module.funcs.len());
        for (index, function) in module.funcs.iter().enumerate() {
            if enable_icf && scratch.icf.func_alias[index] as usize != index {
                scratch.func_symbols.push(None);
                scratch.func_sections.push(None);
                continue;
            }
            if enable_icf && scratch.icf.func_stub[index] != ICF_EMPTY {
                let align = compiled.get(index).map_or(stub_align, |code| stub_align.max(code.align()));
                if !align.is_power_of_two() || align > FUNCTION_ALIGN_BYTES_MAX {
                    return Err(BackendError::BadCode {
                        symbol: function.name.clone(),
                        what: format!("alignment {align}"),
                    });
                }
                let code_len = stub_bytes.len() as u64;
                any_relocs = true;
                total_relocs += 1;
                let section = match text_section {
                    Some(id) => id,
                    None => {
                        let id = sections.get_prefixed(&mut object, ".text", ".text", &function.name, SectionKind::Text, align);
                        text_section = Some(id);
                        id
                    }
                };
                max_align = max_align.max(align);
                let offset = align_up_u64(cursor, align);
                cursor = offset + code_len;
                let symbol = object.define(
                    &function.name,
                    binding(function.linkage),
                    SymbolKind::Func,
                    section,
                    offset,
                    code_len,
                );
                object.symbol_mut(symbol).visibility = visibility(function.visibility);
                scratch.copy_jobs.push((index, COPY_JOB_STUB, offset as usize));
                scratch.func_symbols.push(Some(symbol));
                scratch.func_sections.push(Some((section, offset, code_len)));
                continue;
            }
            let Some(code) = compiled.get(index) else {
                if !precompiled.is_empty()
                    && let Some(helper) = precompiled.get(&function.name)
                {
                    assert!(function.body.is_none(), "precompiled functions are declared without a body");
                    if helper.linkage == Linkage::Import && helper.code.is_empty() && helper.symbols.is_empty() {
                        scratch.func_symbols.push(None);
                        scratch.func_sections.push(None);
                        continue;
                    }
                    let helper_linkage = precompiled_definition_linkage(helper.linkage);
                    let section = match text_section {
                        Some(id) => id,
                        None => {
                            let id = sections.get_prefixed(&mut object, ".text", ".text", &function.name, SectionKind::Text, 16);
                            text_section = Some(id);
                            id
                        }
                    };
                    max_align = max_align.max(16);
                    let offset = align_up_u64(cursor, 16);
                    cursor = offset + helper.code.len() as u64;
                    if !helper.relocs.is_empty() {
                        any_relocs = true;
                        total_relocs += helper.relocs.len();
                    }
                    let symbol = if helper.symbols.is_empty() {
                        let symbol = object.define(
                            &function.name,
                            binding(helper_linkage),
                            SymbolKind::Func,
                            section,
                            offset,
                            helper.code.len() as u64,
                        );
                        object.symbol_mut(symbol).visibility = visibility(helper.visibility);
                        Some(symbol)
                    } else {
                        for extra in &helper.symbols {
                            let sym = object.define(
                                &extra.name,
                                binding(precompiled_definition_linkage(extra.linkage)),
                                SymbolKind::Func,
                                section,
                                offset + extra.offset,
                                extra.size,
                            );
                            object.symbol_mut(sym).visibility = visibility(extra.visibility);
                            precompiled_symbols.insert(extra.name.as_str(), sym);
                        }
                        None
                    };
                    let pre_idx = precompiled_sections.len() as u32;
                    precompiled_sections.push((section, offset, helper));
                    scratch.copy_jobs.push((index, pre_idx, offset as usize));
                    scratch.func_symbols.push(symbol);
                    scratch.func_sections.push(None);
                    continue;
                }
                scratch.func_symbols.push(None);
                scratch.func_sections.push(None);
                continue;
            };
            let align = code.align();
            if !align.is_power_of_two() || align > FUNCTION_ALIGN_BYTES_MAX {
                return Err(BackendError::BadCode {
                    symbol: function.name.clone(),
                    what: format!("alignment {align}"),
                });
            }
            let code_len = code.code().len() as u64;
            if !code.cfi().is_empty() {
                any_cfi = true;
            }
            if code.reloc_len() != 0 {
                any_relocs = true;
                total_relocs += code.reloc_len();
            }
            let section = match text_section {
                Some(id) => id,
                None => {
                    let id = sections.get_prefixed(&mut object, ".text", ".text", &function.name, SectionKind::Text, align);
                    text_section = Some(id);
                    id
                }
            };
            max_align = max_align.max(align);
            let offset = align_up_u64(cursor, align);
            cursor = offset + code_len;
            let symbol = object.define(
                &function.name,
                binding(function.linkage),
                SymbolKind::Func,
                section,
                offset,
                code_len,
            );
            object.symbol_mut(symbol).visibility = visibility(function.visibility);
            scratch.copy_jobs.push((index, COPY_JOB_COMPILED, offset as usize));
            scratch.func_symbols.push(Some(symbol));
            scratch.func_sections.push(Some((section, offset, code_len)));
        }
        if let Some(section) = text_section {
            let total_text = cursor as usize;
            let fill = if local_branches { 0xccu8 } else { 0u8 };
            let sec = object.section_mut(section);
            sec.align_bytes = sec.align_bytes.max(max_align);
            sec.relocations.reserve(total_relocs);
            sec.bytes.resize(total_text, fill);
            if threads > 1 && total_text >= PARALLEL_TEXT_MIN_BYTES && scratch.copy_jobs.len() >= 16 {
                let dst = SendMutPtr(sec.bytes.as_mut_ptr());
                let compiled_ref = &compiled;
                let pre_slice = precompiled_sections.as_slice();
                let jobs = scratch.copy_jobs.as_slice();
                scratch.copy_order.clear();
                scratch.copy_order.reserve(jobs.len());
                for (pos, &(index, pre_idx, _)) in jobs.iter().enumerate() {
                    let len = if pre_idx == COPY_JOB_STUB {
                        stub_bytes.len()
                    } else if pre_idx != COPY_JOB_COMPILED {
                        pre_slice[pre_idx as usize].2.code.len()
                    } else {
                        compiled_ref.get(index).expect("compiled function").code().len()
                    };
                    scratch.copy_order.push((pos, len));
                }
                scratch
                    .copy_order
                    .sort_unstable_by(|a, b| b.1.cmp(&a.1).then_with(|| a.0.cmp(&b.0)));
                let heavy_end = scratch.copy_order.partition_point(|&(_, len)| len >= 4096);
                let workers = threads.min(scratch.copy_order.len()).max(1);
                let heavy_next = PaddedAtomic {
                    value: AtomicUsize::new(0),
                };
                let tail_next = PaddedAtomic {
                    value: AtomicUsize::new(heavy_end),
                };
                let order_slice = scratch.copy_order.as_slice();
                let run_copy = |_worker_id: usize, _: bool| {
                    loop {
                        let pos = heavy_next.value.fetch_add(1, Ordering::Relaxed);
                        if pos >= heavy_end {
                            break;
                        }
                        let (index, pre_idx, offset) = jobs[order_slice[pos].0];
                        let src = if pre_idx == COPY_JOB_STUB {
                            stub_bytes
                        } else if pre_idx != COPY_JOB_COMPILED {
                            pre_slice[pre_idx as usize].2.code.as_slice()
                        } else {
                            compiled_ref.get(index).expect("compiled function").code()
                        };
                        if !src.is_empty() {
                            unsafe {
                                std::ptr::copy_nonoverlapping(src.as_ptr(), dst.as_ptr().add(offset), src.len());
                            }
                        }
                    }
                    loop {
                        let cur = tail_next.value.load(Ordering::Relaxed);
                        if cur >= order_slice.len() {
                            break;
                        }
                        let rem = order_slice.len() - cur;
                        let step = (rem / (workers * 2)).clamp(1, 32);
                        let start = tail_next.value.fetch_add(step, Ordering::Relaxed);
                        if start >= order_slice.len() {
                            break;
                        }
                        let stop = (start + step).min(order_slice.len());
                        for &(job_idx, _) in &order_slice[start..stop] {
                            let (index, pre_idx, offset) = jobs[job_idx];
                            let src = if pre_idx == COPY_JOB_STUB {
                                stub_bytes
                            } else if pre_idx != COPY_JOB_COMPILED {
                                pre_slice[pre_idx as usize].2.code.as_slice()
                            } else {
                                compiled_ref.get(index).expect("compiled function").code()
                            };
                            if !src.is_empty() {
                                unsafe {
                                    std::ptr::copy_nonoverlapping(src.as_ptr(), dst.as_ptr().add(offset), src.len());
                                }
                            }
                        }
                    }
                };
                worker_pool().run_scoped(workers, &run_copy);
            } else {
                for &(index, pre_idx, offset) in &scratch.copy_jobs {
                    let src = if pre_idx == COPY_JOB_STUB {
                        stub_bytes
                    } else if pre_idx != COPY_JOB_COMPILED {
                        precompiled_sections[pre_idx as usize].2.code.as_slice()
                    } else {
                        compiled.get(index).expect("compiled function").code()
                    };
                    if !src.is_empty() {
                        sec.bytes[offset..offset + src.len()].copy_from_slice(src);
                    }
                }
            }
        }
    } else {
        for (index, function) in module.funcs.iter().enumerate() {
            if enable_icf && scratch.icf.func_alias[index] as usize != index {
                scratch.func_symbols.push(None);
                scratch.func_sections.push(None);
                continue;
            }
            if enable_icf && scratch.icf.func_stub[index] != ICF_EMPTY {
                let align = compiled.get(index).map_or(stub_align, |code| stub_align.max(code.align()));
                if !align.is_power_of_two() || align > FUNCTION_ALIGN_BYTES_MAX {
                    return Err(BackendError::BadCode {
                        symbol: function.name.clone(),
                        what: format!("alignment {align}"),
                    });
                }
                let code_len = stub_bytes.len() as u64;
                any_relocs = true;
                let section = sections.get_prefixed(&mut object, ".text", ".text", &function.name, SectionKind::Text, align);
                let offset = if borrow_elf {
                    let sidx = section.index();
                    if borrowed_src.len() == sidx {
                        borrowed_src.push(BorrowedSrc::Stub);
                    } else {
                        if borrowed_src.len() < sidx {
                            borrowed_src.resize(sidx + 1, BorrowedSrc::None);
                        }
                        borrowed_src[sidx] = BorrowedSrc::Stub;
                    }
                    0
                } else {
                    object.append(section, stub_bytes, align)
                };
                let symbol = object.define(
                    &function.name,
                    binding(function.linkage),
                    SymbolKind::Func,
                    section,
                    offset,
                    code_len,
                );
                object.symbol_mut(symbol).visibility = visibility(function.visibility);
                scratch.func_symbols.push(Some(symbol));
                scratch.func_sections.push(Some((section, offset, code_len)));
                continue;
            }
            let Some(code) = compiled.get(index) else {
                if !precompiled.is_empty()
                    && let Some(helper) = precompiled.get(&function.name)
                {
                    assert!(function.body.is_none(), "precompiled functions are declared without a body");
                    if helper.linkage == Linkage::Import && helper.code.is_empty() && helper.symbols.is_empty() {
                        scratch.func_symbols.push(None);
                        scratch.func_sections.push(None);
                        continue;
                    }
                    let helper_linkage = precompiled_definition_linkage(helper.linkage);
                    let section = sections.get_prefixed(&mut object, ".text", ".text", &function.name, SectionKind::Text, 16);
                    let offset = if borrow_elf {
                        let sidx = section.index();
                        let val = BorrowedSrc::Precompiled(precompiled_sections.len() as u32);
                        if borrowed_src.len() == sidx {
                            borrowed_src.push(val);
                        } else {
                            if borrowed_src.len() < sidx {
                                borrowed_src.resize(sidx + 1, BorrowedSrc::None);
                            }
                            borrowed_src[sidx] = val;
                        }
                        0
                    } else {
                        object.append(section, &helper.code, 16)
                    };
                    let symbol = if helper.symbols.is_empty() {
                        let symbol = object.define(
                            &function.name,
                            binding(helper_linkage),
                            SymbolKind::Func,
                            section,
                            offset,
                            helper.code.len() as u64,
                        );
                        object.symbol_mut(symbol).visibility = visibility(helper.visibility);
                        Some(symbol)
                    } else {
                        for extra in &helper.symbols {
                            let sym = object.define(
                                &extra.name,
                                binding(precompiled_definition_linkage(extra.linkage)),
                                SymbolKind::Func,
                                section,
                                offset + extra.offset,
                                extra.size,
                            );
                            object.symbol_mut(sym).visibility = visibility(extra.visibility);
                            precompiled_symbols.insert(extra.name.as_str(), sym);
                        }
                        None
                    };
                    if !helper.relocs.is_empty() {
                        any_relocs = true;
                    }
                    precompiled_sections.push((section, offset, helper));
                    scratch.func_symbols.push(symbol);
                    scratch.func_sections.push(None);
                    continue;
                }
                scratch.func_symbols.push(None);
                scratch.func_sections.push(None);
                continue;
            };
            let align = code.align();
            if !align.is_power_of_two() || align > FUNCTION_ALIGN_BYTES_MAX {
                return Err(BackendError::BadCode {
                    symbol: function.name.clone(),
                    what: format!("alignment {align}"),
                });
            }
            let code_len = code.code().len() as u64;
            if !code.cfi().is_empty() {
                any_cfi = true;
            }
            if code.reloc_len() != 0 {
                any_relocs = true;
            }
            let section = sections.get_prefixed(&mut object, ".text", ".text", &function.name, SectionKind::Text, align);
            let offset = if borrow_elf {
                let sidx = section.index();
                let val = BorrowedSrc::Compiled(index as u32);
                if borrowed_src.len() == sidx {
                    borrowed_src.push(val);
                } else {
                    if borrowed_src.len() < sidx {
                        borrowed_src.resize(sidx + 1, BorrowedSrc::None);
                    }
                    borrowed_src[sidx] = val;
                }
                0
            } else if object.section(section).bytes.capacity() == 0
                && let Some(owned) = compiled.try_take_code(index)
            {
                let sec = object.section_mut(section);
                sec.align_bytes = sec.align_bytes.max(align);
                sec.bytes = owned;
                0
            } else {
                let bytes = compiled.get(index).expect("compiled function").code();
                object.append(section, bytes, align)
            };
            let symbol = object.define(
                &function.name,
                binding(function.linkage),
                SymbolKind::Func,
                section,
                offset,
                code_len,
            );
            if function.visibility != Visibility::Default {
                object.symbol_mut(symbol).visibility = visibility(function.visibility);
            }
            scratch.func_symbols.push(Some(symbol));
            scratch.func_sections.push(Some((section, offset, code_len)));
        }
    }
    if !precompiled_symbols.is_empty() {
        for (index, function) in module.funcs.iter().enumerate() {
            if scratch.func_symbols[index].is_none()
                && let Some(&symbol) = precompiled_symbols.get(function.name.as_str())
            {
                scratch.func_symbols[index] = Some(symbol);
            }
        }
    }

    scratch.data_symbols.clear();
    scratch.data_symbols.resize(module.datas.len(), None);
    scratch.data_sym_addends.clear();
    scratch.data_sym_addends.resize(module.datas.len(), 0);
    scratch.data_sections.clear();
    scratch.data_sections.resize(module.datas.len(), None);
    let mut merged_rodata_sym: Option<SymbolId> = None;
    let mut merged_relro_sym: Option<SymbolId> = None;
    let mut has_data_aliases = false;
    for &index in data_order.iter() {
        let data = &module.datas[DataId::new(index)];
        if enable_icf && scratch.icf.data_alias[index] as usize != index {
            continue;
        }
        let kind = if data.tls { SymbolKind::Tls } else { SymbolKind::Data };
        let Some(init) = &data.init else {
            continue;
        };
        if matches!(init, DataInit::Alias(_)) {
            has_data_aliases = true;
            continue;
        }
        let align = u64::from(data.align);
        let (prefix, section_kind) = match (init, data.tls, data.mutable) {
            (DataInit::Zeros(_), true, _) => (".tbss", SectionKind::TlsZeroFill),
            (DataInit::Bytes { .. }, true, _) => (".tdata", SectionKind::TlsData),
            (DataInit::Zeros(_), false, true) => (".bss", SectionKind::ZeroFill),
            (DataInit::Zeros(_), false, false) => (".rodata", SectionKind::ReadOnly),
            (DataInit::Bytes { .. }, false, true) => (".data", SectionKind::Data),
            (DataInit::Bytes { relocs, .. }, false, false) if !relocs.is_empty() => (".data.rel.ro", SectionKind::ReadOnlyRelocated),
            (DataInit::Bytes { bytes, .. }, false, false)
                if merge_strings
                    && is_elf
                    && data.section.is_none()
                    && data.linkage == Linkage::Local
                    && data.align <= 1
                    && data.name.starts_with(ICF_ALLOC_PREFIX)
                    && is_mergeable_cstring(bytes) =>
            {
                (".rodata.str1.1", SectionKind::ReadOnlyStrings)
            }
            (DataInit::Bytes { .. }, false, false) => (".rodata", SectionKind::ReadOnly),
            (DataInit::Alias(_), _, _) => unreachable!(),
        };
        let custom = data.section.as_deref();
        let section_kind = match custom {
            None => section_kind,
            Some(name) if name == ".init_array" || name.starts_with(".init_array.") => SectionKind::InitArray,
            Some(name) if name == ".fini_array" || name.starts_with(".fini_array.") => SectionKind::FiniArray,
            Some(name) if name.contains("__mod_init_func") => SectionKind::InitArray,
            Some(name) if name.contains("__mod_term_func") => SectionKind::FiniArray,
            Some(name) if section_kind.is_zero_fill() => {
                if custom_section_is_zero_fill(target, name) {
                    section_kind
                } else if data.tls {
                    SectionKind::TlsData
                } else {
                    SectionKind::Data
                }
            }
            Some(_) => section_kind,
        };
        let merge_local_data = !merged
            && is_elf
            && custom.is_none()
            && data.linkage == Linkage::Local
            && align <= 64
            && match (section_kind, init) {
                (SectionKind::ReadOnly, _) => true,
                (SectionKind::ReadOnlyRelocated, DataInit::Bytes { relocs, .. }) => relocs.iter().all(|r| {
                    matches!(
                        r.target,
                        SymbolRef::Data(d)
                            if module.datas[d].linkage == Linkage::Local
                                && module.datas[d].init.is_some()
                    )
                }),
                _ => false,
            };
        let section = match custom {
            None if merge_local_data => sections.get_merged(&mut object, prefix, section_kind, align),
            None => sections.get_prefixed(&mut object, prefix, prefix, &data.name, section_kind, align),
            Some(name) => sections.get_named(&mut object, name, section_kind, align),
        };
        let offset = match init {
            DataInit::Zeros(size) if section_kind.is_zero_fill() => object.reserve_zero_fill(section, *size, align),
            DataInit::Zeros(size) => object.append_zeros(section, *size, align),
            DataInit::Bytes { .. } if borrow_elf && !merge_local_data => {
                let sidx = section.index();
                let val = BorrowedSrc::Data(index as u32);
                if borrowed_src.len() == sidx {
                    borrowed_src.push(val);
                } else {
                    if borrowed_src.len() < sidx {
                        borrowed_src.resize(sidx + 1, BorrowedSrc::None);
                    }
                    borrowed_src[sidx] = val;
                }
                0
            }
            DataInit::Bytes { bytes, .. } => object.append(section, bytes, align),
            DataInit::Alias(_) => unreachable!(),
        };
        let anon_merged = merge_local_data
            && (data.name.starts_with("__front_d_") || data.name.starts_with(ICF_ALLOC_PREFIX))
            && matches!(section_kind, SectionKind::ReadOnly | SectionKind::ReadOnlyRelocated);
        if anon_merged {
            let slot = if section_kind == SectionKind::ReadOnly {
                &mut merged_rodata_sym
            } else {
                &mut merged_relro_sym
            };
            let base_sym = *slot.get_or_insert_with(|| {
                let nm = if section_kind == SectionKind::ReadOnly {
                    ".L__rodata"
                } else {
                    ".L__data_rel_ro"
                };
                object.define(nm, Binding::Local, SymbolKind::Data, section, 0, 0)
            });
            scratch.data_symbols[index] = Some(base_sym);
            scratch.data_sym_addends[index] = offset as i64;
        } else {
            let symbol = object.define(&data.name, binding(data.linkage), kind, section, offset, init.size());
            object.symbol_mut(symbol).visibility = visibility(data.visibility);
            scratch.data_symbols[index] = Some(symbol);
        }
        scratch.data_sections[index] = Some((section, offset));
    }
    if has_data_aliases {
        for &index in data_order.iter() {
            let data = &module.datas[DataId::new(index)];
            if !matches!(data.init, Some(DataInit::Alias(_))) {
                continue;
            }
            let target = module.resolve_data_alias(nanorust_ir::DataId::new(index));
            let canon = if enable_icf {
                scratch.icf.data_alias[target.index()] as usize
            } else {
                target.index()
            };
            let Some((section, offset)) = scratch.data_sections[canon] else {
                continue;
            };
            let size = module.datas[DataId::new(canon)].init.as_ref().map_or(0, DataInit::size);
            let kind = if data.tls { SymbolKind::Tls } else { SymbolKind::Data };
            let symbol = object.define(&data.name, binding(data.linkage), kind, section, offset, size);
            object.symbol_mut(symbol).visibility = visibility(data.visibility);
            scratch.data_symbols[index] = Some(symbol);
            scratch.data_sections[index] = Some((section, offset));
        }
    }

    scratch.externs.clear();
    scratch.extern_symbols.clear();
    scratch.slab_extern_names.clear();
    scratch.slab_extern_offsets.clear();
    scratch.slab_extern_syms.clear();
    let use_slab_externs = !enable_icf && precompiled_sections.is_empty() && matches!(compiled, CompiledSlice::Slabs { .. });
    if use_slab_externs {
        if (any_relocs || any_cfi)
            && let CompiledSlice::Slabs { slabs, .. } = &compiled
        {
            for slab in slabs.iter() {
                for &name in &slab.extern_names {
                    if !scratch.slab_extern_names.contains(&name) {
                        scratch.slab_extern_names.push(name);
                    }
                }
            }
            if !scratch.slab_extern_names.is_empty() {
                if scratch.slab_extern_names.len() > 1 {
                    scratch.slab_extern_names.sort_unstable();
                }
                let ext_len = scratch.slab_extern_names.len();
                let mut lengths = [0u64; EXTERN_LENGTH_WORDS];
                let mut long_names = false;
                for &name in &scratch.slab_extern_names {
                    let nlen = name.len();
                    match lengths.get_mut(nlen / 64) {
                        Some(word) => *word |= 1 << (nlen % 64),
                        None => long_names = true,
                    }
                }
                let may_extern = |name: &str| {
                    lengths
                        .get(name.len() / 64)
                        .map_or(long_names, |word| word >> (name.len() % 64) & 1 != 0)
                };
                scratch.matched.clear();
                scratch.matched.resize(ext_len, None);
                let functions = module
                    .funcs
                    .iter()
                    .map(|function| function.name.as_str())
                    .zip(scratch.func_symbols.iter());
                let statics = module.datas.iter().map(|data| data.name.as_str()).zip(scratch.data_symbols.iter());
                for (name, symbol) in functions.chain(statics) {
                    let Some(symbol) = *symbol else {
                        continue;
                    };
                    if !may_extern(name) {
                        continue;
                    }
                    if let Ok(at) = scratch.slab_extern_names.binary_search(&name) {
                        scratch.matched[at] = scratch.matched[at].or(Some(symbol));
                    }
                }
                scratch.extern_symbols.reserve(ext_len);
                for (ei, &name) in scratch.slab_extern_names.iter().enumerate() {
                    let sym = scratch.matched[ei].unwrap_or_else(|| object.import(name, SymbolKind::Func));
                    scratch.extern_symbols.push(sym);
                }
                scratch.slab_extern_offsets.reserve(slabs.len());
                for slab in slabs.iter() {
                    scratch.slab_extern_offsets.push(scratch.slab_extern_syms.len());
                    for &name in &slab.extern_names {
                        let at = scratch.slab_extern_names.binary_search(&name).expect("pre-resolved slab extern");
                        scratch.slab_extern_syms.push(scratch.extern_symbols[at]);
                    }
                }
            }
        }
    } else {
        if (any_relocs || any_cfi) && (!icf_scanned || !scratch.icf.externs.is_empty() || !precompiled_sections.is_empty()) {
            for index in 0..compiled.len() {
                if enable_icf && (scratch.icf.func_alias[index] as usize != index || scratch.icf.func_stub[index] != ICF_EMPTY) {
                    continue;
                }
                let Some(code) = compiled.get(index) else {
                    continue;
                };
                if !code.may_have_extern() {
                    continue;
                }
                for ri in 0..code.reloc_len() {
                    let (_, _, target, _) = code.reloc_at(ri);
                    if let TargetRef::Extern(name) = target {
                        scratch.externs.insert(name);
                    }
                }
                if !code.cfi().is_empty()
                    && let Some(TargetRef::Extern(name)) = code.personality()
                {
                    scratch.externs.insert(name);
                }
            }
            for (_, _, helper) in &precompiled_sections {
                for reloc in &helper.relocs {
                    scratch.externs.insert(reloc.symbol.as_str());
                }
            }
        }
        if !scratch.externs.is_empty() {
            let ext_len = scratch.externs.len();
            let mut lengths = [0u64; EXTERN_LENGTH_WORDS];
            let mut long_names = false;
            for ei in 0..ext_len {
                let nlen = scratch.externs.name_at(ei).len();
                match lengths.get_mut(nlen / 64) {
                    Some(word) => *word |= 1 << (nlen % 64),
                    None => long_names = true,
                }
            }
            let may_extern = |name: &str| {
                lengths
                    .get(name.len() / 64)
                    .map_or(long_names, |word| word >> (name.len() % 64) & 1 != 0)
            };
            scratch.matched.clear();
            scratch.matched.resize(ext_len, None);
            let functions = module
                .funcs
                .iter()
                .map(|function| function.name.as_str())
                .zip(scratch.func_symbols.iter());
            let statics = module.datas.iter().map(|data| data.name.as_str()).zip(scratch.data_symbols.iter());
            for (name, symbol) in functions.chain(statics) {
                let Some(symbol) = *symbol else {
                    continue;
                };
                if !may_extern(name) {
                    continue;
                }
                if let Some(at) = scratch.externs.get(name) {
                    scratch.matched[at] = scratch.matched[at].or(Some(symbol));
                }
            }
            for (&name, &symbol) in &precompiled_symbols {
                if !may_extern(name) {
                    continue;
                }
                if let Some(at) = scratch.externs.get(name) {
                    scratch.matched[at] = scratch.matched[at].or(Some(symbol));
                }
            }
            scratch.extern_symbols.reserve(ext_len);
            for ei in 0..ext_len {
                let found = scratch.matched[ei];
                let sym = found.unwrap_or_else(|| object.import(scratch.externs.name_at(ei), SymbolKind::Func));
                scratch.extern_symbols.push(sym);
            }
        }
    }

    for &(section, base, helper) in &precompiled_sections {
        for reloc in &helper.relocs {
            assert!(reloc.offset + 4 <= helper.code.len() as u64);
            let symbol = scratch.extern_symbols[scratch.externs.get(reloc.symbol.as_str()).expect("precompiled extern")];
            let relocation = Relocation {
                offset_bytes: base + reloc.offset,
                symbol,
                addend: reloc.addend,
                kind: reloc.kind,
            };
            object.add_relocation(section, relocation);
        }
    }

    let remap_symbol = |target: SymbolRef, func_alias: &[u32], data_alias: &[u32]| -> SymbolRef {
        match target {
            SymbolRef::Func(f) => SymbolRef::Func(FuncId(func_alias[f.index()])),
            SymbolRef::Data(d) => SymbolRef::Data(nanorust_ir::DataId(data_alias[d.index()])),
        }
    };

    let skip_merged_addend = merged && local_branches && nanorust_sim_core::armed(nanorust_sim_core::Canary::MergedBranchSkipsAddend);

    let mut name_buf = [0u8; 48];
    scratch.icf.local_aliases.clear();
    if any_relocs {
        for index in 0..compiled.len() {
            let Some((section, base, _)) = scratch.func_sections[index] else {
                continue;
            };
            let stub_rep = if enable_icf { scratch.icf.func_stub[index] } else { ICF_EMPTY };
            if stub_rep != ICF_EMPTY {
                let rep = stub_rep as usize;
                if local_branches {
                    if merged
                        && let Some((callee_section, callee_base, _)) = scratch.func_sections[rep]
                        && callee_section == section
                        && let Ok(value) = i32::try_from(callee_base as i64 - 4 - (base + 1) as i64)
                    {
                        let at = (base + 1) as usize;
                        let value = if skip_merged_addend { value + 4 } else { value };
                        object.section_mut(section).bytes[at..at + 4].copy_from_slice(&value.to_le_bytes());
                        continue;
                    }
                    let (symbol, kind) = if is_elf {
                        let sym = if module.funcs[FuncId::new(rep)].linkage == Linkage::Local {
                            scratch.func_symbols[rep].expect("stub target defined")
                        } else {
                            if scratch.icf.local_aliases.is_empty() {
                                scratch.icf.local_aliases.resize(module.funcs.len(), None);
                            }
                            *scratch.icf.local_aliases[rep].get_or_insert_with(|| {
                                let (rep_sec, rep_off, _) = scratch.func_sections[rep].expect("stub target section");
                                let nm = format_indexed_name(".L__icf.", rep, &mut name_buf);
                                object.define(nm, Binding::Local, SymbolKind::Func, rep_sec, rep_off, 0)
                            })
                        };
                        (sym, RelocKind::Pc32)
                    } else {
                        (scratch.func_symbols[rep].expect("stub target defined"), RelocKind::X86Plt32)
                    };
                    object.add_relocation(
                        section,
                        Relocation {
                            offset_bytes: base + 1,
                            symbol,
                            addend: -4,
                            kind,
                        },
                    );
                } else {
                    let symbol = if is_elf && module.funcs[FuncId::new(rep)].linkage != Linkage::Local {
                        if scratch.icf.local_aliases.is_empty() {
                            scratch.icf.local_aliases.resize(module.funcs.len(), None);
                        }
                        *scratch.icf.local_aliases[rep].get_or_insert_with(|| {
                            let (rep_sec, rep_off, _) = scratch.func_sections[rep].expect("stub target section");
                            let nm = format_indexed_name(".L__icf.", rep, &mut name_buf);
                            object.define(nm, Binding::Local, SymbolKind::Func, rep_sec, rep_off, 0)
                        })
                    } else {
                        scratch.func_symbols[rep].expect("stub target defined")
                    };
                    object.add_relocation(
                        section,
                        Relocation {
                            offset_bytes: base,
                            symbol,
                            addend: 0,
                            kind: RelocKind::A64Jump26,
                        },
                    );
                }
                continue;
            }
            let Some(code) = compiled.get(index) else {
                continue;
            };
            let rlen = code.reloc_len();
            if rlen == 0 {
                continue;
            }
            if !merged && !enable_icf {
                if let FuncRef::Slab { slab, func, slab_idx } = code {
                    let raw = &slab.relocs[func.reloc_start as usize..(func.reloc_start + func.reloc_len) as usize];
                    let slab_ext_base = if use_slab_externs && !scratch.slab_extern_offsets.is_empty() {
                        scratch.slab_extern_offsets[slab_idx as usize]
                    } else {
                        0
                    };
                    let mut relocs_out = std::mem::take(&mut object.section_mut(section).relocations);
                    relocs_out.reserve(raw.len());
                    for r in raw {
                        let (symbol, extra_addend) = match r.target {
                            SlabTarget::Func(fi) => {
                                let fi = fi as usize;
                                let sym = match unsafe { *scratch.func_symbols.get_unchecked(fi) } {
                                    Some(sym) => sym,
                                    None => {
                                        let sym = object.import(&module.funcs.raw[fi].name, SymbolKind::Func);
                                        scratch.func_symbols[fi] = Some(sym);
                                        sym
                                    }
                                };
                                (sym, 0)
                            }
                            SlabTarget::Data(di) => {
                                let di = di as usize;
                                let sym = match unsafe { *scratch.data_symbols.get_unchecked(di) } {
                                    Some(sym) => sym,
                                    None => {
                                        let declared = &module.datas.raw[di];
                                        let kind = if declared.tls { SymbolKind::Tls } else { SymbolKind::Data };
                                        let sym = object.import(&declared.name, kind);
                                        scratch.data_symbols[di] = Some(sym);
                                        sym
                                    }
                                };
                                (sym, unsafe { *scratch.data_sym_addends.get_unchecked(di) })
                            }
                            SlabTarget::Extern(ei) => {
                                let sym = if use_slab_externs {
                                    unsafe { *scratch.slab_extern_syms.get_unchecked(slab_ext_base + ei as usize) }
                                } else {
                                    let name = slab.extern_names[ei as usize];
                                    scratch.extern_symbols[scratch.externs.get(name).expect("code extern")]
                                };
                                (sym, 0)
                            }
                        };
                        relocs_out.push(Relocation {
                            offset_bytes: u64::from(r.offset),
                            symbol,
                            addend: r.addend + extra_addend,
                            kind: r.kind,
                        });
                    }
                    object.section_mut(section).relocations = relocs_out;
                    continue;
                }
                object.section_mut(section).relocations.reserve(rlen);
                for ri in 0..rlen {
                    let (reloc_offset, reloc_kind, reloc_target, reloc_addend) = code.reloc_at(ri);
                    let (symbol, extra_addend) = match reloc_target {
                        TargetRef::Symbol(SymbolRef::Func(f)) => {
                            let fi = f.index();
                            let sym = match scratch.func_symbols[fi] {
                                Some(s) => s,
                                None => {
                                    let s = object.import(&module.funcs.raw[fi].name, SymbolKind::Func);
                                    scratch.func_symbols[fi] = Some(s);
                                    s
                                }
                            };
                            (sym, 0)
                        }
                        TargetRef::Symbol(SymbolRef::Data(d)) => {
                            let di = d.index();
                            let sym = match scratch.data_symbols[di] {
                                Some(s) => s,
                                None => {
                                    let declared = &module.datas.raw[di];
                                    let kind = if declared.tls { SymbolKind::Tls } else { SymbolKind::Data };
                                    let s = object.import(&declared.name, kind);
                                    scratch.data_symbols[di] = Some(s);
                                    s
                                }
                            };
                            (sym, scratch.data_sym_addends[di])
                        }
                        TargetRef::Extern(name) => {
                            let sym = if use_slab_externs {
                                let at = scratch.slab_extern_names.binary_search(&name).expect("code extern");
                                scratch.extern_symbols[at]
                            } else {
                                scratch.extern_symbols[scratch.externs.get(name).expect("code extern")]
                            };
                            (sym, 0)
                        }
                    };
                    object.section_mut(section).relocations.push(Relocation {
                        offset_bytes: reloc_offset,
                        symbol,
                        addend: reloc_addend + extra_addend,
                        kind: reloc_kind,
                    });
                }
                continue;
            }
            if !merged {
                object.section_mut(section).relocations.reserve(rlen);
            }
            for ri in 0..rlen {
                let (reloc_offset, reloc_kind, reloc_target, reloc_addend) = code.reloc_at(ri);
                if matches!(reloc_kind, RelocKind::X86Plt32 | RelocKind::A64Call26 | RelocKind::A64Jump26)
                    && let TargetRef::Symbol(SymbolRef::Func(raw_callee)) = reloc_target
                {
                    let alias = if enable_icf {
                        scratch.icf.func_alias[raw_callee.index()] as usize
                    } else {
                        raw_callee.index()
                    };
                    let stub_rep = if enable_icf { scratch.icf.func_stub[alias] } else { ICF_EMPTY };
                    if stub_rep != ICF_EMPTY && module.funcs[FuncId::new(alias)].linkage != Linkage::Weak {
                        let rep = stub_rep as usize;
                        if merged
                            && local_branches
                            && reloc_kind == RelocKind::X86Plt32
                            && let Some((callee_section, callee_base, _)) = scratch.func_sections[rep]
                            && callee_section == section
                            && let Ok(value) = i32::try_from(callee_base as i64 + reloc_addend - (base + reloc_offset) as i64)
                        {
                            let at = (base + reloc_offset) as usize;
                            let value = if skip_merged_addend { value - reloc_addend as i32 } else { value };
                            object.section_mut(section).bytes[at..at + 4].copy_from_slice(&value.to_le_bytes());
                            continue;
                        }
                        let symbol = if is_elf && module.funcs[FuncId::new(rep)].linkage != Linkage::Local {
                            if scratch.icf.local_aliases.is_empty() {
                                scratch.icf.local_aliases.resize(module.funcs.len(), None);
                            }
                            *scratch.icf.local_aliases[rep].get_or_insert_with(|| {
                                let (rep_sec, rep_off, _) = scratch.func_sections[rep].expect("stub target section");
                                let nm = format_indexed_name(".L__icf.", rep, &mut name_buf);
                                object.define(nm, Binding::Local, SymbolKind::Func, rep_sec, rep_off, 0)
                            })
                        } else {
                            scratch.func_symbols[rep].expect("stub target defined")
                        };
                        let kind =
                            if is_elf && reloc_kind == RelocKind::X86Plt32 && module.funcs[FuncId::new(rep)].linkage != Linkage::Local {
                                RelocKind::Pc32
                            } else {
                                reloc_kind
                            };
                        object.add_relocation(
                            section,
                            Relocation {
                                offset_bytes: base + reloc_offset,
                                symbol,
                                addend: reloc_addend,
                                kind,
                            },
                        );
                        continue;
                    }
                }
                if merged
                    && local_branches
                    && matches!(reloc_kind, RelocKind::X86Plt32 | RelocKind::Pc32)
                    && let TargetRef::Symbol(SymbolRef::Func(callee)) = reloc_target
                    && let callee = if enable_icf {
                        FuncId(scratch.icf.func_alias[callee.index()])
                    } else {
                        callee
                    }
                    && module.funcs[callee].linkage == Linkage::Local
                    && let Some((callee_section, callee_base, _)) = scratch.func_sections[callee.index()]
                    && callee_section == section
                    && let Ok(value) = i32::try_from(callee_base as i64 + reloc_addend - (base + reloc_offset) as i64)
                {
                    let at = (base + reloc_offset) as usize;
                    let value = if skip_merged_addend { value - reloc_addend as i32 } else { value };
                    object.section_mut(section).bytes[at..at + 4].copy_from_slice(&value.to_le_bytes());
                    continue;
                }
                let (symbol, extra_addend) = match reloc_target {
                    TargetRef::Symbol(target) => {
                        let mapped = if enable_icf {
                            remap_symbol(target, &scratch.icf.func_alias, &scratch.icf.data_alias)
                        } else {
                            target
                        };
                        let add = match mapped {
                            SymbolRef::Data(d) => scratch.data_sym_addends[d.index()],
                            SymbolRef::Func(_) => 0,
                        };
                        (
                            resolve(&mut object, module, &mut scratch.func_symbols, &mut scratch.data_symbols, mapped),
                            add,
                        )
                    }
                    TargetRef::Extern(name) => {
                        let sym = if use_slab_externs {
                            let at = scratch.slab_extern_names.binary_search(&name).expect("code extern");
                            scratch.extern_symbols[at]
                        } else {
                            scratch.extern_symbols[scratch.externs.get(name).expect("code extern")]
                        };
                        (sym, 0)
                    }
                };
                let relocation = Relocation {
                    offset_bytes: base + reloc_offset,
                    symbol,
                    addend: reloc_addend + extra_addend,
                    kind: reloc_kind,
                };
                object.add_relocation(section, relocation);
            }
        }
    }

    if any_cfi {
        for index in 0..compiled.len() {
            if enable_icf && (scratch.icf.func_alias[index] as usize != index || scratch.icf.func_stub[index] != ICF_EMPTY) {
                continue;
            }
            let Some((_, _, code_len)) = scratch.func_sections[index] else {
                continue;
            };
            let Some(code) = compiled.get(index) else {
                continue;
            };
            let cfi_slice = code.cfi();
            if cfi_slice.is_empty() {
                continue;
            }
            let call_sites = code.call_sites();
            let personality_target = code.personality();
            let personality = personality_target.map(|target| match target {
                TargetRef::Symbol(target) => {
                    let mapped = if enable_icf {
                        remap_symbol(target, &scratch.icf.func_alias, &scratch.icf.data_alias)
                    } else {
                        target
                    };
                    resolve(&mut object, module, &mut scratch.func_symbols, &mut scratch.data_symbols, mapped)
                }
                TargetRef::Extern(name) => {
                    if use_slab_externs {
                        let at = scratch.slab_extern_names.binary_search(&name).expect("personality extern");
                        scratch.extern_symbols[at]
                    } else {
                        scratch.extern_symbols[scratch.externs.get(name).expect("personality extern")]
                    }
                }
            });
            let lsda = if call_sites.is_empty() {
                None
            } else {
                let section = if is_elf {
                    sections.get_merged(&mut object, ".gcc_except_table", SectionKind::ReadOnly, 4)
                } else {
                    let name = &module.funcs[FuncId::new(index)].name;
                    sections.get_prefixed(
                        &mut object,
                        ".gcc_except_table",
                        ".gcc_except_table",
                        name,
                        SectionKind::ReadOnly,
                        4,
                    )
                };
                let offset = object.append(section, &[], 4);
                let bytes = &mut object.section_mut(section).bytes;
                nanorust_object::unwind::lsda_into(call_sites, bytes);
                let size_bytes = bytes.len() as u64 - offset;
                let nm = format_indexed_name("__nanorust_lsda.", index, &mut name_buf);
                Some(object.define(nm, Binding::Local, SymbolKind::Data, section, offset, size_bytes))
            };
            let function_sym = scratch.func_symbols[index].expect("compiled functions are defined");
            if borrow_elf {
                object.add_frame_slice(function_sym, code_len, cfi_slice, personality, lsda);
            } else if let Some(owned_cfi) = compiled.try_take_cfi(index) {
                object.add_frame(Frame {
                    function: function_sym,
                    size_bytes: code_len,
                    cfi: owned_cfi,
                    personality,
                    lsda,
                });
            } else {
                let cfi_slice = compiled.get(index).expect("compiled").cfi();
                object.add_frame_slice(function_sym, code_len, cfi_slice, personality, lsda);
            }
        }
    }

    for &index in data_order.iter() {
        let data = &module.datas[DataId::new(index)];
        let (Some(DataInit::Bytes { relocs, .. }), Some((section, base))) = (&data.init, scratch.data_sections[index]) else {
            continue;
        };
        if relocs.is_empty() {
            continue;
        }
        object.section_mut(section).relocations.reserve(relocs.len());
        for reloc in relocs {
            let mapped = if enable_icf {
                remap_symbol(reloc.target, &scratch.icf.func_alias, &scratch.icf.data_alias)
            } else {
                reloc.target
            };
            let extra_addend = match mapped {
                SymbolRef::Data(d) => scratch.data_sym_addends[d.index()],
                SymbolRef::Func(_) => 0,
            };
            let relocation = Relocation {
                offset_bytes: base + u64::from(reloc.offset),
                symbol: resolve(&mut object, module, &mut scratch.func_symbols, &mut scratch.data_symbols, mapped),
                addend: reloc.addend + extra_addend,
                kind: RelocKind::Abs64,
            };
            object.add_relocation(section, relocation);
        }
    }

    for &(name, bytes) in extra {
        let section = object.add_section(name, SectionKind::Unallocated, 1);
        object.append(section, bytes, 1);
    }
    if is_elf {
        let borrowed: Vec<Option<&[u8]>> = if borrow_elf {
            borrowed_src
                .iter()
                .map(|&src| match src {
                    BorrowedSrc::None => None,
                    BorrowedSrc::Compiled(idx) => Some(compiled.get(idx as usize).expect("compiled function").code()),
                    BorrowedSrc::Data(idx) => match &module.datas.raw[idx as usize].init {
                        Some(DataInit::Bytes { bytes, .. }) => Some(bytes.as_slice()),
                        _ => None,
                    },
                    BorrowedSrc::Stub => Some(stub_bytes),
                    BorrowedSrc::Precompiled(pidx) => Some(precompiled_sections[pidx as usize].2.code.as_slice()),
                })
                .collect()
        } else {
            Vec::new()
        };
        let run_par = |w: usize, work: &(dyn Fn(usize, usize) + Sync)| {
            worker_pool().run_scoped(w, &|wid, _| work(wid, w));
        };
        let par_opt: Option<nanorust_object::ParallelRunner<'_>> = if threads > 1 { Some(&run_par) } else { None };
        let result = if validate_object {
            object.write_elf_borrowed_parallel(&borrowed, threads, par_opt)
        } else {
            object.write_elf_borrowed_parallel_unchecked(&borrowed, threads, par_opt)
        }
        .map_err(BackendError::Object);
        if object.sections.len() <= OBJECT_SCRATCH_MAX_SECTIONS {
            scratch.object = Some(object);
        }
        result
    } else {
        object.into_bytes().map_err(BackendError::Object)
    }
}
