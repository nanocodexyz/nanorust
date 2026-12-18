use crate::check::{Coerce, IterChain, IterStage, Res, Typeck, parse_int};
use crate::layout::{layout, pass_of};
use crate::syn::Src;
use crate::ty::{K, Ty, Tys};
use crate::world::{CaptureMode, ClosureKind, ConstVal, DefKind, Encoding, Layout, NONE, Pass, Prim, Repr, Scalar, StdInitKind, World};
use crate::{Error, R, unsupported};
use nanorust_ir::{
    AbiParam, BinaryOp, Block, CastOp, Data, DataInit, FastMap, FastSet, FloatCC, FuncId, FunctionBuilder, FunctionBuilderScratch, IntCC,
    Linkage, MemFlags, Module, OverflowOp, ParamKind, Reloc, Signature, StackSlot, SymbolRef, Type, UnaryOp, Value, Variable, Visibility,
};
use nanorust_syntax::{N, T};

#[path = "stdlib.rs"]
mod stdlib;
#[path = "stdlib_btree.rs"]
mod stdlib_btree;
#[path = "stdlib_iter_fmt.rs"]
mod stdlib_iter_fmt;
#[path = "stdlib_sync_map.rs"]
mod stdlib_sync_map;

#[derive(Clone, Copy, Debug)]
pub enum V {
    Scalar(Value),
    Pair(Value, Value),
    Mem(Value),
    Zst,
}

#[derive(Clone, Copy, Debug)]
pub enum Place {
    Var(Variable),
    Imm(Value),
    ImmPair(Value, Value),
    Mem(Value, Option<Value>),
    Zst,
}

#[derive(Clone, Debug)]
pub struct FnAbi {
    pub can_unwind: bool,
    pub func: FuncId,
    pub args: Vec<Pass>,
    pub ret: Pass,
    pub sig: Signature,
    pub arg_casts: Vec<Vec<(u64, Type)>>,
    pub ret_cast: Vec<(u64, Type)>,
}

pub struct Ctx {
    pub fns: FastMap<u32, std::sync::Arc<FnAbi>>,
    pub mono_fns: FastMap<(u32, Ty), std::sync::Arc<FnAbi>>,
    pub closure_fns: FastMap<(u32, Ty), std::sync::Arc<FnAbi>>,
    pub mono_queue: Vec<(u32, Vec<Ty>, std::sync::Arc<FnAbi>)>,
    pub crate_name: String,
    pub allow_cold_mono: bool,
    pub allow_extern_import: bool,
    pub unresolved_extern_calls: usize,
    pub unresolved_extern_counts: std::collections::BTreeMap<String, usize>,
    pub imports: FastMap<String, FuncId>,
    pub datas: FastMap<Vec<u8>, nanorust_ir::DataId>,
    pub location_datas: FastMap<(u32, u32, u32), nanorust_ir::DataId>,
    pub vtables: FastMap<(Ty, u32), nanorust_ir::DataId>,
    pub ext_allocs: FastMap<(u16, u32), nanorust_ir::DataId>,
    pub statics: FastMap<u32, nanorust_ir::DataId>,
    pub ctor_fns: FastMap<(u32, Ty), FuncId>,
    pub fn_by_name: FastMap<String, FuncId>,
    pub precompiled: std::collections::BTreeMap<String, nanorust_backend::Precompiled>,
    pub drop_glue_started: std::collections::BTreeSet<String>,
    pub drop_glue_failed: std::collections::BTreeSet<String>,
    pub drop_cache: Vec<u8>,
    pub drop_inline_cache: FastMap<Ty, bool>,
    pub drop_guard_cache: FastMap<Ty, bool>,
    pub drop_glue_cache: FastMap<(Ty, bool), Option<FuncId>>,
    pub file_names: Vec<String>,
    pub file_line_starts: std::sync::Arc<Vec<Vec<u32>>>,
    pub file_path_datas: Vec<Option<nanorust_ir::DataId>>,
    pub has_rust_alloc: Option<bool>,
    pub sysroot_rt_syms: FastMap<String, Option<(String, Signature)>>,
    pub ext_hasher_map_cache: FastMap<Ty, Option<ExtHasherMapLayout>>,
    pub(crate) addr_taken_cache: FastMap<u32, AddrTakenCache>,
}

pub(crate) struct AddrTakenCache {
    pub(crate) addr_taken: Vec<bool>,
    pub(crate) local_mutated: Vec<bool>,
    pub(crate) local_binds: Vec<u8>,
    pub(crate) partial_locals: Vec<u32>,
    pub(crate) partial_prefixes: Vec<(u32, FieldPath)>,
}

#[derive(Clone, Copy)]
pub struct ExtHasherMapLayout {
    pub k_ty: Ty,
    pub v_ty: Ty,
    pub h_ty: Ty,
    pub k_off: u64,
    pub v_off: u64,
    pub kv_size: u64,
    pub kv_align: u64,
    pub ctrl_off: u64,
    pub mask_off: u64,
    pub growth_off: u64,
    pub items_off: u64,
}

pub fn build_line_starts(source: &str) -> Vec<u32> {
    let bytes = source.as_bytes();
    let mut starts = Vec::with_capacity(bytes.len() / 40 + 2);
    starts.push(0);
    let mut i = 0usize;
    let len = bytes.len();
    #[cfg(target_arch = "x86_64")]
    {
        use std::arch::x86_64::{_mm_cmpeq_epi8, _mm_loadu_si128, _mm_movemask_epi8, _mm_set1_epi8};
        unsafe {
            let nl = _mm_set1_epi8(b'\n' as i8);
            while i + 16 <= len {
                let chunk = _mm_loadu_si128(bytes.as_ptr().add(i) as *const _);
                let mut mask = _mm_movemask_epi8(_mm_cmpeq_epi8(chunk, nl)) as u32;
                while mask != 0 {
                    let bit = mask.trailing_zeros() as usize;
                    starts.push((i + bit + 1) as u32);
                    mask &= mask - 1;
                }
                i += 16;
            }
        }
    }
    while i < len {
        if bytes[i] == b'\n' {
            starts.push((i + 1) as u32);
        }
        i += 1;
    }
    starts
}

impl Ctx {
    pub fn new(file_names: Vec<String>) -> Ctx {
        let file_count = file_names.len();
        Ctx {
            fns: FastMap::default(),
            mono_fns: FastMap::default(),
            closure_fns: FastMap::default(),
            mono_queue: Vec::new(),
            crate_name: String::new(),
            allow_cold_mono: false,
            allow_extern_import: false,
            unresolved_extern_calls: 0,
            unresolved_extern_counts: std::collections::BTreeMap::new(),
            imports: FastMap::default(),
            datas: FastMap::default(),
            location_datas: FastMap::default(),
            vtables: FastMap::default(),
            ext_allocs: FastMap::default(),
            statics: FastMap::default(),
            ctor_fns: FastMap::default(),
            fn_by_name: FastMap::default(),
            precompiled: std::collections::BTreeMap::new(),
            drop_glue_started: std::collections::BTreeSet::new(),
            drop_glue_failed: std::collections::BTreeSet::new(),
            drop_cache: Vec::new(),
            drop_inline_cache: FastMap::default(),
            drop_guard_cache: FastMap::default(),
            drop_glue_cache: FastMap::default(),
            file_names,
            file_line_starts: std::sync::Arc::new(Vec::new()),
            file_path_datas: vec![None; file_count],
            has_rust_alloc: None,
            sysroot_rt_syms: FastMap::default(),
            ext_hasher_map_cache: FastMap::default(),
            addr_taken_cache: FastMap::default(),
        }
    }

    pub fn get_or_declare_func(
        &mut self,
        module: &mut Module,
        name: &str,
        sig: Signature,
        linkage: Linkage,
        visibility: Visibility,
    ) -> FuncId {
        if let Some(&id) = self.fn_by_name.get(name) {
            return id;
        }
        let id = module.declare_func(name, sig, linkage, visibility);
        self.fn_by_name.insert(name.to_string(), id);
        id
    }
}

fn write_cold_ty_name(world: &World, ty: Ty, out: &mut String) {
    use std::fmt::Write as _;
    let tys = &world.tys;
    match tys.kind(ty) {
        K::Dyn => {
            let dyn_id = tys.a(ty);
            out.push_str("Dyn");
            if let Some(preds) = world.dyn_preds_of(dyn_id)
                && !preds.is_empty()
            {
                out.push('<');
                for (i, (pk, ph, pa, _)) in preds.iter().enumerate() {
                    if i > 0 {
                        out.push('+');
                    }
                    let _ = write!(out, "{pk}:{:016x}", *ph as u64);
                    if !pa.is_empty() {
                        out.push('(');
                        for (j, &a) in pa.iter().enumerate() {
                            if j > 0 {
                                out.push(',');
                            }
                            write_cold_ty_name(world, a, out);
                        }
                        out.push(')');
                    }
                }
                out.push('>');
            } else {
                let _ = write!(out, "#{dyn_id}");
            }
        }
        K::Tuple => {
            let args = tys.args_of(ty);
            out.push('(');
            for (i, &arg) in args.iter().enumerate() {
                if i > 0 {
                    out.push_str(", ");
                }
                write_cold_ty_name(world, arg, out);
            }
            if args.len() == 1 {
                out.push(',');
            }
            out.push(')');
        }
        K::Ref => {
            out.push('&');
            write_cold_ty_name(world, tys.inner(ty), out);
        }
        K::RefMut => {
            out.push_str("&mut ");
            write_cold_ty_name(world, tys.inner(ty), out);
        }
        K::Ptr => {
            out.push_str("*const ");
            write_cold_ty_name(world, tys.inner(ty), out);
        }
        K::PtrMut => {
            out.push_str("*mut ");
            write_cold_ty_name(world, tys.inner(ty), out);
        }
        K::Array => {
            out.push('[');
            write_cold_ty_name(world, tys.inner(ty), out);
            let _ = write!(out, "; {}]", tys.b(ty));
        }
        K::ArrayConst => {
            out.push('[');
            write_cold_ty_name(world, tys.inner(ty), out);
            out.push_str("; ");
            write_cold_ty_name(world, Ty(tys.b(ty)), out);
            out.push(']');
        }
        K::Slice => {
            out.push('[');
            write_cold_ty_name(world, tys.inner(ty), out);
            out.push(']');
        }
        K::Adt | K::FnDef => {
            let args = tys.args_of(ty);
            world.write_path(tys.a(ty), out);
            if !args.is_empty() {
                out.push('<');
                for (i, &arg) in args.iter().enumerate() {
                    if i > 0 {
                        out.push_str(", ");
                    }
                    write_cold_ty_name(world, arg, out);
                }
                out.push('>');
            }
        }
        K::FnPtr => {
            let args = tys.args_of(ty);
            if let Some((output, inputs)) = args.split_last() {
                out.push_str("fn(");
                for (i, &arg) in inputs.iter().enumerate() {
                    if i > 0 {
                        out.push_str(", ");
                    }
                    write_cold_ty_name(world, arg, out);
                }
                out.push_str(") -> ");
                write_cold_ty_name(world, *output, out);
            } else {
                world.write_ty_name(ty, out);
            }
        }
        _ => world.write_ty_name(ty, out),
    }
}

pub fn cold_fn_symbol(crate_name: &str, world: &World, def: u32, args: &[Ty]) -> String {
    use std::fmt::Write as _;
    let path = world.path_small(def);
    let mut out = String::with_capacity(path.len() + crate_name.len() + args.len() * 16 + 24);
    if let Some(rest) = path.strip_prefix("crate::") {
        if !crate_name.is_empty() {
            out.push_str(crate_name);
            out.push_str("::");
        }
        out.push_str(rest);
    } else if !crate_name.is_empty() && !world.ext.def_src.contains_key(&def) && world.crate_root_of(def) == 0 {
        out.push_str(crate_name);
        out.push_str("::");
        out.push_str(&path);
    } else {
        out.push_str(&path);
    }
    if world.ext.def_src.contains_key(&def)
        && let Some(&hash) = world.def_hash.get(&def)
    {
        let _ = write!(out, "#{:016x}", hash as u64);
    } else if world.def_parent[def as usize] != NONE && matches!(world.kind(world.def_parent[def as usize]), DefKind::Fn | DefKind::AssocFn)
    {
        let _ = write!(out, "#{def}");
    }
    if !args.is_empty() {
        out.push('<');
        for (idx, &arg) in args.iter().enumerate() {
            if idx > 0 {
                out.push_str(", ");
            }
            write_cold_ty_name(world, arg, &mut out);
        }
        out.push('>');
    }
    out
}

#[derive(Clone, Copy, Debug)]
enum Owned {
    Local { addr: Value, flag: StackSlot, ty: Ty, local: u32 },
    Temp { addr: Value, ty: Ty },
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
struct PadStepKey {
    addr: Value,
    flag: Option<StackSlot>,
    ty: Ty,
    next: Block,
}

struct LoopTarget {
    depth: usize,
    brk: Block,
    cont: Block,
    dest: Option<(Place, Ty)>,
}

#[derive(Default)]
struct ScopeArena {
    items: Vec<Owned>,
    marks: Vec<usize>,
    epoch: u32,
}

impl ScopeArena {
    #[inline]
    fn clear(&mut self) {
        self.items.clear();
        self.marks.clear();
        self.epoch = self.epoch.wrapping_add(1);
    }

    #[inline]
    fn push_empty(&mut self) {
        self.marks.push(self.items.len());
    }

    #[inline]
    fn push_vec(&mut self, xs: Vec<Owned>) {
        self.marks.push(self.items.len());
        if !xs.is_empty() {
            self.items.extend(xs);
            self.epoch = self.epoch.wrapping_add(1);
        }
    }

    #[inline]
    fn pop_discard(&mut self) {
        let mark = self.marks.pop().expect("scope");
        if mark < self.items.len() {
            self.items.truncate(mark);
            self.epoch = self.epoch.wrapping_add(1);
        }
    }

    #[inline]
    fn pop_vec(&mut self) -> Vec<Owned> {
        let mark = self.marks.pop().expect("scope");
        if mark == self.items.len() {
            Vec::new()
        } else {
            self.epoch = self.epoch.wrapping_add(1);
            self.items.split_off(mark)
        }
    }

    #[inline]
    fn push_item(&mut self, item: Owned) {
        self.items.push(item);
        self.epoch = self.epoch.wrapping_add(1);
    }

    #[inline]
    fn extend_top(&mut self, iter: impl IntoIterator<Item = Owned>) {
        let before = self.items.len();
        self.items.extend(iter);
        if self.items.len() != before {
            self.epoch = self.epoch.wrapping_add(1);
        }
    }

    #[inline]
    fn len(&self) -> usize {
        self.marks.len()
    }

    #[inline]
    fn is_empty(&self) -> bool {
        self.marks.is_empty()
    }

    #[inline]
    fn is_empty_items(&self) -> bool {
        self.items.is_empty()
    }

    #[inline]
    fn items_from(&self, depth: usize) -> &[Owned] {
        let start = self.marks.get(depth).copied().unwrap_or(self.items.len());
        &self.items[start..]
    }

    #[inline]
    fn top_len(&self) -> usize {
        self.items.len() - *self.marks.last().expect("scope")
    }

    #[inline]
    fn scope_len(&self, depth: usize) -> usize {
        let s = self.marks[depth];
        let e = self.marks.get(depth + 1).copied().unwrap_or(self.items.len());
        e - s
    }

    #[inline]
    fn split_off_top(&mut self, rel: usize) -> Vec<Owned> {
        let start = *self.marks.last().expect("scope") + rel;
        if start == self.items.len() {
            Vec::new()
        } else {
            self.items.split_off(start)
        }
    }

    #[inline]
    fn contains_addr(&self, target: Value) -> bool {
        self.items.iter().any(|o| match *o {
            Owned::Local { addr, .. } | Owned::Temp { addr, .. } => addr == target,
        })
    }
}

#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash, Default)]
pub(crate) struct FieldPath {
    len: u8,
    fields: [u32; 4],
}

impl FieldPath {
    fn push(mut self, field: u32) -> Option<Self> {
        if (self.len as usize) < self.fields.len() {
            self.fields[self.len as usize] = field;
            self.len += 1;
            Some(self)
        } else {
            None
        }
    }

    fn prefix(&self, len: u8) -> Self {
        let mut out = Self::default();
        let n = len.min(self.len);
        out.len = n;
        for i in 0..n as usize {
            out.fields[i] = self.fields[i];
        }
        out
    }

    fn starts_with(&self, prefix: &Self) -> bool {
        if prefix.len > self.len {
            return false;
        }
        for i in 0..prefix.len as usize {
            if self.fields[i] != prefix.fields[i] {
                return false;
            }
        }
        true
    }
}

#[derive(Default)]
pub struct LowerScratch {
    builder: FunctionBuilderScratch,
    locals: Vec<Place>,
    local_init: Vec<bool>,
    addr_taken: Vec<bool>,
    local_mutated: Vec<bool>,
    local_binds: Vec<u8>,
    loops: Vec<LoopTarget>,
    scopes: ScopeArena,
    temps: Vec<Owned>,
    pad_scratch: Vec<Owned>,
    deferred_wilds: Vec<Owned>,
    drop_pads: Vec<Option<Block>>,
    entry_params: Vec<Value>,
    param_nodes: Vec<u32>,
    flags: Vec<Option<StackSlot>>,
    moves: FastMap<u32, u8>,
    partial_locals: FastSet<u32>,
    partial_prefixes: FastSet<(u32, FieldPath)>,
    field_flags: FastMap<(u32, FieldPath), (StackSlot, u32)>,
    local_field_flags: FastMap<u32, Vec<(StackSlot, u32)>>,
    seen_tys: FastSet<Ty>,
    chain_cache: FastMap<PadStepKey, Block>,
    pad_cache: FastMap<Block, Block>,
    subst_cache: FastMap<Ty, Ty>,
}

impl LowerScratch {
    pub fn shrink_if_oversized(&mut self) {
        if self.locals.capacity() > 2048 {
            self.locals.clear();
            self.locals.shrink_to(256);
        }
        if self.local_init.capacity() > 2048 {
            self.local_init.clear();
            self.local_init.shrink_to(256);
        }
        if self.addr_taken.capacity() > 2048 {
            self.addr_taken.clear();
            self.addr_taken.shrink_to(256);
        }
        if self.local_mutated.capacity() > 2048 {
            self.local_mutated.clear();
            self.local_mutated.shrink_to(256);
        }
        if self.local_binds.capacity() > 2048 {
            self.local_binds.clear();
            self.local_binds.shrink_to(256);
        }
        if self.flags.capacity() > 2048 {
            self.flags.clear();
            self.flags.shrink_to(256);
        }
        if self.moves.capacity() > 2048 {
            self.moves = FastMap::default();
        }
        if self.partial_locals.capacity() > 2048 {
            self.partial_locals = FastSet::default();
        }
        if self.partial_prefixes.capacity() > 2048 {
            self.partial_prefixes = FastSet::default();
        }
        if self.field_flags.capacity() > 2048 {
            self.field_flags = FastMap::default();
        }
        if self.local_field_flags.capacity() > 2048 {
            self.local_field_flags = FastMap::default();
        }
        if self.seen_tys.capacity() > 2048 {
            self.seen_tys = FastSet::default();
        }
        if self.chain_cache.capacity() > 2048 {
            self.chain_cache = FastMap::default();
        }
        if self.pad_cache.capacity() > 2048 {
            self.pad_cache = FastMap::default();
        }
        if self.subst_cache.capacity() > 2048 {
            self.subst_cache = FastMap::default();
        }
    }
}

struct AsyncLowerCx {
    self_ptr: Value,
    cx_ptr: Value,
    poll_ty: Ty,
    poll_pass: Pass,
    poll_ret_cast: Vec<(u64, Type)>,
    ready_v: u32,
    pending_v: u32,
    local_addrs: FastMap<u32, Value>,
    await_map: FastMap<u32, usize>,
    await_meta: Vec<(u32, u32, Value, Ty, Ty)>,
    resume_bbs: Vec<Block>,
    extra_addrs: FastMap<u32, Value>,
    flags_base: Value,
    flags_len: usize,
    next_flag: usize,
    flag_offs: FastMap<StackSlot, i32>,
}

pub struct Lower<'a> {
    pub world: &'a mut World,
    pub src: Src<'a>,
    pub t: &'a Typeck,
    pub module: &'a mut Module,
    pub ctx: &'a mut Ctx,
    pub b: FunctionBuilder,
    locals: Vec<Place>,
    local_init: Vec<bool>,
    addr_taken: Vec<bool>,
    local_mutated: Vec<bool>,
    local_binds: Vec<u8>,
    loops: Vec<LoopTarget>,
    ret_pass: Pass,
    ret_ty: Ty,
    sret: Option<Value>,
    abi: std::sync::Arc<FnAbi>,
    subst: Vec<Ty>,
    scopes: ScopeArena,
    temps: Vec<Owned>,
    pad_scratch: Vec<Owned>,
    flags: Vec<Option<StackSlot>>,
    no_temps: u32,
    allow_pat_move: bool,
    drop_wild_in_pat: bool,
    defer_wild_drops: bool,
    deferred_wilds: Vec<Owned>,
    drop_pads: Vec<Option<Block>>,
    entry_params: Vec<Value>,
    param_nodes: Vec<u32>,
    pat_test_only: bool,
    skip_variant_test: bool,
    moves: FastMap<u32, u8>,
    want_mut: bool,
    partial_locals: FastSet<u32>,
    partial_prefixes: FastSet<(u32, FieldPath)>,
    field_flags: FastMap<(u32, FieldPath), (StackSlot, u32)>,
    local_field_flags: FastMap<u32, Vec<(StackSlot, u32)>>,
    seen_tys: FastSet<Ty>,
    next_field_move: u32,
    chain_cache: FastMap<PadStepKey, Block>,
    pad_cache: FastMap<Block, Block>,
    subst_cache: FastMap<Ty, Ty>,
    resume_chain: Option<Block>,
    cached_scope_pad: (u32, usize, Option<Block>),
    in_unwind_cleanup: bool,
    async_cx: Option<Box<AsyncLowerCx>>,
}

pub fn unescape_bytes(text: &str) -> Option<Vec<u8>> {
    let body = text.strip_prefix('b').or_else(|| text.strip_prefix('c')).unwrap_or(text);
    if let Some(raw) = body.strip_prefix('r') {
        let hashes = raw.len() - raw.trim_start_matches('#').len();
        let inner = &raw[hashes + 1..raw.len() - hashes - 1];
        return Some(inner.as_bytes().to_vec());
    }
    let quote = body.chars().next()?;
    let inner = &body[1..body.rfind(quote)?];
    let mut out = Vec::new();
    let bytes = inner.as_bytes();
    let mut index = 0;
    while index < bytes.len() {
        let byte = bytes[index];
        if byte != b'\\' {
            if byte == b'\r' && bytes.get(index + 1) == Some(&b'\n') {
                index += 1;
                continue;
            }
            out.push(byte);
            index += 1;
            continue;
        }
        index += 1;
        let escape = *bytes.get(index)?;
        index += 1;
        match escape {
            b'n' => out.push(b'\n'),
            b'r' => out.push(b'\r'),
            b't' => out.push(b'\t'),
            b'\\' => out.push(b'\\'),
            b'0' => out.push(0),
            b'\'' => out.push(b'\''),
            b'"' => out.push(b'"'),
            b'x' => {
                let hex = std::str::from_utf8(bytes.get(index..index + 2)?).ok()?;
                out.push(u8::from_str_radix(hex, 16).ok()?);
                index += 2;
            }
            b'u' => {
                let close = inner[index..].find('}')? + index;
                let hex: String = inner[index + 1..close].chars().filter(|c| *c != '_').collect();
                let code = char::from_u32(u32::from_str_radix(&hex, 16).ok()?)?;
                let mut buffer = [0u8; 4];
                out.extend_from_slice(code.encode_utf8(&mut buffer).as_bytes());
                index = close + 1;
            }
            b'\n' => {
                while index < bytes.len() && matches!(bytes[index], b' ' | b'\t' | b'\n' | b'\r') {
                    index += 1;
                }
            }
            b'\r' if bytes.get(index) == Some(&b'\n') => {
                index += 1;
                while index < bytes.len() && matches!(bytes[index], b' ' | b'\t' | b'\n' | b'\r') {
                    index += 1;
                }
            }
            _ => return None,
        }
    }
    Some(out)
}

pub fn char_value(text: &str) -> Option<u32> {
    let bytes = unescape_bytes(text)?;
    let text = std::str::from_utf8(&bytes).ok()?;
    let mut chars = text.chars();
    let value = chars.next()?;
    if chars.next().is_some() {
        return None;
    }
    Some(value as u32)
}

pub(super) fn ir_scalar(scalar: Scalar) -> Type {
    scalar.prim.ir()
}

fn int_cc(op: &str, signed: bool) -> IntCC {
    match (op, signed) {
        ("==", _) => IntCC::Eq,
        ("!=", _) => IntCC::Ne,
        ("<", true) => IntCC::Slt,
        ("<=", true) => IntCC::Sle,
        (">", true) => IntCC::Sgt,
        (">=", true) => IntCC::Sge,
        ("<", false) => IntCC::Ult,
        ("<=", false) => IntCC::Ule,
        (">", false) => IntCC::Ugt,
        _ => IntCC::Uge,
    }
}

fn float_cc(op: &str) -> FloatCC {
    match op {
        "==" => FloatCC::Oeq,
        "!=" => FloatCC::Une,
        "<" => FloatCC::Olt,
        "<=" => FloatCC::Ole,
        ">" => FloatCC::Ogt,
        _ => FloatCC::Oge,
    }
}

fn invalidate_stale_layout(world: &mut World, ty: Ty, depth: u8) -> bool {
    if depth >= 8 || world.tys.kind(ty) != K::Adt {
        return false;
    }
    let Some(id) = world.layout_id(ty) else {
        return false;
    };
    let lay = &world.layouts[id as usize];
    if lay.size != 0 {
        return false;
    }
    let def = world.tys.a(ty);
    if world.ext.def_src.contains_key(&def) {
        return false;
    }
    let mut stale = match world.kind(def) {
        DefKind::Struct => !world.def_fields[def as usize].is_empty() && lay.offsets.is_empty(),
        DefKind::Enum => !world.def_variants[def as usize].is_empty() && lay.variants.is_empty(),
        _ => false,
    };
    if !stale && world.kind(def) == DefKind::Struct {
        let n_fields = world.def_fields[def as usize].len();
        if n_fields > 0 {
            let args = world.tys.args_small(ty);
            for i in 0..n_fields {
                let raw_fty = world.def_fields[def as usize][i].ty;
                let fty = if args.is_empty() { raw_fty } else { world.subst_ty(raw_fty, &args) };
                if fty != ty && invalidate_stale_layout(world, fty, depth + 1) {
                    stale = true;
                }
            }
        }
    }
    if stale {
        world.set_layout_id(ty, NONE);
    }
    stale
}

#[inline(always)]
fn layout_fresh(world: &mut World, ty: Ty) -> R<u32> {
    if let Some(id) = world.layout_id(ty) {
        if world.layouts[id as usize].size != 0 || world.tys.kind(ty) != K::Adt || world.ext.def_src.contains_key(&world.tys.a(ty)) {
            return Ok(id);
        }
        if !invalidate_stale_layout(world, ty, 0) {
            return Ok(id);
        }
    }
    layout(world, ty)
}

fn push_abi_param_for_layout(world: &World, id: u32, pass: Pass, out: &mut Vec<AbiParam>) -> R<Pass> {
    let lay = &world.layouts[id as usize];
    match (pass, lay.repr) {
        (Pass::Direct, Repr::Scalar(scalar)) => {
            let ty = ir_scalar(scalar);
            let kind = if ty.is_int() && ty != Type::Ptr && ty.bits() < 32 {
                if scalar.signed { ParamKind::Sext } else { ParamKind::Zext }
            } else {
                ParamKind::Plain
            };
            out.push(AbiParam { ty, kind });
        }
        (Pass::Pair, Repr::Pair(a, b)) => {
            out.push(AbiParam::new(ir_scalar(a)));
            out.push(AbiParam::new(ir_scalar(b)));
        }
        (Pass::Indirect, _) => out.push(AbiParam::new(Type::Ptr)),
        (Pass::Ignore, _) => {}
        _ => return unsupported("argument passing mode", NONE),
    }
    Ok(pass)
}

pub fn abi_params(world: &mut World, ty: Ty, out: &mut Vec<AbiParam>) -> R<Pass> {
    let id = layout_fresh(world, ty)?;
    let pass = pass_of(world, id);
    push_abi_param_for_layout(world, id, pass, out)
}

pub fn fn_abi(world: &mut World, sig_ty: Ty) -> R<(Signature, Vec<Pass>, Pass)> {
    let sig_ty = world.normalize_deep(sig_ty);
    let parts = world.tys.args_small(sig_ty);
    let (output, inputs) = parts.split_last().expect("output");
    let mut params = Vec::with_capacity(inputs.len() + 1);
    let mut returns = Vec::with_capacity(2);
    let ret_id = layout_fresh(world, *output)?;
    let ret_pass = pass_of(world, ret_id);
    if ret_pass == Pass::Indirect {
        params.push(AbiParam {
            ty: Type::Ptr,
            kind: ParamKind::Sret,
        });
    } else if ret_pass != Pass::Ignore {
        push_abi_param_for_layout(world, ret_id, ret_pass, &mut returns)?;
    }
    let mut passes = Vec::with_capacity(inputs.len());
    for input in inputs {
        passes.push(abi_params(world, *input, &mut params)?);
    }
    let variadic = if world.tys.b(sig_ty) & crate::ty::FN_PTR_VARIADIC != 0 {
        Some(params.len() as u32)
    } else {
        None
    };
    Ok((
        Signature {
            call_conv: nanorust_ir::CallConv::C,
            params,
            returns,
            variadic,
        },
        passes,
        ret_pass,
    ))
}

impl<'a> Lower<'a> {
    pub fn new(world: &'a mut World, src: Src<'a>, t: &'a Typeck, module: &'a mut Module, ctx: &'a mut Ctx) -> R<Lower<'a>> {
        let abi = ctx.fns.get(&t.def).cloned().ok_or(Error::Unsupported("fn without an ABI", NONE))?;
        Lower::instance(world, src, t, module, ctx, abi, Vec::new())
    }

    pub fn instance(
        world: &'a mut World,
        src: Src<'a>,
        t: &'a Typeck,
        module: &'a mut Module,
        ctx: &'a mut Ctx,
        abi: std::sync::Arc<FnAbi>,
        subst: Vec<Ty>,
    ) -> R<Lower<'a>> {
        let mut scratch = LowerScratch::default();
        Ok(Lower::instance_with_scratch(world, src, t, module, ctx, abi, subst, &mut scratch))
    }

    #[allow(clippy::too_many_arguments)]
    pub fn instance_with_scratch(
        world: &'a mut World,
        src: Src<'a>,
        t: &'a Typeck,
        module: &'a mut Module,
        ctx: &'a mut Ctx,
        abi: std::sync::Arc<FnAbi>,
        subst: Vec<Ty>,
        scratch_slot: &mut LowerScratch,
    ) -> Lower<'a> {
        let mut scratch = std::mem::take(scratch_slot);
        let ret_ty = if subst.is_empty() { t.ret } else { world.subst_ty(t.ret, &subst) };
        let mut b = FunctionBuilder::new_with_scratch(&abi.sig, scratch.builder);
        b.set_compact(true);
        b.reserve_blocks((t.ty.len() / 16).clamp(4, 256));
        let n_locals = t.locals.len();
        scratch.locals.clear();
        scratch.locals.resize(n_locals, Place::Zst);
        scratch.local_init.clear();
        scratch.local_init.resize(n_locals, false);
        scratch.addr_taken.clear();
        scratch.addr_taken.resize(n_locals, false);
        scratch.local_mutated.clear();
        scratch.local_mutated.resize(n_locals, false);
        scratch.local_binds.clear();
        scratch.local_binds.resize(n_locals, 0);
        scratch.loops.clear();
        scratch.scopes.clear();
        scratch.scopes.push_empty();
        scratch.temps.clear();
        scratch.pad_scratch.clear();
        scratch.deferred_wilds.clear();
        scratch.drop_pads.clear();
        scratch.entry_params.clear();
        scratch.param_nodes.clear();
        scratch.flags.clear();
        scratch.flags.resize(t.locals.len(), None);
        scratch.moves.clear();
        scratch.partial_locals.clear();
        scratch.partial_prefixes.clear();
        scratch.field_flags.clear();
        scratch.local_field_flags.clear();
        scratch.seen_tys.clear();
        scratch.chain_cache.clear();
        scratch.pad_cache.clear();
        scratch.subst_cache.clear();
        Lower {
            world,
            src,
            t,
            module,
            ctx,
            b,
            locals: scratch.locals,
            local_init: scratch.local_init,
            addr_taken: scratch.addr_taken,
            local_mutated: scratch.local_mutated,
            local_binds: scratch.local_binds,
            loops: scratch.loops,
            ret_pass: abi.ret,
            ret_ty,
            sret: None,
            abi,
            subst,
            scopes: scratch.scopes,
            temps: scratch.temps,
            pad_scratch: scratch.pad_scratch,
            flags: scratch.flags,
            no_temps: 0,
            allow_pat_move: false,
            drop_wild_in_pat: false,
            defer_wild_drops: false,
            deferred_wilds: scratch.deferred_wilds,
            drop_pads: scratch.drop_pads,
            entry_params: scratch.entry_params,
            param_nodes: scratch.param_nodes,
            pat_test_only: false,
            skip_variant_test: false,
            moves: scratch.moves,
            want_mut: false,
            partial_locals: scratch.partial_locals,
            partial_prefixes: scratch.partial_prefixes,
            field_flags: scratch.field_flags,
            local_field_flags: scratch.local_field_flags,
            seen_tys: scratch.seen_tys,
            next_field_move: 0x8000_0000,
            chain_cache: scratch.chain_cache,
            pad_cache: scratch.pad_cache,
            subst_cache: scratch.subst_cache,
            resume_chain: None,
            cached_scope_pad: (u32::MAX, usize::MAX, None),
            in_unwind_cleanup: false,
            async_cx: None,
        }
    }

    pub fn into_scratch(self) -> LowerScratch {
        LowerScratch {
            builder: self.b.into_scratch(),
            locals: self.locals,
            local_init: self.local_init,
            addr_taken: self.addr_taken,
            local_mutated: self.local_mutated,
            local_binds: self.local_binds,
            loops: self.loops,
            scopes: self.scopes,
            temps: self.temps,
            pad_scratch: self.pad_scratch,
            deferred_wilds: self.deferred_wilds,
            drop_pads: self.drop_pads,
            entry_params: self.entry_params,
            param_nodes: self.param_nodes,
            flags: self.flags,
            moves: self.moves,
            partial_locals: self.partial_locals,
            partial_prefixes: self.partial_prefixes,
            field_flags: self.field_flags,
            local_field_flags: self.local_field_flags,
            seen_tys: self.seen_tys,
            chain_cache: self.chain_cache,
            pad_cache: self.pad_cache,
            subst_cache: self.subst_cache,
        }
    }

    fn place_mut(&mut self, expr: u32) -> R<Place> {
        let saved = self.want_mut;
        self.want_mut = true;
        let place = self.place(expr);
        self.want_mut = saved;
        place
    }

    fn adjusted_place_mut(&mut self, expr: u32, mutable: bool) -> R<(Place, Ty)> {
        let saved = self.want_mut;
        self.want_mut = mutable;
        let place = self.adjusted_place(expr);
        self.want_mut = saved;
        place
    }

    fn needs_drop(&mut self, ty: Ty) -> R<bool> {
        if !ty.is_scratch()
            && let Some(&cached) = self.ctx.drop_cache.get(ty.0 as usize)
            && cached != 0
        {
            return Ok(cached == 2);
        }
        let res = self.needs_drop_depth(ty, 0)?;
        if !ty.is_scratch() {
            let idx = ty.0 as usize;
            if idx >= self.ctx.drop_cache.len() {
                self.ctx.drop_cache.resize(idx + 1, 0);
            }
            self.ctx.drop_cache[idx] = if res { 2 } else { 1 };
        }
        Ok(res)
    }

    fn needs_drop_depth(&mut self, ty: Ty, depth: u8) -> R<bool> {
        if depth >= 16 {
            return Ok(false);
        }
        match self.world.needs_drop(ty) {
            Some(true) => Ok(true),
            Some(false) => self.needs_drop_structural(ty, depth),
            None => unsupported("type whose drop glue is unknown", NONE),
        }
    }

    fn needs_drop_structural(&mut self, ty: Ty, depth: u8) -> R<bool> {
        match self.world.tys.kind(ty) {
            K::Array => {
                if self.world.tys.b(ty) == 0 {
                    return Ok(false);
                }
                let inner = self.world.tys.inner(ty);
                self.needs_drop_depth(inner, depth + 1)
            }
            K::Tuple => {
                let elems = self.world.tys.args_of(ty).to_vec();
                for elem in elems {
                    if self.needs_drop_depth(elem, depth + 1)? {
                        return Ok(true);
                    }
                }
                Ok(false)
            }
            K::Closure => {
                let id = self.world.tys.a(ty) as usize;
                let args = self.world.tys.args_of(ty).to_vec();
                if self.world.closures[id].kind == ClosureKind::Async
                    && let Some(meta) = self.world.async_block_meta.get(&(id as u32)).cloned()
                {
                    for &lty in &meta.local_tys {
                        let sub = self.world.subst_ty(lty, &args);
                        let fty = self.world.normalize_deep(sub);
                        if self.needs_drop_depth(fty, depth + 1)? {
                            return Ok(true);
                        }
                    }
                    for aw in &meta.awaits {
                        let sub = self.world.subst_ty(aw.fut_ty, &args);
                        let fty = self.world.normalize_deep(sub);
                        if self.needs_drop_depth(fty, depth + 1)? {
                            return Ok(true);
                        }
                    }
                    return Ok(false);
                }
                let captures = self.world.closures[id].captures.clone();
                for cap in captures {
                    if cap.mode == CaptureMode::ByValue {
                        let fty = self.world.subst_ty(cap.ty, &args);
                        if self.needs_drop_depth(fty, depth + 1)? {
                            return Ok(true);
                        }
                    }
                }
                Ok(false)
            }
            K::Adt => {
                let def = self.world.tys.a(ty);
                let hash = self.world.def_hash.get(&def).copied();
                if (hash.is_some() && hash == self.world.ext.lang.get("manually_drop").copied()) || self.world.kind(def) == DefKind::Union {
                    return Ok(false);
                }
                if self.world.has_drop_impl(def) {
                    return Ok(true);
                }
                if self.world.ext.def_src.contains_key(&def) && !self.world.load_adt(def) {
                    return Ok(false);
                }
                let args = self.world.tys.args_of(ty).to_vec();
                let mut fields = Vec::new();
                if self.world.kind(def) == DefKind::Opaque {
                    if let Some(meta) = self.world.async_meta.get(&def).cloned() {
                        for &lty in &meta.local_tys {
                            let sub = self.world.subst_ty(lty, &args);
                            let fty = self.world.normalize_deep(sub);
                            if self.needs_drop_depth(fty, depth + 1)? {
                                return Ok(true);
                            }
                        }
                        for aw in &meta.awaits {
                            let sub = self.world.subst_ty(aw.fut_ty, &args);
                            let fty = self.world.normalize_deep(sub);
                            if self.needs_drop_depth(fty, depth + 1)? {
                                return Ok(true);
                            }
                        }
                        return Ok(false);
                    }
                    if let Some(&concrete) = self.world.opaque_concrete.get(&def) {
                        let sub = self.world.subst_ty(concrete, &args);
                        let fty = self.world.normalize_deep(sub);
                        return self.needs_drop_depth(fty, depth + 1);
                    }
                    return Ok(false);
                }
                if self.world.kind(def) == DefKind::Enum {
                    for variant in self.world.def_variants[def as usize].clone() {
                        fields.extend(self.world.def_fields[variant as usize].iter().map(|f| f.ty));
                    }
                } else {
                    fields.extend(self.world.def_fields[def as usize].iter().map(|f| f.ty));
                }
                for raw in fields {
                    let fty = self.world.subst_ty(raw, &args);
                    if fty != ty && !self.world.tys.has_param(fty) && self.needs_drop_depth(fty, depth + 1)? {
                        return Ok(true);
                    }
                }
                Ok(false)
            }
            _ => Ok(false),
        }
    }

    fn live_owned(&self, depth: usize) -> Vec<Owned> {
        let items = self.scopes.items_from(depth);
        if self.temps.is_empty() && items.is_empty() {
            return Vec::new();
        }
        let mut out = Vec::with_capacity(self.temps.len() + items.len());
        out.extend(self.temps.iter().rev().copied());
        out.extend(items.iter().rev().copied());
        out
    }

    fn drop_glue(&mut self, addr: Value, ty: Ty, pad: Option<Block>) -> R<()> {
        let mut state = stdlib::DropState::new(pad);
        self.drop_glue_depth(addr, ty, &mut state)
    }

    fn has_explicit_drop_impl(&mut self, ty: Ty) -> bool {
        if self.world.tys.kind(ty) != K::Adt {
            return false;
        }
        let def = self.world.tys.a(ty);
        if self.world.has_drop_impl(def) {
            return true;
        }
        if let Some(drop_trait) = self.world.lang_def("drop")
            && self.world.trait_impls_by_adt.contains_key(&(drop_trait, def))
        {
            return true;
        }
        false
    }

    fn drop_glue_depth(&mut self, addr: Value, ty: Ty, state: &mut stdlib::DropState) -> R<()> {
        if !self.needs_drop(ty)? {
            return Ok(());
        }
        let kind = self.world.tys.kind(ty);
        if self.is_local_async_future(ty) {
            self.emit_async_drop_glue(addr, ty, state)?;
            return Ok(());
        }
        if kind == K::Closure {
            let id = self.world.tys.a(ty) as usize;
            let args = self.world.tys.args_small(ty);
            let captures = self.world.closures[id].captures.clone();
            let lay = self.lay(ty)?;
            state.depth += 1;
            for (idx, cap) in captures.iter().enumerate() {
                if cap.mode == CaptureMode::ByValue {
                    let field_ty = self.world.subst_ty(cap.ty, &args);
                    if self.needs_drop(field_ty)? {
                        let off = lay.offsets[idx];
                        let faddr = if off == 0 {
                            addr
                        } else {
                            let o = self.b.iconst(Type::Ptr, off as u128);
                            self.b.binary(BinaryOp::Iadd, addr, o)
                        };
                        self.drop_glue_depth(faddr, field_ty, state)?;
                    }
                }
            }
            state.depth -= 1;
            return Ok(());
        }
        let drop_in_place = self.world.lang_def("drop_glue").or_else(|| self.world.lang_def("drop_in_place"));
        let args = self.world.tys.tuple(&[ty]);
        let has_ext_mono = drop_in_place.is_some_and(|d| self.world.ext_mono(d, args).is_some());
        if !has_ext_mono {
            let inline_ok = state.depth < 4 && state.budget > 0 && !state.visiting.contains(&ty) && self.should_inline_drop(ty, kind)?;
            if inline_ok {
                state.budget -= 1;
                state.visiting.push(ty);
                let handled = self.drop_glue_inline(addr, ty, kind, state)?;
                state.visiting.pop();
                if handled {
                    return Ok(());
                }
            } else if self.try_call_local_drop_glue(addr, ty, kind, state.pad)? {
                return Ok(());
            }
        }
        let Some(drop_in_place) = drop_in_place else {
            return unsupported("drop_in_place lang item", NONE);
        };
        let abi = self.abi_for(drop_in_place, args, NONE)?;
        if abi.args.len() != 1 || abi.args[0] != Pass::Direct || !abi.sig.returns.is_empty() {
            return unsupported("drop glue with an unexpected signature", NONE);
        }
        match (state.pad, abi.can_unwind) {
            (Some(pad), true) => {
                let next = self.b.create_block();
                self.b
                    .invoke(nanorust_ir::Callee::Direct(abi.func), &[addr], &[], (next, &[]), (pad, &[]));
                self.b.switch_to_block(next);
            }
            _ => {
                self.b.call(abi.func, &[addr], &[]);
            }
        }
        Ok(())
    }

    fn hash_ty_into(&self, ty: Ty, hash: &mut u64, depth: u8) {
        let mix = |h: &mut u64, bytes: &[u8]| {
            for &b in bytes {
                *h ^= b as u64;
                *h = h.wrapping_mul(0x100000001b3);
            }
        };
        if depth > 16 {
            mix(hash, &[0xff]);
            return;
        }
        let k = self.world.tys.kind(ty);
        mix(hash, &[k as u8]);
        match k {
            K::Adt | K::FnDef | K::Alias => {
                let def = self.world.tys.a(ty);
                if let Some(&dh) = self.world.def_hash.get(&def) {
                    mix(hash, &dh.to_le_bytes());
                } else {
                    let p = self.world.path_small(def);
                    mix(hash, p.as_str().as_bytes());
                    mix(hash, &[0]);
                    if !self.world.ext.def_src.contains_key(&def) {
                        mix(hash, &def.to_le_bytes());
                    }
                }
                let args = self.world.tys.args_of(ty);
                mix(hash, &(args.len() as u32).to_le_bytes());
                for &a in args {
                    self.hash_ty_into(a, hash, depth + 1);
                }
            }
            K::Closure => {
                mix(hash, &self.world.tys.a(ty).to_le_bytes());
                let args = self.world.tys.args_of(ty);
                mix(hash, &(args.len() as u32).to_le_bytes());
                for &a in args {
                    self.hash_ty_into(a, hash, depth + 1);
                }
            }
            K::Array => {
                mix(hash, &self.world.tys.b(ty).to_le_bytes());
                self.hash_ty_into(self.world.tys.inner(ty), hash, depth + 1);
            }
            K::Ref | K::RefMut | K::Ptr | K::PtrMut | K::Slice => {
                self.hash_ty_into(self.world.tys.inner(ty), hash, depth + 1);
            }
            K::Tuple | K::FnPtr => {
                let args = self.world.tys.args_of(ty);
                mix(hash, &(args.len() as u32).to_le_bytes());
                for &a in args {
                    self.hash_ty_into(a, hash, depth + 1);
                }
            }
            K::Dyn => {
                mix(hash, &self.stable_dyn_hash(self.world.tys.a(ty)).to_le_bytes());
            }
            _ => {
                mix(hash, &self.world.tys.a(ty).to_le_bytes());
                mix(hash, &self.world.tys.b(ty).to_le_bytes());
            }
        }
    }

    pub(super) fn stable_ty_hash(&self, ty: Ty) -> u64 {
        let mut h: u64 = 0xcbf29ce484222325;
        self.hash_ty_into(ty, &mut h, 0);
        h
    }

    pub(super) fn stable_def_hash(&self, def: u32) -> u64 {
        if let Some(&hash) = self.world.def_hash.get(&def) {
            return (hash as u64) ^ ((hash >> 64) as u64);
        }
        Self::stable_str_hash(&self.world.path(def))
    }

    pub(super) fn stable_dyn_hash(&self, dyn_id: u32) -> u64 {
        let Some(preds) = self.world.ext.dyn_preds.get(dyn_id as usize) else {
            return dyn_id as u64;
        };
        let mut pred_hashes: Vec<u64> = Vec::with_capacity(preds.len());
        for (pk, th, pargs, pty) in preds {
            let mut ph: u64 = 0xcbf29ce484222325;
            ph ^= *pk as u64;
            ph = ph.wrapping_mul(0x100000001b3);
            if *th < (1u128 << 32) && (*th as usize) < self.world.syms.len() {
                for &b in self.world.syms.str(*th as u32).as_bytes() {
                    ph ^= b as u64;
                    ph = ph.wrapping_mul(0x100000001b3);
                }
            } else {
                for b in th.to_le_bytes() {
                    ph ^= b as u64;
                    ph = ph.wrapping_mul(0x100000001b3);
                }
            }
            ph ^= pargs.len() as u64;
            ph = ph.wrapping_mul(0x100000001b3);
            for &arg in pargs {
                self.hash_ty_into(arg, &mut ph, 0);
            }
            if let Some(pt) = pty {
                ph ^= 1;
                ph = ph.wrapping_mul(0x100000001b3);
                self.hash_ty_into(*pt, &mut ph, 0);
            }
            pred_hashes.push(ph);
        }
        pred_hashes.sort_unstable();
        let mut h: u64 = 0xcbf29ce484222325;
        for ph in pred_hashes {
            h ^= ph;
            h = h.wrapping_mul(0x100000001b3);
        }
        h
    }

    pub(super) fn stable_str_hash(text: &str) -> u64 {
        let mut h: u64 = 0xcbf29ce484222325;
        for &b in text.as_bytes() {
            h ^= b as u64;
            h = h.wrapping_mul(0x100000001b3);
        }
        h
    }

    fn should_inline_drop(&mut self, ty: Ty, kind: K) -> R<bool> {
        if !ty.is_scratch()
            && let Some(&cached) = self.ctx.drop_inline_cache.get(&ty)
        {
            return Ok(cached);
        }
        let res = match kind {
            K::Tuple => {
                let elems = self.world.tys.args_small(ty);
                let mut count = 0usize;
                for &elem in &*elems {
                    if self.needs_drop(elem)? {
                        count += 1;
                        if count > 1 {
                            break;
                        }
                    }
                }
                count <= 1
            }
            K::Adt => {
                let def = self.world.tys.a(ty);
                if self.has_explicit_drop_impl(ty)
                    || matches!(
                        self.world.name(def),
                        "Vec"
                            | "String"
                            | "VecDeque"
                            | "Box"
                            | "HashMap"
                            | "HashSet"
                            | "BTreeMap"
                            | "BTreeSet"
                            | "Rc"
                            | "Arc"
                            | "PathBuf"
                            | "OsString"
                            | "CString"
                            | "File"
                            | "MutexGuard"
                            | "RwLockReadGuard"
                            | "RwLockWriteGuard"
                    )
                {
                    false
                } else {
                    let loaded = !self.world.ext.def_src.contains_key(&def) || self.world.load_adt(def);
                    if !loaded {
                        false
                    } else {
                        let args = self.world.tys.args_small(ty);
                        match self.world.kind(def) {
                            DefKind::Struct => {
                                let fields: Vec<Ty> = self.world.def_fields[def as usize].iter().map(|f| f.ty).collect();
                                let mut count = 0usize;
                                for raw in fields {
                                    let fty = if args.is_empty() { raw } else { self.world.subst_ty(raw, &args) };
                                    if fty != ty && !self.world.tys.has_param(fty) && self.needs_drop(fty)? {
                                        count += 1;
                                        if count > 1 {
                                            break;
                                        }
                                    }
                                }
                                count <= 1
                            }
                            DefKind::Enum => {
                                let variants = self.world.def_variants[def as usize].clone();
                                let mut count = 0usize;
                                'outer: for v in variants {
                                    let fields: Vec<Ty> = self.world.def_fields[v as usize].iter().map(|f| f.ty).collect();
                                    for raw in fields {
                                        let fty = if args.is_empty() { raw } else { self.world.subst_ty(raw, &args) };
                                        if fty != ty && !self.world.tys.has_param(fty) && self.needs_drop(fty)? {
                                            count += 1;
                                            if count > 1 {
                                                break 'outer;
                                            }
                                        }
                                    }
                                }
                                count <= 1
                            }
                            _ => false,
                        }
                    }
                }
            }
            _ => false,
        };
        if !ty.is_scratch() {
            self.ctx.drop_inline_cache.insert(ty, res);
        }
        Ok(res)
    }

    fn ty_has_poison_guard(&mut self, ty: Ty, depth: u8) -> bool {
        if depth >= 16 {
            return false;
        }
        if !ty.is_scratch()
            && let Some(&cached) = self.ctx.drop_guard_cache.get(&ty)
        {
            return cached;
        }
        if !ty.is_scratch() {
            self.ctx.drop_guard_cache.insert(ty, false);
        }
        let res = match self.world.tys.kind(ty) {
            K::Array => self.world.tys.b(ty) > 0 && self.ty_has_poison_guard(self.world.tys.inner(ty), depth + 1),
            K::Tuple => {
                let elems = self.world.tys.args_small(ty);
                elems.iter().any(|&e| self.ty_has_poison_guard(e, depth + 1))
            }
            K::Closure => {
                let id = self.world.tys.a(ty) as usize;
                let args = self.world.tys.args_small(ty);
                let caps = self.world.closures[id].captures.clone();
                caps.iter().any(|c| {
                    c.mode == CaptureMode::ByValue && {
                        let fty = self.world.subst_ty(c.ty, &args);
                        self.ty_has_poison_guard(fty, depth + 1)
                    }
                })
            }
            K::Adt => {
                let def = self.world.tys.a(ty);
                if matches!(self.world.name(def), "MutexGuard" | "RwLockWriteGuard") {
                    true
                } else if self.world.kind(def) == DefKind::Union {
                    false
                } else {
                    let loaded = !self.world.ext.def_src.contains_key(&def) || self.world.load_adt(def);
                    if !loaded {
                        false
                    } else {
                        let args = self.world.tys.args_small(ty);
                        if self.world.kind(def) == DefKind::Enum {
                            let variants = self.world.def_variants[def as usize].clone();
                            let mut found = false;
                            'ev: for v in variants {
                                let fields: Vec<Ty> = self.world.def_fields[v as usize].iter().map(|f| f.ty).collect();
                                for raw in fields {
                                    let fty = if args.is_empty() { raw } else { self.world.subst_ty(raw, &args) };
                                    if fty != ty && !self.world.tys.has_param(fty) && self.ty_has_poison_guard(fty, depth + 1) {
                                        found = true;
                                        break 'ev;
                                    }
                                }
                            }
                            found
                        } else {
                            let fields: Vec<Ty> = self.world.def_fields[def as usize].iter().map(|f| f.ty).collect();
                            let mut found = false;
                            for raw in fields {
                                let fty = if args.is_empty() { raw } else { self.world.subst_ty(raw, &args) };
                                if fty != ty && !self.world.tys.has_param(fty) && self.ty_has_poison_guard(fty, depth + 1) {
                                    found = true;
                                    break;
                                }
                            }
                            found
                        }
                    }
                }
            }
            _ => false,
        };
        if !ty.is_scratch() {
            self.ctx.drop_guard_cache.insert(ty, res);
        }
        res
    }

    fn try_call_local_drop_glue(&mut self, addr: Value, ty: Ty, kind: K, pad: Option<Block>) -> R<bool> {
        let unwind_variant = self.in_unwind_cleanup && self.ty_has_poison_guard(ty, 0);
        let cache_key = (ty, unwind_variant);
        let drop_id = if !ty.is_scratch()
            && let Some(&cached) = self.ctx.drop_glue_cache.get(&cache_key)
        {
            let Some(id) = cached else {
                return Ok(false);
            };
            id
        } else {
            let h = self.stable_ty_hash(ty);
            let sym = if unwind_variant {
                format!("__front_drop_glue_u_{h:016x}")
            } else {
                format!("__front_drop_glue_{h:016x}")
            };
            if self.ctx.drop_glue_failed.contains(&sym) {
                if !ty.is_scratch() {
                    self.ctx.drop_glue_cache.insert(cache_key, None);
                }
                return Ok(false);
            }
            let drop_sig = Signature::new(&[Type::Ptr], &[]);
            let id = self
                .ctx
                .get_or_declare_func(self.module, &sym, drop_sig.clone(), Linkage::Local, Visibility::Default);
            if !self.ctx.drop_glue_started.contains(&sym) {
                self.ctx.drop_glue_started.insert(sym.clone());
                let saved_b = std::mem::replace(&mut self.b, FunctionBuilder::new(&drop_sig));
                let saved_uc = std::mem::replace(&mut self.in_unwind_cleanup, unwind_variant);
                let saved_async = self.async_cx.take();
                let saved_chain = std::mem::take(&mut self.chain_cache);
                let saved_scopes = std::mem::take(&mut self.scopes);
                let saved_temps = std::mem::take(&mut self.temps);
                let saved_no_temps = self.no_temps;
                self.no_temps = 1;
                let entry = self.b.entry_block();
                let ptr = self.b.block_params(entry)[0];
                let mut inner = stdlib::DropState {
                    depth: 0,
                    budget: 64,
                    visiting: vec![ty],
                    pad: None,
                };
                let res = self.drop_glue_inline(ptr, ty, kind, &mut inner);
                self.chain_cache = saved_chain;
                self.scopes = saved_scopes;
                self.temps = saved_temps;
                self.no_temps = saved_no_temps;
                self.async_cx = saved_async;
                self.in_unwind_cleanup = saved_uc;
                match res {
                    Ok(true) => {
                        if !self.dead() {
                            self.b.ret(&[]);
                        }
                        let finished = std::mem::replace(&mut self.b, saved_b).finish();
                        if self.module.funcs[id.index()].linkage == Linkage::Import {
                            self.module.funcs[id.index()].linkage = Linkage::Local;
                        }
                        self.module.funcs[id.index()].body = Some(finished);
                    }
                    Ok(false) => {
                        self.b = saved_b;
                        self.ctx.drop_glue_failed.insert(sym);
                        if !ty.is_scratch() {
                            self.ctx.drop_glue_cache.insert(cache_key, None);
                        }
                        return Ok(false);
                    }
                    Err(e) => {
                        self.b = saved_b;
                        self.ctx.drop_glue_started.remove(&sym);
                        return Err(e);
                    }
                }
            }
            if !ty.is_scratch() {
                self.ctx.drop_glue_cache.insert(cache_key, Some(id));
            }
            id
        };
        match pad {
            Some(p) => {
                let next = self.b.create_block();
                self.b
                    .invoke(nanorust_ir::Callee::Direct(drop_id), &[addr], &[], (next, &[]), (p, &[]));
                self.b.switch_to_block(next);
            }
            None => {
                self.b.call(drop_id, &[addr], &[]);
            }
        }
        Ok(true)
    }

    fn alloc_flag(&mut self, init: u128) -> StackSlot {
        if let Some(acx) = self.async_cx.as_mut()
            && acx.next_flag < acx.flags_len
        {
            let idx = acx.next_flag;
            acx.next_flag += 1;
            let base = acx.flags_base;
            let off = idx as i32;
            let slot = self.b.create_slot(1, 1);
            if let Some(acx) = self.async_cx.as_mut() {
                acx.flag_offs.insert(slot, off);
            }
            let v = self.b.iconst(Type::I8, init);
            self.b.store(MemFlags::aligned(1), v, base, off);
            return slot;
        }
        let slot = self.b.create_slot(1, 1);
        self.set_flag(slot, init);
        slot
    }

    fn set_flag(&mut self, slot: StackSlot, val: u128) {
        let (addr, off) = if let Some(acx) = self.async_cx.as_ref()
            && let Some(&o) = acx.flag_offs.get(&slot)
        {
            (acx.flags_base, o)
        } else {
            (self.b.stack_addr(slot, 0), 0)
        };
        let v = self.b.iconst(Type::I8, val);
        self.b.store(MemFlags::aligned(1), v, addr, off);
    }

    fn load_flag(&mut self, slot: StackSlot) -> Value {
        let (addr, off) = if let Some(acx) = self.async_cx.as_ref()
            && let Some(&o) = acx.flag_offs.get(&slot)
        {
            (acx.flags_base, o)
        } else {
            (self.b.stack_addr(slot, 0), 0)
        };
        self.b.load(Type::I8, MemFlags::aligned(1), addr, off)
    }

    fn drop_local(&mut self, addr: Value, flag: StackSlot, ty: Ty, local: u32, pad: Option<Block>) -> R<()> {
        let mut state = self.moves.get(&local).copied().unwrap_or(0);
        if nanorust_sim_core::armed(nanorust_sim_core::Canary::FrontDropIgnoresMoves) && state != 0 {
            state = 0;
        }
        match state {
            1 => Ok(()),
            0 => self.drop_glue(addr, ty, pad),
            _ => {
                let live = self.load_flag(flag);
                let drop_block = self.b.create_block();
                let join = self.b.create_block();
                self.b.brif(live, drop_block, &[], join, &[]);
                self.b.switch_to_block(drop_block);
                self.drop_glue(addr, ty, pad)?;
                self.b.jump(join, &[]);
                self.b.switch_to_block(join);
                Ok(())
            }
        }
    }

    fn merge_moves(&self, states: &[FastMap<u32, u8>]) -> FastMap<u32, u8> {
        if states.is_empty() || states.iter().all(|s| s.is_empty()) {
            return FastMap::default();
        }
        let mut out: FastMap<u32, u8> = FastMap::default();
        let mut keys: Vec<u32> = states.iter().flat_map(|state| state.keys().copied()).collect();
        keys.sort_unstable();
        keys.dedup();
        for key in keys {
            let first = states[0].get(&key).copied().unwrap_or(0);
            let same = states[1..].iter().all(|state| state.get(&key).copied().unwrap_or(0) == first);
            let val = if same { first } else { 2 };
            if val != 0 {
                out.insert(key, val);
            }
        }
        out
    }

    fn mark_loop_maybe(&mut self, node: u32) {
        let first = self.src.first(node);
        for child in first..=node {
            if self.src.kind(child) == N::ExprPath
                && let Res::Local(local) = self.t.res(child)
                && self.flags.get(local as usize).copied().flatten().is_some()
            {
                self.moves.insert(local, 2);
            }
        }
    }

    fn pad_step_owned(&mut self, owned: Owned, next: Option<Block>, ignore_moves: bool) -> R<Option<Block>> {
        let (addr, flag, ty) = match owned {
            Owned::Temp { addr, ty } => (addr, None, ty),
            Owned::Local { addr, flag, ty, local } => {
                let state = if ignore_moves || self.moves.is_empty() {
                    0
                } else {
                    self.moves.get(&local).copied().unwrap_or(0)
                };
                if state == 1 {
                    return Ok(next);
                }
                (addr, (state != 0).then_some(flag), ty)
            }
        };
        let next_blk = match next {
            Some(b) => b,
            None => self.resume_chain_block(),
        };
        let key = PadStepKey {
            addr,
            flag,
            ty,
            next: next_blk,
        };
        if let Some(&cached) = self.chain_cache.get(&key) {
            return Ok(Some(cached));
        }
        let saved = self.b.current_block();
        let block = self.b.create_block();
        let exc = self.b.append_block_param(block, Type::Ptr);
        self.b.set_cold(block);
        self.b.switch_to_block(block);
        if let Some(slot) = flag {
            let live = self.load_flag(slot);
            let run = self.b.create_block();
            self.b.set_cold(run);
            self.b.brif(live, run, &[], next_blk, &[exc]);
            self.b.switch_to_block(run);
            let prev_uc = std::mem::replace(&mut self.in_unwind_cleanup, true);
            let res = self.drop_glue(addr, ty, None);
            self.in_unwind_cleanup = prev_uc;
            if let Err(err) = res {
                if let Some(saved) = saved {
                    self.b.switch_to_block(saved);
                }
                return Err(err);
            }
            self.b.jump(next_blk, &[exc]);
        } else {
            let prev_uc = std::mem::replace(&mut self.in_unwind_cleanup, true);
            let res = self.drop_glue(addr, ty, None);
            self.in_unwind_cleanup = prev_uc;
            if let Err(err) = res {
                if let Some(saved) = saved {
                    self.b.switch_to_block(saved);
                }
                return Err(err);
            }
            self.b.jump(next_blk, &[exc]);
        }
        self.chain_cache.insert(key, block);
        if let Some(saved) = saved {
            self.b.switch_to_block(saved);
        }
        Ok(Some(block))
    }

    fn pad_entry_for(&mut self, next: Option<Block>) -> Option<Block> {
        let next = next?;
        if let Some(&pad) = self.pad_cache.get(&next) {
            return Some(pad);
        }
        let saved = self.b.current_block();
        let pad = self.b.create_block();
        let exc = self.b.append_block_param(pad, Type::Ptr);
        self.b.set_cold(pad);
        self.b.switch_to_block(pad);
        self.b.jump(next, &[exc]);
        self.pad_cache.insert(next, pad);
        if let Some(saved) = saved {
            self.b.switch_to_block(saved);
        }
        Some(pad)
    }

    fn chain_scopes_and_temps(&mut self, include_temps: bool) -> R<Option<Block>> {
        let ignore_moves = nanorust_sim_core::armed(nanorust_sim_core::Canary::FrontDropIgnoresMoves);
        let mut next: Option<Block> = None;
        let scope_len = self.scopes.items_from(0).len();
        for i in 0..scope_len {
            let owned = self.scopes.items_from(0)[i];
            next = self.pad_step_owned(owned, next, ignore_moves)?;
        }
        if include_temps {
            let temp_len = self.temps.len();
            for i in 0..temp_len {
                let owned = self.temps[i];
                next = self.pad_step_owned(owned, next, ignore_moves)?;
            }
        }
        Ok(next)
    }

    fn drop_list(&mut self, list: &[Owned], in_cleanup: bool) -> R<()> {
        if list.is_empty() {
            return Ok(());
        }
        if in_cleanup {
            for owned in list {
                match *owned {
                    Owned::Temp { addr, ty } => self.drop_glue(addr, ty, None)?,
                    Owned::Local { addr, flag, ty, local } => self.drop_local(addr, flag, ty, local, None)?,
                }
            }
            return Ok(());
        }
        let ignore_moves = nanorust_sim_core::armed(nanorust_sim_core::Canary::FrontDropIgnoresMoves);
        let start = self.drop_pads.len();
        self.drop_pads.resize(start + list.len(), None);
        let mut next: Option<Block> = None;
        for index in (0..list.len()).rev() {
            self.drop_pads[start + index] = self.pad_entry_for(next);
            next = self.pad_step_owned(list[index], next, ignore_moves)?;
        }
        for (index, owned) in list.iter().enumerate() {
            let pad = self.drop_pads[start + index];
            match *owned {
                Owned::Temp { addr, ty } => self.drop_glue(addr, ty, pad)?,
                Owned::Local { addr, flag, ty, local } => self.drop_local(addr, flag, ty, local, pad)?,
            }
        }
        self.drop_pads.truncate(start);
        Ok(())
    }

    fn resume_chain_block(&mut self) -> Block {
        if let Some(block) = self.resume_chain {
            return block;
        }
        let saved = self.b.current_block();
        let block = self.b.create_block();
        let exception = self.b.append_block_param(block, Type::Ptr);
        self.b.set_cold(block);
        self.b.switch_to_block(block);
        let resume = self.ctx.get_or_declare_func(
            self.module,
            "_Unwind_Resume",
            Signature::new(&[Type::Ptr], &[]),
            Linkage::Import,
            Visibility::Default,
        );
        self.b.call(resume, &[exception], &[]);
        self.b.trap();
        if let Some(saved) = saved {
            self.b.switch_to_block(saved);
        }
        self.resume_chain = Some(block);
        block
    }

    fn pad_for(&mut self, list: &[Owned]) -> R<Option<Block>> {
        let ignore_moves = nanorust_sim_core::armed(nanorust_sim_core::Canary::FrontDropIgnoresMoves);
        let mut active = false;
        for owned in list {
            match *owned {
                Owned::Temp { .. } => {
                    active = true;
                    break;
                }
                Owned::Local { local, .. } => {
                    let state = if ignore_moves {
                        0
                    } else {
                        self.moves.get(&local).copied().unwrap_or(0)
                    };
                    if state != 1 {
                        active = true;
                        break;
                    }
                }
            }
        }
        if !active {
            return Ok(None);
        }
        let saved = self.b.current_block();
        let mut next = self.resume_chain_block();
        for owned in list.iter().rev() {
            let (addr, flag, ty) = match *owned {
                Owned::Temp { addr, ty } => (addr, None, ty),
                Owned::Local { addr, flag, ty, local } => {
                    let state = if ignore_moves {
                        0
                    } else {
                        self.moves.get(&local).copied().unwrap_or(0)
                    };
                    if state == 1 {
                        continue;
                    }
                    (addr, (state != 0).then_some(flag), ty)
                }
            };
            let key = PadStepKey { addr, flag, ty, next };
            if let Some(&cached) = self.chain_cache.get(&key) {
                next = cached;
            } else {
                let block = self.b.create_block();
                let exc = self.b.append_block_param(block, Type::Ptr);
                self.b.set_cold(block);
                self.b.switch_to_block(block);
                if let Some(slot) = flag {
                    let live = self.load_flag(slot);
                    let run = self.b.create_block();
                    self.b.set_cold(run);
                    self.b.brif(live, run, &[], next, &[exc]);
                    self.b.switch_to_block(run);
                    self.drop_glue(addr, ty, None)?;
                    self.b.jump(next, &[exc]);
                } else {
                    self.drop_glue(addr, ty, None)?;
                    self.b.jump(next, &[exc]);
                }
                self.chain_cache.insert(key, block);
                next = block;
            }
        }
        if let Some(&pad) = self.pad_cache.get(&next) {
            if let Some(saved) = saved {
                self.b.switch_to_block(saved);
            }
            return Ok(Some(pad));
        }
        let pad = self.b.create_block();
        let exc = self.b.append_block_param(pad, Type::Ptr);
        self.b.set_cold(pad);
        self.b.switch_to_block(pad);
        self.b.jump(next, &[exc]);
        self.pad_cache.insert(next, pad);
        if let Some(saved) = saved {
            self.b.switch_to_block(saved);
        }
        Ok(Some(pad))
    }

    fn cleanup_pad(&mut self) -> R<Option<Block>> {
        if self.temps.is_empty() && self.scopes.is_empty_items() {
            return Ok(None);
        }
        if self.temps.is_empty() && self.moves.is_empty() && self.cached_scope_pad.0 == self.scopes.epoch && self.cached_scope_pad.1 == 0 {
            return Ok(self.cached_scope_pad.2);
        }
        let next = self.chain_scopes_and_temps(true)?;
        let pad = self.pad_entry_for(next);
        if self.temps.is_empty() && self.moves.is_empty() {
            self.cached_scope_pad = (self.scopes.epoch, 0, pad);
        }
        Ok(pad)
    }

    fn drop_to(&mut self, depth: usize) -> R<()> {
        let items = self.scopes.items_from(depth);
        if self.temps.is_empty() && items.is_empty() {
            return Ok(());
        }
        let live = self.live_owned(depth);
        self.drop_list(&live, false)
    }

    fn flush_temps(&mut self) -> R<()> {
        if self.temps.is_empty() || self.dead() {
            self.temps.clear();
            return Ok(());
        }
        let ignore_moves = nanorust_sim_core::armed(nanorust_sim_core::Canary::FrontDropIgnoresMoves);
        let mut next = self.chain_scopes_and_temps(false)?;
        let temps = std::mem::take(&mut self.temps);
        let mut pads = vec![None; temps.len()];
        for (i, &owned) in temps.iter().enumerate() {
            pads[i] = self.pad_entry_for(next);
            next = self.pad_step_owned(owned, next, ignore_moves)?;
        }
        for i in (0..temps.len()).rev() {
            if let Owned::Temp { addr, ty } = temps[i] {
                self.drop_glue(addr, ty, pads[i])?;
            }
        }
        Ok(())
    }

    fn hold_temp(&mut self, value: V, ty: Ty) -> R<V> {
        if !self.needs_drop(ty)? {
            return Ok(value);
        }
        let place = self.spill(value, ty)?;
        let Place::Mem(addr, _) = place else {
            return Ok(value);
        };
        self.temps.push(Owned::Temp { addr, ty });
        Ok(V::Mem(addr))
    }

    fn hold_arg(&mut self, value: V, ty: Ty, held: &mut Vec<Value>) -> R<V> {
        if !self.needs_drop(ty)? {
            return Ok(value);
        }
        let value = self.hold_temp(value, ty)?;
        if let V::Mem(addr) = value {
            held.push(addr);
        }
        Ok(value)
    }

    fn release_held(&mut self, held: &[Value]) {
        self.temps
            .retain(|owned| !matches!(owned, Owned::Temp { addr, .. } if held.contains(addr)));
    }

    fn release_temps(&mut self, count: usize) {
        let keep = self.temps.len() - count.min(self.temps.len());
        self.temps.truncate(keep);
    }

    #[inline(always)]
    fn sub(&mut self, ty: Ty) -> Ty {
        if ty.is_none() {
            return ty;
        }
        let flags = self.world.tys.flags_of(ty);
        if self.subst.is_empty() {
            if (flags & (crate::ty::FLAG_ALIAS | crate::ty::FLAG_OPAQUE)) == 0 {
                return ty;
            }
            return self.world.normalize_deep(ty);
        }
        if (flags & (crate::ty::FLAG_PARAM | crate::ty::FLAG_ALIAS | crate::ty::FLAG_OPAQUE)) == 0 {
            return ty;
        }
        self.sub_slow(ty)
    }

    fn sub_slow(&mut self, ty: Ty) -> Ty {
        if let Some(&cached) = self.subst_cache.get(&ty) {
            return cached;
        }
        let subbed = self.world.subst_ty(ty, &self.subst);
        let out = self.world.normalize_deep(subbed);
        self.subst_cache.insert(ty, out);
        out
    }

    #[inline(always)]
    fn node_ty(&mut self, node: u32) -> Ty {
        let ty = self.t.ty(node);
        self.sub(ty)
    }

    #[inline(always)]
    fn node_args(&mut self, node: u32) -> Ty {
        let ty = self.t.args(node);
        self.sub(ty)
    }

    fn check_drops(&mut self) -> R<()> {
        self.seen_tys.clear();
        for &ty in &self.t.ty {
            if ty.is_none() || !self.seen_tys.insert(ty) {
                continue;
            }
            let ty = self.sub(ty);
            if self.world.tys.has_param(ty) {
                return unsupported("instance type still generic", NONE);
            }
            if self.world.needs_drop(ty).is_none() {
                return unsupported("type whose drop glue is unknown", NONE);
            }
        }
        for local in &self.t.locals {
            let ty = local.ty;
            if ty.is_none() || !self.seen_tys.insert(ty) {
                continue;
            }
            let ty = self.sub(ty);
            if self.world.tys.has_param(ty) {
                return unsupported("instance type still generic", NONE);
            }
            if self.world.needs_drop(ty).is_none() {
                return unsupported("type whose drop glue is unknown", NONE);
            }
        }
        Ok(())
    }

    #[inline]
    fn lay(&mut self, ty: Ty) -> R<std::sync::Arc<Layout>> {
        let id = layout_fresh(self.world, ty)?;
        Ok(std::sync::Arc::clone(&self.world.layouts[id as usize]))
    }

    #[inline(always)]
    fn lay_basic(&mut self, ty: Ty) -> R<(u64, u32, Repr)> {
        let id = layout_fresh(self.world, ty)?;
        let lay = &self.world.layouts[id as usize];
        Ok((lay.size, lay.align, lay.repr))
    }

    fn dead(&self) -> bool {
        self.b.is_terminated()
    }

    fn scan_addr_taken(&mut self) {
        let def = self.t.def;
        let cache_generic = !self.subst.is_empty();
        if cache_generic
            && let Some(cached) = self.ctx.addr_taken_cache.get(&def)
            && cached.addr_taken.len() == self.addr_taken.len()
        {
            self.addr_taken.copy_from_slice(&cached.addr_taken);
            self.local_mutated.copy_from_slice(&cached.local_mutated);
            self.local_binds.copy_from_slice(&cached.local_binds);
            for &loc in &cached.partial_locals {
                self.partial_locals.insert(loc);
            }
            for &pp in &cached.partial_prefixes {
                self.partial_prefixes.insert(pp);
            }
            return;
        }
        for (i, loc) in self.t.locals.iter().enumerate() {
            if loc.mutable {
                self.local_mutated[i] = true;
            }
        }
        let def = self.t.def;
        if let Some(cids) = self.world.closures_by_parent.get(&def) {
            for &ci in cids {
                for cap in &self.world.closures[ci as usize].captures {
                    if matches!(cap.mode, CaptureMode::ByRef | CaptureMode::ByMutRef) {
                        self.addr_taken[cap.local as usize] = true;
                    }
                }
            }
        }
        let base = self.t.base;
        let count = self.t.ty.len() as u32;
        for node in base..base + count {
            let kind = self.src.kind(node);
            let mut taken_operand = None;
            match kind {
                N::PatIdent | N::SelfParam => {
                    if let Res::Local(local) = self.t.res(node) {
                        let slot = &mut self.local_binds[local as usize];
                        *slot = slot.saturating_add(1);
                    }
                }
                N::ExprAssign | N::ExprAssignOp => {
                    let lhs = self.src.first_child(node).expect("assign lhs");
                    let first = self.src.first(lhs);
                    for n in first..=lhs {
                        if self.src.kind(n) == N::ExprPath
                            && let Res::Local(local) = self.t.res(n)
                        {
                            self.local_mutated[local as usize] = true;
                        }
                    }
                    if kind == N::ExprAssignOp && matches!(self.t.res(node), Res::Def(_)) {
                        self.mark_taken(lhs);
                    }
                }
                N::StmtLet => {
                    let first_d = self.src.first(node);
                    let mut cur = node;
                    let mut found = None;
                    while cur > first_d {
                        cur -= 1;
                        if self.src.kind(cur).category() == nanorust_syntax::Category::Expr {
                            found = Some(cur);
                        }
                        cur = self.src.first(cur);
                    }
                    if found.is_none() {
                        for n in first_d..=node {
                            if self.src.kind(n) == N::PatIdent
                                && let Res::Local(local) = self.t.res(n)
                            {
                                self.local_mutated[local as usize] = true;
                            }
                        }
                    } else {
                        taken_operand = found;
                    }
                }
                N::ExprField => {
                    if let Some((local, path)) = self.local_field_path(node) {
                        self.partial_locals.insert(local);
                        for depth in 0..path.len {
                            self.partial_prefixes.insert((local, path.prefix(depth)));
                        }
                    }
                }
                N::ExprBinary => {
                    if matches!(self.t.res(node), Res::Def(_) | Res::SliceEq(_)) {
                        let (c0, c1) = self.src.first_two_children(node);
                        if let Some(op) = c0 {
                            self.mark_taken(op);
                        }
                        if let Some(op) = c1 {
                            self.mark_taken(op);
                        }
                        continue;
                    }
                }
                N::ExprCall => {
                    if matches!(self.t.res(node), Res::Closure(_) | Res::FnTraitCall)
                        && let Some(target) = self.src.first_child(node)
                    {
                        self.mark_taken(target);
                    }
                }
                N::ExprMethod => {
                    let res = self.t.res(node);
                    let receiver = self.src.first_child(node).expect("method recv");
                    if matches!(res, Res::Closure(_) | Res::FnTraitCall) {
                        self.mark_taken(receiver);
                    } else if matches!(res, Res::Combinator(_)) {
                        let first_d = self.src.first(node);
                        let mut cur = node;
                        while cur > first_d {
                            cur -= 1;
                            if cur != receiver {
                                self.mark_taken(cur);
                            }
                            cur = self.src.first(cur);
                        }
                    }
                    if self.t.adj(receiver).autoref != 0 {
                        taken_operand = Some(receiver);
                    }
                }
                N::ExprUnary => {
                    if matches!(self.t.res(node), Res::Def(_))
                        && let Some(op) = self.src.first_child(node)
                    {
                        self.mark_taken(op);
                    }
                }
                N::ExprRef => {
                    taken_operand = self.src.first_child(node);
                }
                N::ExprMatch => {
                    taken_operand = self.src.first_child(node);
                }
                N::ExprLet => {
                    taken_operand = self.src.first_two_children(node).1;
                }
                _ => {}
            }
            if (self.t.adj(node).overloaded & 1) != 0 {
                self.mark_taken(node);
            }
            if let Some(mut operand) = taken_operand {
                loop {
                    match self.src.kind(operand) {
                        N::ExprParen => operand = self.src.first_child(operand).expect("paren inner"),
                        N::ExprField | N::ExprIndex => {
                            let inner = self.src.first_child(operand).expect("field base");
                            if self.t.adj(inner).derefs == 0 {
                                operand = inner;
                            } else {
                                break;
                            }
                        }
                        _ => break,
                    }
                }
                if self.src.kind(operand) == N::ExprPath
                    && let Res::Local(local) = self.t.res(operand)
                {
                    let by_match = matches!(kind, N::ExprMatch | N::ExprLet | N::StmtLet);
                    if !by_match || self.pattern_borrows(node) {
                        self.addr_taken[local as usize] = true;
                    }
                }
            }
        }
        if cache_generic {
            self.ctx.addr_taken_cache.insert(
                def,
                AddrTakenCache {
                    addr_taken: self.addr_taken.clone(),
                    local_mutated: self.local_mutated.clone(),
                    local_binds: self.local_binds.clone(),
                    partial_locals: self.partial_locals.iter().copied().collect(),
                    partial_prefixes: self.partial_prefixes.iter().copied().collect(),
                },
            );
        }
    }

    fn mark_taken(&mut self, mut operand: u32) {
        loop {
            match self.src.kind(operand) {
                N::ExprParen => operand = self.src.first_child(operand).expect("paren inner"),
                N::ExprField | N::ExprIndex => {
                    let inner = self.src.first_child(operand).expect("field base");
                    if self.t.adj(inner).derefs == 0 {
                        operand = inner;
                    } else {
                        break;
                    }
                }
                _ => break,
            }
        }
        if self.src.kind(operand) == N::ExprPath
            && let Res::Local(local) = self.t.res(operand)
        {
            self.addr_taken[local as usize] = true;
        }
    }

    fn pattern_borrows(&self, node: u32) -> bool {
        let first = self.src.first(node);
        (first..node).any(|child| {
            self.src.kind(child) == N::PatIdent
                && matches!(self.t.res(child), Res::Local(local) if self.t.locals[local as usize].by_ref != 0)
        })
    }

    pub fn lower_fn(self) -> R<nanorust_ir::Body> {
        let mut scratch = LowerScratch::default();
        self.lower_fn_with_scratch(&mut scratch)
    }

    pub fn lower_fn_with_scratch(mut self, scratch_out: &mut LowerScratch) -> R<nanorust_ir::Body> {
        match self.lower_fn_inner() {
            Ok(()) => {
                self.b.seal_all_blocks();
                let (body, builder) = self.b.finish_with_scratch();
                *scratch_out = LowerScratch {
                    builder,
                    locals: self.locals,
                    local_init: self.local_init,
                    addr_taken: self.addr_taken,
                    local_mutated: self.local_mutated,
                    local_binds: self.local_binds,
                    loops: self.loops,
                    scopes: self.scopes,
                    temps: self.temps,
                    pad_scratch: self.pad_scratch,
                    deferred_wilds: self.deferred_wilds,
                    drop_pads: self.drop_pads,
                    entry_params: self.entry_params,
                    param_nodes: self.param_nodes,
                    flags: self.flags,
                    moves: self.moves,
                    partial_locals: self.partial_locals,
                    partial_prefixes: self.partial_prefixes,
                    field_flags: self.field_flags,
                    local_field_flags: self.local_field_flags,
                    seen_tys: self.seen_tys,
                    chain_cache: self.chain_cache,
                    pad_cache: self.pad_cache,
                    subst_cache: self.subst_cache,
                };
                Ok(body)
            }
            Err(err) => {
                *scratch_out = self.into_scratch();
                Err(err)
            }
        }
    }

    fn lower_fn_inner(&mut self) -> R<()> {
        if self.world.async_fns.contains(&self.t.def) {
            return self.lower_async_fn_ctor_and_poll();
        }
        self.scan_addr_taken();
        self.check_drops()?;
        let abi = self.abi.clone();
        self.entry_params.clear();
        self.entry_params.extend_from_slice(self.b.block_params(self.b.entry_block()));
        let mut next = 0;
        if self.ret_pass == Pass::Indirect {
            self.sret = Some(self.entry_params[0]);
            next = 1;
        }
        self.param_nodes.clear();
        self.param_nodes.extend_from_slice(&self.t.params);
        let param_count = self.param_nodes.len();
        for index in 0..param_count {
            let node = self.param_nodes[index];
            let ty = self.node_ty(node);
            let value = match abi.args[index] {
                Pass::Ignore => V::Zst,
                Pass::Direct => {
                    next += 1;
                    V::Scalar(self.entry_params[next - 1])
                }
                Pass::Pair => {
                    next += 2;
                    V::Pair(self.entry_params[next - 2], self.entry_params[next - 1])
                }
                Pass::Indirect | Pass::IndirectOnStack => {
                    next += 1;
                    V::Mem(self.entry_params[next - 1])
                }
                Pass::Cast => {
                    let parts = abi.arg_casts[index].clone();
                    let values: Vec<Value> = self.entry_params[next..next + parts.len()].to_vec();
                    next += parts.len();
                    let addr = self.cast_slot(ty, &parts)?;
                    for ((offset, _), value) in parts.iter().zip(values) {
                        self.b.store(MemFlags::aligned(1), value, addr, *offset as i32);
                    }
                    V::Mem(addr)
                }
                Pass::Unsupported => return unsupported("parameter passing mode", node),
            };
            if self.src.kind(node) == N::SelfParam {
                let Res::Local(local) = self.t.res(node) else {
                    return unsupported("self parameter", node);
                };
                self.bind_local(local, value, ty, true)?;
            } else {
                self.bind_irrefutable(node, value, ty)?;
            }
        }
        let body = self.t.body;
        let value = self.lower_block(body)?;
        if !self.dead() {
            let ty = self.node_ty(body);
            let value = self.apply_value_adj(body, value, ty)?;
            self.emit_return(value)?;
        }
        Ok(())
    }

    fn emit_return(&mut self, value: V) -> R<()> {
        if let Some(acx) = self.async_cx.as_ref() {
            let self_ptr = acx.self_ptr;
            let poll_ty = acx.poll_ty;
            let poll_pass = acx.poll_pass;
            let poll_ret_cast = acx.poll_ret_cast.clone();
            let ready_v = acx.ready_v;
            let done_st = self.b.iconst(Type::I32, u32::MAX as u128);
            self.b.store(MemFlags::aligned(4), done_st, self_ptr, 0);
            let out_ty = self.ret_ty;
            let held = if self.temps.is_empty() && self.scopes.is_empty_items() {
                value
            } else {
                let h = match value {
                    V::Mem(addr) => {
                        let lay = self.lay(out_ty)?;
                        let copy = self.slot(lay.size.max(1), lay.align)?;
                        let len = self.b.iconst(Type::I64, lay.size as u128);
                        self.b.memcpy(copy, addr, len);
                        V::Mem(copy)
                    }
                    other => other,
                };
                self.drop_to(0)?;
                if self.dead() {
                    return Ok(());
                }
                h
            };
            let ready_val = self.construct(poll_ty, ready_v, &[held])?;
            return self.emit_raw_return(ready_val, poll_ty, poll_pass, &poll_ret_cast);
        }
        let ret_ty = self.ret_ty;
        if self.ret_pass == Pass::Indirect && !(self.temps.is_empty() && self.scopes.is_empty_items()) {
            let sret = self.sret.expect("sret");
            self.store(Place::Mem(sret, None), value, ret_ty)?;
            self.drop_to(0)?;
            if !self.dead() {
                self.b.ret(&[]);
            }
            return Ok(());
        }
        let value = if self.temps.is_empty() && self.scopes.is_empty_items() {
            value
        } else {
            let held = match value {
                V::Mem(addr) => {
                    let lay = self.lay(ret_ty)?;
                    let copy = self.slot(lay.size.max(1), lay.align)?;
                    let len = self.b.iconst(Type::I64, lay.size as u128);
                    self.b.memcpy(copy, addr, len);
                    V::Mem(copy)
                }
                other => other,
            };
            self.drop_to(0)?;
            held
        };
        match self.ret_pass {
            Pass::Ignore => self.b.ret(&[]),
            Pass::Direct => {
                let scalar = self.scalar(value, ret_ty)?;
                self.b.ret(&[scalar]);
            }
            Pass::Pair => {
                let (a, b) = self.pair(value, ret_ty)?;
                self.b.ret(&[a, b]);
            }
            Pass::Indirect => {
                let sret = self.sret.expect("sret");
                self.store(Place::Mem(sret, None), value, ret_ty)?;
                self.b.ret(&[]);
            }
            Pass::Cast => {
                let parts = self.abi.ret_cast.clone();
                let values = self.cast_parts(value, ret_ty, &parts)?;
                self.b.ret(&values);
            }
            _ => return unsupported("return passing mode", NONE),
        }
        Ok(())
    }

    fn slot(&mut self, size: u64, align: u32) -> R<Value> {
        if size > nanorust_ir::STACK_SLOT_BYTES_MAX as u64 {
            return unsupported("huge stack slot", NONE);
        }
        let slot = self.b.create_slot(size as u32, align.max(1));
        Ok(self.b.stack_addr(slot, 0))
    }

    fn store_at(&mut self, addr: Value, offset: u64, value: V, ty: Ty) -> R<()> {
        if offset == 0 {
            return self.store(Place::Mem(addr, None), value, ty);
        }
        if let Ok(off_i32) = i32::try_from(offset) {
            let (size, align, repr) = self.lay_basic(ty)?;
            if size == 0 {
                return Ok(());
            }
            match value {
                V::Zst => return Ok(()),
                V::Scalar(v) => {
                    self.b.store(MemFlags::aligned(align), v, addr, off_i32);
                    return Ok(());
                }
                V::Pair(a, b) => {
                    if let Repr::Pair(sa, sb) = repr
                        && let Some(off2) = off_i32.checked_add(second_offset(sa, sb) as i32)
                    {
                        self.b.store(MemFlags::aligned(sa.prim.bytes().min(align)), a, addr, off_i32);
                        self.b.store(MemFlags::aligned(sb.prim.bytes().min(align)), b, addr, off2);
                        return Ok(());
                    } else if size == 16
                        && align >= 8
                        && let Some(off2) = off_i32.checked_add(8)
                    {
                        self.b.store(MemFlags::aligned(8), a, addr, off_i32);
                        self.b.store(MemFlags::aligned(8), b, addr, off2);
                        return Ok(());
                    }
                }
                V::Mem(_) => {}
            }
        }
        let at = self.ptr_add(addr, offset);
        self.store(Place::Mem(at, None), value, ty)
    }

    fn scalar(&mut self, value: V, ty: Ty) -> R<Value> {
        match value {
            V::Scalar(value) => Ok(value),
            V::Mem(addr) => {
                let (_, align, repr) = self.lay_basic(ty)?;
                let Repr::Scalar(scalar) = repr else {
                    return unsupported("scalar of a non-scalar layout", NONE);
                };
                Ok(self.b.load(ir_scalar(scalar), MemFlags::aligned(align), addr, 0))
            }
            _ => unsupported("scalar value expected", NONE),
        }
    }

    fn pair(&mut self, value: V, ty: Ty) -> R<(Value, Value)> {
        match value {
            V::Pair(a, b) => Ok((a, b)),
            V::Mem(addr) => {
                let (_, align, repr) = self.lay_basic(ty)?;
                let Repr::Pair(a, b) = repr else {
                    return unsupported("pair of a non-pair layout", NONE);
                };
                let offset = second_offset(a, b);
                let first = self.b.load(ir_scalar(a), MemFlags::aligned(a.prim.bytes().min(align)), addr, 0);
                let second = self
                    .b
                    .load(ir_scalar(b), MemFlags::aligned(b.prim.bytes().min(align)), addr, offset as i32);
                Ok((first, second))
            }
            _ => unsupported("pair value expected", NONE),
        }
    }

    fn canonical(&mut self, addr: Value, ty: Ty) -> R<V> {
        let (size, align, repr) = self.lay_basic(ty)?;
        Ok(match repr {
            _ if size == 0 => V::Zst,
            Repr::Scalar(scalar) => V::Scalar(self.b.load(ir_scalar(scalar), MemFlags::aligned(align), addr, 0)),
            Repr::Pair(a, b) => {
                let offset = second_offset(a, b);
                let first = self.b.load(ir_scalar(a), MemFlags::aligned(a.prim.bytes().min(align)), addr, 0);
                let second = self
                    .b
                    .load(ir_scalar(b), MemFlags::aligned(b.prim.bytes().min(align)), addr, offset as i32);
                V::Pair(first, second)
            }
            _ => {
                let temp = self.slot(size, align)?;
                let len = self.b.iconst(Type::I64, size as u128);
                self.b.memcpy(temp, addr, len);
                V::Mem(temp)
            }
        })
    }

    pub fn read(&mut self, place: Place, ty: Ty) -> R<V> {
        match place {
            Place::Var(var) => Ok(V::Scalar(self.b.use_var(var))),
            Place::Imm(val) => Ok(V::Scalar(val)),
            Place::ImmPair(a, b) => Ok(V::Pair(a, b)),
            Place::Zst => Ok(V::Zst),
            Place::Mem(addr, _) => self.canonical(addr, ty),
        }
    }

    pub fn store(&mut self, place: Place, value: V, ty: Ty) -> R<()> {
        match place {
            Place::Zst => Ok(()),
            Place::Imm(_) | Place::ImmPair(_, _) => unsupported("store to immutable register local", NONE),
            Place::Var(var) => {
                let value = self.scalar(value, ty)?;
                self.b.def_var(var, value);
                Ok(())
            }
            Place::Mem(addr, _) => {
                let (size, align, repr) = self.lay_basic(ty)?;
                if size == 0 {
                    return Ok(());
                }
                match value {
                    V::Zst => Ok(()),
                    V::Scalar(value) => {
                        self.b.store(MemFlags::aligned(align), value, addr, 0);
                        Ok(())
                    }
                    V::Pair(a, b) => {
                        if let Repr::Pair(sa, sb) = repr {
                            let offset = second_offset(sa, sb);
                            self.b.store(MemFlags::aligned(sa.prim.bytes().min(align)), a, addr, 0);
                            self.b.store(MemFlags::aligned(sb.prim.bytes().min(align)), b, addr, offset as i32);
                            Ok(())
                        } else if size == 16 && align >= 8 {
                            self.b.store(MemFlags::aligned(8), a, addr, 0);
                            self.b.store(MemFlags::aligned(8), b, addr, 8);
                            Ok(())
                        } else {
                            unsupported("pair stored into a non-pair layout", NONE)
                        }
                    }
                    V::Mem(source) => {
                        let len = self.b.iconst(Type::I64, size as u128);
                        self.b.memcpy(addr, source, len);
                        Ok(())
                    }
                }
            }
        }
    }

    fn new_local_place(&mut self, local: u32, ty: Ty) -> R<Place> {
        let (size, align, repr) = self.lay_basic(ty)?;
        if size == 0 {
            if self.needs_drop(ty)? {
                let addr = self.slot(size.max(1), align.max(1))?;
                return Ok(Place::Mem(addr, None));
            }
            return Ok(Place::Zst);
        }
        if let Repr::Scalar(scalar) = repr
            && !self.addr_taken[local as usize]
        {
            return Ok(Place::Var(self.b.declare_var(ir_scalar(scalar))));
        }
        let addr = self.slot(size, align)?;
        Ok(Place::Mem(addr, None))
    }

    fn bind_local(&mut self, local: u32, value: V, ty: Ty, owned: bool) -> R<()> {
        if self.local_init[local as usize] {
            let place = self.locals[local as usize];
            match place {
                Place::Imm(_) => {
                    let val = self.scalar(value, ty)?;
                    self.locals[local as usize] = Place::Imm(val);
                    return Ok(());
                }
                Place::ImmPair(_, _) => {
                    let (a, b) = self.pair(value, ty)?;
                    self.locals[local as usize] = Place::ImmPair(a, b);
                    return Ok(());
                }
                _ => {}
            }
            self.store(place, value, ty)?;
            if let Some(flag) = self.flags.get(local as usize).copied().flatten() {
                self.set_flag(flag, 1);
                self.moves.remove(&local);
            }
            return Ok(());
        }
        self.local_init[local as usize] = true;
        let droppable = self.needs_drop(ty)?;
        if let Some(async_addr) = self.async_cx.as_ref().and_then(|a| a.local_addrs.get(&local).copied()) {
            let (size, _, _) = self.lay_basic(ty)?;
            let place = if size == 0 { Place::Zst } else { Place::Mem(async_addr, None) };
            if size > 0 {
                self.store(place, value, ty)?;
            }
            self.locals[local as usize] = place;
            if droppable {
                let split = self.partial_locals.contains(&local) && self.can_split_ty(ty);
                if split {
                    let mut list = Vec::new();
                    self.register_partial_fields(local, async_addr, ty, FieldPath::default(), &mut list)?;
                    self.local_field_flags.insert(local, list);
                } else {
                    let flag = self.alloc_flag(1);
                    if (local as usize) >= self.flags.len() {
                        self.flags.resize(local as usize + 1, None);
                    }
                    self.flags[local as usize] = Some(flag);
                    self.moves.remove(&local);
                    self.scopes.push_item(Owned::Local {
                        addr: async_addr,
                        flag,
                        ty,
                        local,
                    });
                }
            }
            return Ok(());
        }
        if droppable {
            self.addr_taken[local as usize] = true;
        }
        let place = if let (V::Mem(addr), true) = (value, owned) {
            Place::Mem(addr, None)
        } else if !droppable
            && !self.addr_taken[local as usize]
            && !self.local_mutated[local as usize]
            && self.local_binds[local as usize] == 1
        {
            let (size, _, repr) = self.lay_basic(ty)?;
            if size == 0 {
                Place::Zst
            } else if matches!(repr, Repr::Scalar(_)) {
                let val = self.scalar(value, ty)?;
                Place::Imm(val)
            } else if matches!(repr, Repr::Pair(_, _)) {
                let (a, b) = self.pair(value, ty)?;
                Place::ImmPair(a, b)
            } else {
                let place = self.new_local_place(local, ty)?;
                self.store(place, value, ty)?;
                place
            }
        } else {
            let place = self.new_local_place(local, ty)?;
            self.store(place, value, ty)?;
            place
        };
        self.locals[local as usize] = place;
        if droppable {
            let Place::Mem(addr, _) = place else {
                return unsupported("droppable local outside memory", NONE);
            };
            let split = self.partial_locals.contains(&local) && self.can_split_ty(ty);
            if split {
                let mut list = Vec::new();
                self.register_partial_fields(local, addr, ty, FieldPath::default(), &mut list)?;
                self.local_field_flags.insert(local, list);
            } else {
                let flag = self.alloc_flag(1);
                if (local as usize) >= self.flags.len() {
                    self.flags.resize(local as usize + 1, None);
                }
                self.flags[local as usize] = Some(flag);
                self.moves.remove(&local);
                self.scopes.push_item(Owned::Local { addr, flag, ty, local });
            }
        }
        Ok(())
    }

    fn can_split_ty(&self, ty: Ty) -> bool {
        match self.world.tys.kind(ty) {
            K::Tuple => true,
            K::Adt => {
                let def = self.world.tys.a(ty);
                self.world.kind(def) == DefKind::Struct && !self.world.has_drop_impl(def)
            }
            _ => false,
        }
    }

    fn local_field_path(&self, expr: u32) -> Option<(u32, FieldPath)> {
        let mut rev = [0u32; 4];
        let mut count = 0usize;
        let mut cur = expr;
        while self.src.kind(cur) == N::ExprField {
            if count >= rev.len() {
                return None;
            }
            let Res::Field(index) = self.t.res(cur) else {
                return None;
            };
            let base = self.src.children(cur)[0];
            if self.t.adj(base).derefs != 0 {
                return None;
            }
            rev[count] = index;
            count += 1;
            cur = base;
        }
        if count == 0 || self.src.kind(cur) != N::ExprPath {
            return None;
        }
        let Res::Local(local) = self.t.res(cur) else {
            return None;
        };
        let mut path = FieldPath::default();
        for i in (0..count).rev() {
            path = path.push(rev[i])?;
        }
        Some((local, path))
    }

    fn register_partial_fields(&mut self, local: u32, addr: Value, ty: Ty, prefix: FieldPath, list: &mut Vec<(StackSlot, u32)>) -> R<()> {
        let (lay, fields) = self.field_layout(ty, NONE)?;
        for (index, field_ty) in fields.into_iter().enumerate() {
            if !self.needs_drop(field_ty)? {
                continue;
            }
            let offset = *lay.offsets.get(index).ok_or(Error::Unsupported("field offset", NONE))?;
            let field_addr = if offset == 0 {
                addr
            } else {
                let off = self.b.iconst(Type::Ptr, offset as u128);
                self.b.binary(BinaryOp::Iadd, addr, off)
            };
            let child_path = prefix.push(index as u32);
            if let Some(cp) = child_path
                && self.partial_prefixes.contains(&(local, cp))
                && self.can_split_ty(field_ty)
            {
                self.register_partial_fields(local, field_addr, field_ty, cp, list)?;
                continue;
            }
            let flag = self.alloc_flag(1);
            let key = self.next_field_move;
            self.next_field_move += 1;
            if let Some(cp) = child_path {
                self.field_flags.insert((local, cp), (flag, key));
            }
            list.push((flag, key));
            self.moves.remove(&key);
            self.scopes.push_item(Owned::Local {
                addr: field_addr,
                flag,
                ty: field_ty,
                local: key,
            });
        }
        Ok(())
    }

    fn spill(&mut self, value: V, ty: Ty) -> R<Place> {
        match value {
            V::Mem(addr) => Ok(Place::Mem(addr, None)),
            V::Zst => Ok(Place::Zst),
            _ => {
                let (size, align, _) = self.lay_basic(ty)?;
                let addr = self.slot(size, align)?;
                self.store(Place::Mem(addr, None), value, ty)?;
                Ok(Place::Mem(addr, None))
            }
        }
    }

    fn place_addr(&mut self, place: Place, ty: Ty, node: u32) -> R<Value> {
        match place {
            Place::Mem(addr, _) => Ok(addr),
            Place::Zst => {
                let (_, align, _) = self.lay_basic(ty)?;
                Ok(self.b.iconst(Type::Ptr, align.max(1) as u128))
            }
            Place::ImmPair(a, b) => {
                let spilled = self.spill(V::Pair(a, b), ty)?;
                let Place::Mem(addr, _) = spilled else {
                    return unsupported("address of a register local", node);
                };
                Ok(addr)
            }
            Place::Var(_) | Place::Imm(_) => unsupported("address of a register local", node),
        }
    }

    fn is_fresh_owned_slot(&mut self, value: V, slots_before: usize, ty: Ty) -> bool {
        let V::Mem(addr) = value else {
            return false;
        };
        let nanorust_ir::ValueDef::Result(inst, 0) = self.b.body.values[addr.index()].def else {
            return false;
        };
        let nanorust_ir::InstData::StackAddr { slot, offset: 0 } = self.b.body.insts[inst.index()] else {
            return false;
        };
        if slot.index() < slots_before {
            return false;
        }
        let Ok((size, align, _)) = self.lay_basic(ty) else {
            return false;
        };
        let slot_data = self.b.body.slots[slot.index()];
        if slot_data.size as u64 != size || slot_data.align < align {
            return false;
        }
        if self.temps.iter().any(|o| matches!(*o, Owned::Temp { addr: a, .. } if a == addr)) {
            return false;
        }
        if self.scopes.contains_addr(addr) {
            return false;
        }
        if self.locals.iter().any(|p| matches!(*p, Place::Mem(a, _) if a == addr)) {
            return false;
        }
        true
    }

    fn bind_irrefutable(&mut self, pat: u32, value: V, ty: Ty) -> R<()> {
        self.bind_irrefutable_with_owned(pat, value, ty, false)
    }

    fn bind_irrefutable_with_owned(&mut self, pat: u32, value: V, ty: Ty, owned: bool) -> R<()> {
        if self.src.kind(pat) == N::PatIdent
            && self.src.children(pat).is_empty()
            && let Res::Local(local) = self.t.res(pat)
            && self.t.locals[local as usize].by_ref == 0
            && self.t.adj(pat).derefs == 0
        {
            return self.bind_local(local, value, ty, owned);
        }
        if self.src.kind(pat) == N::PatWild {
            return Ok(());
        }
        let place = self.spill(value, ty)?;
        let needs_drop = self.needs_drop(ty)?;
        let (allow_move, drop_wild) = if needs_drop {
            match self.pat_moves_or_drops_all(pat, ty, false)? {
                Some((moved, wild)) => (moved || wild, wild),
                None => (false, false),
            }
        } else {
            (false, false)
        };
        let prev_move = self.allow_pat_move;
        let prev_wild = self.drop_wild_in_pat;
        self.allow_pat_move = allow_move;
        self.drop_wild_in_pat = drop_wild;
        let fail = self.b.create_block();
        let pat_res = self.test_pat(pat, place, ty, fail);
        self.allow_pat_move = prev_move;
        self.drop_wild_in_pat = prev_wild;
        pat_res?;
        let cont = self.b.current_block();
        self.b.switch_to_block(fail);
        self.b.unreachable();
        if let Some(cont) = cont {
            self.b.switch_to_block(cont);
        }
        Ok(())
    }

    fn lower_block(&mut self, block: u32) -> R<V> {
        self.scopes.push_empty();
        let result = self.lower_block_inner(block);
        let top_empty = self.scopes.top_len() == 0;
        if top_empty {
            self.scopes.pop_discard();
            return result;
        }
        let scope = self.scopes.pop_vec();
        let value = result?;
        if !self.dead() {
            let ignore_moves = nanorust_sim_core::armed(nanorust_sim_core::Canary::FrontDropIgnoresMoves);
            let mut next = self.chain_scopes_and_temps(true)?;
            let mut pads = vec![None; scope.len()];
            for (i, &owned) in scope.iter().enumerate() {
                pads[i] = self.pad_entry_for(next);
                next = self.pad_step_owned(owned, next, ignore_moves)?;
            }
            for i in (0..scope.len()).rev() {
                match scope[i] {
                    Owned::Local { addr, flag, ty, local } => self.drop_local(addr, flag, ty, local, pads[i])?,
                    Owned::Temp { addr, ty } => self.drop_glue(addr, ty, pads[i])?,
                }
            }
        }
        Ok(value)
    }

    fn lower_block_inner(&mut self, block: u32) -> R<V> {
        let stmts = self.src.children(block);
        let last_active = stmts
            .iter()
            .enumerate()
            .rev()
            .find(|(_, stmt)| {
                let k = self.src.kind(**stmt);
                if k == N::StmtExpr || k == N::StmtSemi {
                    let Some(expr) = self.src.children(**stmt).into_iter().find(|c| self.src.kind(*c) != N::Attr) else {
                        return false;
                    };
                    return !self.t.ty(expr).is_none();
                }
                true
            })
            .map(|(idx, _)| idx);
        let mut tail = V::Zst;
        for (index, stmt) in stmts.iter().enumerate() {
            if self.dead() {
                return Ok(V::Zst);
            }
            let last = Some(index) == last_active;
            match self.src.kind(*stmt) {
                N::StmtLet => {
                    if self.t.ty(*stmt).is_none() {
                        continue;
                    }
                    let children = self.src.children(*stmt);
                    let pat = children[0];
                    let ty = self.node_ty(*stmt);
                    let init = children[1..]
                        .iter()
                        .copied()
                        .find(|child| self.src.kind(*child).category() == nanorust_syntax::Category::Expr);
                    let extended = self.world.tys.kind(ty).is_ref();
                    let else_block = children
                        .iter()
                        .copied()
                        .find(|child| self.src.kind(*child) == N::LetElse)
                        .and_then(|node| self.src.children(node).into_iter().find(|inner| self.src.kind(*inner) == N::Block));
                    let result = match (init, else_block) {
                        (Some(init), Some(else_block)) => {
                            if extended {
                                self.no_temps += 1;
                            }
                            let res = self.lower_let_else(pat, init, else_block, ty);
                            if extended {
                                self.no_temps -= 1;
                            }
                            res
                        }
                        (Some(init), None) if extended => {
                            let saved_temps = std::mem::take(&mut self.temps);
                            let prev_no = self.no_temps;
                            self.no_temps = 0;
                            let value = self.operand(init);
                            self.no_temps = prev_no;
                            let ext_temps = std::mem::take(&mut self.temps);
                            self.temps = saved_temps;
                            match value {
                                Ok(value) if !self.dead() => {
                                    self.scopes.extend_top(ext_temps);
                                    self.bind_irrefutable(pat, value, ty)
                                }
                                Ok(_) => Ok(()),
                                Err(error) => Err(error),
                            }
                        }
                        (Some(init), None) => {
                            let mut init_inner = init;
                            while self.src.kind(init_inner) == N::ExprParen {
                                init_inner = self.src.children(init_inner)[0];
                            }
                            let init_is_place = matches!(self.src.kind(init_inner), N::ExprField | N::ExprIndex)
                                || (self.src.kind(init_inner) == N::ExprUnary && self.src.tok(self.src.lo(init_inner)) == T::Star)
                                || (self.src.kind(init_inner) == N::ExprPath && matches!(self.t.res(init_inner), Res::Local(_)));
                            let use_place = init_is_place && self.needs_drop(ty).unwrap_or(false) && !self.pat_moves_any(pat)?;
                            if use_place {
                                match self.place_or_temp(init) {
                                    Ok(place) if !self.dead() => {
                                        let prev_move = self.allow_pat_move;
                                        let prev_wild = self.drop_wild_in_pat;
                                        self.allow_pat_move = false;
                                        self.drop_wild_in_pat = false;
                                        let fail = self.b.create_block();
                                        let pat_res = self.test_pat(pat, place, ty, fail);
                                        self.allow_pat_move = prev_move;
                                        self.drop_wild_in_pat = prev_wild;
                                        pat_res?;
                                        let cont = self.b.current_block();
                                        self.b.switch_to_block(fail);
                                        self.b.unreachable();
                                        if let Some(cont) = cont {
                                            self.b.switch_to_block(cont);
                                        }
                                        Ok(())
                                    }
                                    Ok(_) => Ok(()),
                                    Err(error) => Err(error),
                                }
                            } else {
                                let slots_before = self.b.body.slots.len();
                                let value = self.operand(init);
                                match value {
                                    Ok(value) if !self.dead() => {
                                        if self.src.kind(pat) == N::PatWild {
                                            if self.needs_drop(ty)? {
                                                self.hold_temp(value, ty)?;
                                            }
                                            Ok(())
                                        } else {
                                            let owned = self.is_fresh_owned_slot(value, slots_before, ty);
                                            self.bind_irrefutable_with_owned(pat, value, ty, owned)
                                        }
                                    }
                                    Ok(_) => Ok(()),
                                    Err(error) => Err(error),
                                }
                            }
                        }
                        (None, _) => self.declare_uninit(pat, ty),
                    };
                    result?;
                    self.flush_temps()?;
                }
                N::StmtSemi => {
                    let Some(expr) = self
                        .src
                        .children(*stmt)
                        .into_iter()
                        .find(|&c| self.src.kind(c).category() == nanorust_syntax::Category::Expr)
                    else {
                        continue;
                    };
                    if self.t.ty(expr).is_none() {
                        continue;
                    }
                    let ty = self.node_ty(expr);
                    let value = self.operand(expr)?;
                    if !self.dead() && self.needs_drop(ty)? {
                        self.hold_temp(value, ty)?;
                    }
                    self.flush_temps()?;
                }
                N::StmtExpr => {
                    let Some(expr) = self
                        .src
                        .children(*stmt)
                        .into_iter()
                        .find(|&c| self.src.kind(c).category() == nanorust_syntax::Category::Expr)
                    else {
                        continue;
                    };
                    if self.t.ty(expr).is_none() {
                        continue;
                    }
                    let value = self.operand(expr)?;
                    if last {
                        tail = value;
                    }
                    self.flush_temps()?;
                }
                N::StmtEmpty | N::StmtItem | N::StmtMac => {}
                k if k.category() == nanorust_syntax::Category::Expr => {
                    let _ = self.operand(*stmt)?;
                    self.flush_temps()?;
                }
                _ => return unsupported("statement kind", *stmt),
            }
        }
        Ok(tail)
    }

    fn lower_let_else(&mut self, pat: u32, init: u32, else_block: u32, ty: Ty) -> R<()> {
        let needs_drop = self.needs_drop(ty)?;
        let mut init_inner = init;
        while self.src.kind(init_inner) == N::ExprParen {
            init_inner = self.src.children(init_inner)[0];
        }
        let init_is_place = matches!(self.src.kind(init_inner), N::ExprField | N::ExprIndex)
            || (self.src.kind(init_inner) == N::ExprUnary && self.src.tok(self.src.lo(init_inner)) == T::Star)
            || (self.src.kind(init_inner) == N::ExprPath && matches!(self.t.res(init_inner), Res::Local(_)));
        let use_place = self.world.tys.kind(ty) == K::Slice || (needs_drop && init_is_place && !self.pat_moves_any(pat)?);
        let saved_temps = std::mem::take(&mut self.temps);
        let prev_no = self.no_temps;
        self.no_temps = 0;
        let init_res = if use_place {
            self.place_or_temp(init).map(|p| (p, false))
        } else {
            self.operand(init).and_then(|v| {
                if self.dead() {
                    Ok((Place::Zst, true))
                } else {
                    self.spill(v, ty).map(|p| (p, true))
                }
            })
        };
        self.no_temps = prev_no;
        let init_temps = std::mem::take(&mut self.temps);
        self.temps = saved_temps;
        let (place, owns_place) = init_res?;
        if self.dead() {
            return Ok(());
        }
        let (moved_all, drop_wild) = if needs_drop && owns_place {
            match self.pat_moves_or_drops_all(pat, ty, true)? {
                Some((moved, wild)) if moved => (true, wild),
                _ => (false, false),
            }
        } else {
            (false, false)
        };
        let scope_mark = self.scopes.top_len();
        let temp_mark = self.temps.len();
        let fail_moves = self.moves.clone();
        let fail = self.b.create_block();
        self.test_pat_two_phase(pat, place, ty, fail, moved_all, drop_wild)?;
        if needs_drop
            && owns_place
            && !moved_all
            && let Place::Mem(addr, _) = place
        {
            let flag = self.alloc_flag(1);
            self.scopes.push_item(Owned::Local {
                local: NONE,
                addr,
                ty,
                flag,
            });
        }
        let cont = self.b.current_block();
        let cont_moves = self.moves.clone();
        let cont_scope = self.scopes.split_off_top(scope_mark);
        let cont_temps = self.temps.split_off(temp_mark);
        let outer_temps = std::mem::take(&mut self.temps);
        self.moves = fail_moves;
        self.b.switch_to_block(fail);
        if needs_drop
            && owns_place
            && let Place::Mem(addr, _) = place
        {
            let pad = self.cleanup_pad()?;
            self.drop_glue(addr, ty, pad)?;
        }
        for item in init_temps.iter().rev().copied() {
            if self.dead() {
                break;
            }
            let pad = self.cleanup_pad()?;
            match item {
                Owned::Temp { addr, ty: ity } => self.drop_glue(addr, ity, pad)?,
                Owned::Local {
                    addr,
                    flag,
                    ty: ity,
                    local,
                } => self.drop_local(addr, flag, ity, local, pad)?,
            }
        }
        if !self.dead() {
            let prev_else_no = self.no_temps;
            self.no_temps = 0;
            let else_res = self.lower_block(else_block);
            self.no_temps = prev_else_no;
            else_res?;
            if !self.dead() {
                self.b.unreachable();
            }
        }
        self.scopes.extend_top(cont_scope);
        self.temps = outer_temps;
        self.temps.extend(init_temps);
        self.temps.extend(cont_temps);
        self.moves = cont_moves;
        if let Some(cont) = cont {
            self.b.switch_to_block(cont);
        }
        Ok(())
    }

    fn declare_uninit(&mut self, pat: u32, ty: Ty) -> R<()> {
        match self.src.kind(pat) {
            N::PatIdent => {
                let Res::Local(local) = self.t.res(pat) else {
                    return unsupported("uninitialized let", pat);
                };
                let place = self.new_local_place(local, ty)?;
                if let Place::Var(var) = place {
                    let lay = self.lay(ty)?;
                    if let Repr::Scalar(scalar) = lay.repr {
                        let zero = self.zero(ir_scalar(scalar));
                        self.b.def_var(var, zero);
                    }
                }
                self.locals[local as usize] = place;
                Ok(())
            }
            N::PatWild => Ok(()),
            N::PatTuple => {
                let elems = self.world.tys.args_of(ty).to_vec();
                for (child, elem_ty) in self.src.children(pat).into_iter().zip(elems) {
                    self.declare_uninit(child, elem_ty)?;
                }
                Ok(())
            }
            _ => unsupported("uninitialized destructuring let", pat),
        }
    }

    fn zero(&mut self, ty: Type) -> Value {
        if ty.is_float() {
            self.b.fconst(ty, 0)
        } else {
            self.b.iconst(ty, 0)
        }
    }

    fn operand(&mut self, expr: u32) -> R<V> {
        if self.dead() {
            return Ok(V::Zst);
        }
        let saved_mut = self.want_mut;
        self.want_mut = false;
        let res = self.operand_inner(expr);
        self.want_mut = saved_mut;
        res
    }

    fn operand_inner(&mut self, expr: u32) -> R<V> {
        let adj = self.t.adj(expr);
        let ty = self.node_ty(expr);
        if adj.derefs > 0 || adj.autoref > 0 {
            let (place, place_ty) = self.adjusted_place_mut(expr, adj.autoref == 2)?;
            if self.dead() {
                return Ok(V::Zst);
            }
            if adj.autoref > 0 {
                let addr = self.place_addr(place, place_ty, expr)?;
                let val = match place {
                    Place::Mem(_, Some(meta)) => V::Pair(addr, meta),
                    _ => V::Scalar(addr),
                };
                let ref_ty = self.world.tys.reference(place_ty, adj.autoref == 2);
                return self.apply_coerce(expr, val, ref_ty);
            }
            return self.read(place, place_ty);
        }
        let value = self.expr(expr)?;
        if self.dead() {
            return Ok(V::Zst);
        }
        self.apply_coerce(expr, value, ty)
    }

    fn apply_coerce(&mut self, expr: u32, value: V, ty: Ty) -> R<V> {
        match self.t.adj(expr).coerce {
            Coerce::Unsize => {
                let pointee = self.world.tys.inner(ty);
                if self.world.tys.kind(pointee) != K::Array {
                    return unsupported("unsize coercion source", expr);
                }
                let len = self.world.tys.b(pointee);
                let ptr = self.scalar(value, ty)?;
                let len = self.b.iconst(Type::I64, len as u128);
                Ok(V::Pair(ptr, len))
            }
            Coerce::UnsizeDyn(target_ty) => {
                let target_ty = self.sub(target_ty);
                let tk = self.world.tys.kind(target_ty);
                let (src_inner, dyn_ty) = if tk.is_ref() || tk.is_ptr() {
                    (self.world.tys.inner(ty), self.world.tys.inner(target_ty))
                } else if tk == K::Adt && self.world.tys.kind(ty) == K::Adt {
                    let path = self.world.path(self.world.tys.a(ty));
                    if path.ends_with("::Box") || path.ends_with("::Arc") || path.ends_with("::Rc") {
                        (self.world.tys.arg(ty, 0), self.world.tys.arg(target_ty, 0))
                    } else if path.ends_with("::Pin") {
                        let inner_a = self.world.tys.arg(ty, 0);
                        let inner_e = self.world.tys.arg(target_ty, 0);
                        if self.world.tys.kind(inner_e).is_ref() {
                            (self.world.tys.inner(inner_a), self.world.tys.inner(inner_e))
                        } else if self.world.tys.kind(inner_e) == K::Adt && !self.world.tys.args_of(inner_e).is_empty() {
                            (self.world.tys.arg(inner_a, 0), self.world.tys.arg(inner_e, 0))
                        } else {
                            return unsupported("pin unsize to dyn", expr);
                        }
                    } else {
                        return unsupported("smart pointer unsize to dyn", expr);
                    }
                } else {
                    return unsupported("unsize coercion to dyn", expr);
                };
                if self.world.tys.kind(dyn_ty) != K::Dyn {
                    return unsupported("unsize coercion target is not dyn", expr);
                }
                if self.world.tys.kind(src_inner) == K::Dyn {
                    let (data_ptr, src_vt_raw) = match value {
                        V::Pair(a, b) => (a, b),
                        V::Mem(addr) => {
                            let (size, align, repr) = self.lay_basic(ty)?;
                            match repr {
                                Repr::Pair(a, b) => {
                                    let offset = second_offset(a, b);
                                    let first = self.b.load(ir_scalar(a), MemFlags::aligned(a.prim.bytes().min(align)), addr, 0);
                                    let second =
                                        self.b
                                            .load(ir_scalar(b), MemFlags::aligned(b.prim.bytes().min(align)), addr, offset as i32);
                                    (first, second)
                                }
                                Repr::Memory if size == 16 && align == 8 => {
                                    let first = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, 0);
                                    let second = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, 8);
                                    (first, second)
                                }
                                _ => return unsupported("pair of a non-pair layout", expr),
                            }
                        }
                        _ => return unsupported("pair value expected", expr),
                    };
                    let src_vt = if self.b.body.value_type(src_vt_raw) == Type::Ptr {
                        src_vt_raw
                    } else {
                        self.b.cast(CastOp::Bitcast, Type::Ptr, src_vt_raw)
                    };
                    let src_dyn_id = self.world.tys.a(src_inner);
                    let dst_dyn_id = self.world.tys.a(dyn_ty);
                    let Some((src_trait, src_args)) = self.world.dyn_principal_trait(src_dyn_id) else {
                        return unsupported("dyn upcast without source principal trait", expr);
                    };
                    let Some((dst_trait, _)) = self.world.dyn_principal_trait(dst_dyn_id) else {
                        return unsupported("dyn upcast without target principal trait", expr);
                    };
                    if src_trait == dst_trait {
                        return Ok(V::Pair(data_ptr, src_vt));
                    }
                    let methods_len = self.world.trait_vtable_methods(src_trait).len();
                    let sups = self.vtable_supertraits(src_trait, src_inner, &src_args);
                    let Some(sup_idx) = sups.iter().position(|(st, _)| *st == dst_trait) else {
                        return unsupported("dyn upcast supertrait not in vtable", expr);
                    };
                    let dst_vt = self
                        .b
                        .load(Type::Ptr, MemFlags::aligned(8), src_vt, ((3 + methods_len + sup_idx) * 8) as i32);
                    return Ok(V::Pair(data_ptr, dst_vt));
                }
                let data_ptr = self.scalar(value, ty)?;
                let dyn_id = self.world.tys.a(dyn_ty);
                let vtable = self.ensure_vtable(src_inner, dyn_id, expr)?;
                let vtable_ptr = self.b.data_addr(vtable, 0);
                Ok(V::Pair(data_ptr, vtable_ptr))
            }
            Coerce::ClosureToFnPtr => {
                let id = self.world.tys.a(ty);
                let cargs = self.world.tys.args_small(ty);
                let abi = self.ensure_closure_fn(id, &cargs, expr)?;
                Ok(V::Scalar(self.b.func_addr(abi.func)))
            }
            Coerce::FnItemToFnPtr => {
                let def = self.world.tys.a(ty);
                let fargs = self.world.tys.args_small(ty);
                let args_tuple = self.world.tys.tuple(&fargs);
                let abi = self.abi_for(def, args_tuple, expr)?;
                Ok(V::Scalar(self.b.func_addr(abi.func)))
            }
            _ => Ok(value),
        }
    }

    fn apply_value_adj(&mut self, expr: u32, value: V, ty: Ty) -> R<V> {
        let adj = self.t.adj(expr);
        if adj.derefs == 0 && adj.autoref == 0 {
            return self.apply_coerce(expr, value, ty);
        }
        let mut place = self.spill(value, ty)?;
        let mut cur_ty = ty;
        let want_mut = adj.autoref == 2;
        for step in 0..adj.derefs {
            if adj.overloaded & (1 << step) != 0 {
                let mutable = want_mut;
                let Some((target, _)) = self.world.deref_target(cur_ty) else {
                    return unsupported("Deref target", expr);
                };
                let addr = self.place_addr(place, cur_ty, expr)?;
                let result = if let Some(inlined) = self.try_inline_deref(addr, cur_ty, target)? {
                    inlined
                } else {
                    let Some(method) = self
                        .world
                        .lang_def(if mutable { "deref_mut" } else { "deref" })
                        .and_then(|trait_def| self.world.trait_method(trait_def, if mutable { "deref_mut" } else { "deref" }))
                    else {
                        return unsupported("Deref lang item", expr);
                    };
                    let self_ref = self.world.tys.reference(cur_ty, mutable);
                    let target_ref = self.world.tys.reference(target, mutable);
                    let args = self.world.tys.tuple(&[cur_ty]);
                    let abi = self.abi_for(method, args, expr)?;
                    let self_val = match place {
                        Place::Mem(_, Some(meta)) => V::Pair(addr, meta),
                        _ => V::Scalar(addr),
                    };
                    self.call_args(&abi, &[(self_val, self_ref)], target_ref)?
                };
                if self.dead() {
                    return Ok(V::Zst);
                }
                let lay = self.lay(target)?;
                place = match result {
                    V::Scalar(ptr) => {
                        if lay.size == 0 && lay.repr != Repr::Unsized {
                            Place::Zst
                        } else {
                            Place::Mem(ptr, None)
                        }
                    }
                    V::Pair(ptr, meta) => Place::Mem(ptr, Some(meta)),
                    _ => return unsupported("deref coercion result", expr),
                };
                cur_ty = target;
                continue;
            }
            let val = self.read(place, cur_ty)?;
            let pointee = if self.world.tys.kind(cur_ty) == K::Adt {
                self.world.tys.arg(cur_ty, 0)
            } else {
                self.world.tys.inner(cur_ty)
            };
            let lay = self.lay(pointee)?;
            place = match val {
                V::Scalar(ptr) => {
                    if lay.size == 0 && lay.repr != Repr::Unsized {
                        Place::Zst
                    } else {
                        Place::Mem(ptr, None)
                    }
                }
                V::Pair(ptr, meta) => Place::Mem(ptr, Some(meta)),
                _ => return unsupported("deref value", expr),
            };
            cur_ty = pointee;
        }
        if adj.autoref > 0 {
            let addr = self.place_addr(place, cur_ty, expr)?;
            let val = match place {
                Place::Mem(_, Some(meta)) => V::Pair(addr, meta),
                _ => V::Scalar(addr),
            };
            let ref_ty = self.world.tys.reference(cur_ty, adj.autoref == 2);
            return self.apply_coerce(expr, val, ref_ty);
        }
        let read_val = self.read(place, cur_ty)?;
        self.apply_coerce(expr, read_val, cur_ty)
    }

    fn lower_slice_range_place(&mut self, place: Place, base_ty: Ty, elem: Ty, len: Value, range: (V, Ty), expr: u32) -> R<Place> {
        let (range_val, range_ty) = range;
        let def = self.world.tys.a(range_ty);
        let zero = self.b.iconst(Type::I64, 0);
        let one = self.b.iconst(Type::I64, 1);
        let rplace = self.spill(range_val, range_ty)?;
        let (start, end) = if self.world.lang_def("RangeFull") == Some(def) {
            (zero, len)
        } else if self.world.lang_def("Range") == Some(def) {
            let sp = self.project_field(rplace, range_ty, NONE, 0, expr)?;
            let ep = self.project_field(rplace, range_ty, NONE, 1, expr)?;
            let sv = self.read(sp, Tys::USIZE)?;
            let ev = self.read(ep, Tys::USIZE)?;
            (self.scalar(sv, Tys::USIZE)?, self.scalar(ev, Tys::USIZE)?)
        } else if self.world.lang_def("RangeFrom") == Some(def) {
            let sp = self.project_field(rplace, range_ty, NONE, 0, expr)?;
            let sv = self.read(sp, Tys::USIZE)?;
            (self.scalar(sv, Tys::USIZE)?, len)
        } else if self.world.lang_def("RangeTo") == Some(def) {
            let ep = self.project_field(rplace, range_ty, NONE, 0, expr)?;
            let ev = self.read(ep, Tys::USIZE)?;
            (zero, self.scalar(ev, Tys::USIZE)?)
        } else if self.world.lang_def("RangeToInclusive") == Some(def) {
            let ep = self.project_field(rplace, range_ty, NONE, 0, expr)?;
            let ev = self.read(ep, Tys::USIZE)?;
            let e = self.scalar(ev, Tys::USIZE)?;
            (zero, self.b.binary(BinaryOp::Iadd, e, one))
        } else if self.world.lang_def("RangeInclusive") == Some(def) {
            let sp = self.project_field(rplace, range_ty, NONE, 0, expr)?;
            let ep = self.project_field(rplace, range_ty, NONE, 1, expr)?;
            let sv = self.read(sp, Tys::USIZE)?;
            let ev = self.read(ep, Tys::USIZE)?;
            let e = self.scalar(ev, Tys::USIZE)?;
            (self.scalar(sv, Tys::USIZE)?, self.b.binary(BinaryOp::Iadd, e, one))
        } else {
            return unsupported("slice range kind", expr);
        };
        let ok1 = self.b.icmp(IntCC::Ule, start, end);
        let ok2 = self.b.icmp(IntCC::Ule, end, len);
        let ok = self.b.binary(BinaryOp::Band, ok1, ok2);
        let good = self.b.create_block();
        let bad = self.b.create_block();
        self.b.brif(ok, good, &[], bad, &[]);
        self.b.switch_to_block(bad);
        self.b.set_cold(bad);
        let location = self.location(expr)?;
        self.panic_call("panic_bounds_check", &[end, len, location])?;
        self.b.switch_to_block(good);
        let new_len = self.b.binary(BinaryOp::Isub, end, start);
        let lay = self.lay(elem)?;
        let base_addr = self.place_addr(place, base_ty, expr)?;
        let ptr = if lay.size == 0 {
            base_addr
        } else {
            let sz = self.b.iconst(Type::I64, lay.size as u128);
            let mul = self.b.binary(BinaryOp::Imul, start, sz);
            let off = self.b.cast(CastOp::Bitcast, Type::Ptr, mul);
            self.b.binary(BinaryOp::Iadd, base_addr, off)
        };
        Ok(Place::Mem(ptr, Some(new_len)))
    }

    fn adjusted_place(&mut self, expr: u32) -> R<(Place, Ty)> {
        let adj = self.t.adj(expr);
        let mut ty = self.node_ty(expr);
        let mut place = self.place(expr)?;
        for step in 0..adj.derefs {
            if self.dead() {
                return Ok((Place::Zst, ty));
            }
            let Some((pointee, overloaded)) = self.world.deref_target(ty) else {
                return unsupported("deref of a type without Deref", expr);
            };
            if overloaded != (adj.overloaded & (1 << step) != 0) {
                return unsupported("deref kind changed after substitution", expr);
            }
            let value = if overloaded {
                let mutable = adj.autoref == 2 || self.want_mut;
                let addr = self.place_addr(place, ty, expr)?;
                if let Some(inlined) = self.try_inline_deref(addr, ty, pointee)? {
                    inlined
                } else {
                    let Some(method) = self.world.lang_def(if mutable { "deref_mut" } else { "deref" }) else {
                        return unsupported("Deref lang item", expr);
                    };
                    let method = match self.world.trait_method(method, if mutable { "deref_mut" } else { "deref" }) {
                        Some(item) => item,
                        None => method,
                    };
                    let self_ref = self.world.tys.reference(ty, mutable);
                    let target_ref = self.world.tys.reference(pointee, mutable);
                    let args = self.world.tys.tuple(&[ty]);
                    let abi = self.abi_for(method, args, expr)?;
                    let self_val = match place {
                        Place::Mem(_, Some(meta)) => V::Pair(addr, meta),
                        _ => V::Scalar(addr),
                    };
                    self.call_args(&abi, &[(self_val, self_ref)], target_ref)?
                }
            } else {
                self.read(place, ty)?
            };
            place = match value {
                V::Scalar(ptr) => Place::Mem(ptr, None),
                V::Pair(ptr, meta) => Place::Mem(ptr, Some(meta)),
                V::Mem(addr) => {
                    let lay = self.lay(ty)?;
                    match lay.repr {
                        Repr::Pair(..) => {
                            let (ptr, meta) = self.pair(value, ty)?;
                            Place::Mem(ptr, Some(meta))
                        }
                        Repr::Scalar(..) => {
                            let ptr = self.scalar(value, ty)?;
                            Place::Mem(ptr, None)
                        }
                        _ if matches!(self.world.tys.kind(pointee), K::Dyn | K::Slice | K::Str) && lay.size >= 16 => {
                            let ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, 0);
                            let meta = self.b.load(Type::I64, MemFlags::aligned(8), addr, 8);
                            Place::Mem(ptr, Some(meta))
                        }
                        _ if lay.size == 8 => {
                            let ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, 0);
                            Place::Mem(ptr, None)
                        }
                        _ => return unsupported("deref of a non-pointer", expr),
                    }
                }
                _ => return unsupported("deref of a non-pointer", expr),
            };
            let lay = self.lay(pointee)?;
            if lay.size == 0 && lay.repr != Repr::Unsized {
                place = Place::Zst;
            }
            ty = pointee;
        }
        Ok((place, ty))
    }

    fn place(&mut self, expr: u32) -> R<Place> {
        match self.src.kind(expr) {
            N::ExprParen => {
                let inner = self.src.children(expr)[0];
                let (place, _) = self.adjusted_place(inner)?;
                Ok(place)
            }
            N::ExprPath => match self.t.res(expr) {
                Res::Local(local) => {
                    let place = self.locals[local as usize];
                    Ok(place)
                }
                Res::Def(def) if self.world.kind(def) == DefKind::Static && !self.world.tls_statics.contains_key(&def) => {
                    let ty = self.node_ty(expr);
                    let id = self.static_data(def, ty, expr)?;
                    let ptr = self.b.data_addr(id, 0);
                    Ok(Place::Mem(ptr, None))
                }
                Res::Def(def)
                    if !self.want_mut
                        && self.t.adj(expr).coerce == Coerce::None
                        && matches!(self.world.kind(def), DefKind::Const | DefKind::AssocConst) =>
                {
                    if let Some(promoted) = self.try_promote_const_place(expr)? {
                        return Ok(promoted);
                    }
                    let value = self.expr(expr)?;
                    let ty = self.node_ty(expr);
                    self.spill(value, ty)
                }
                _ => {
                    let value = self.expr(expr)?;
                    let ty = self.node_ty(expr);
                    self.spill(value, ty)
                }
            },
            N::ExprField => {
                let base = self.src.children(expr)[0];
                let (place, base_ty) = self.adjusted_place(base)?;
                let Res::Field(index) = self.t.res(expr) else {
                    return unsupported("field resolution", expr);
                };
                self.project_field(place, base_ty, NONE, index, expr)
            }
            N::ExprIndex if matches!(self.t.res(expr), Res::Def(_)) => {
                let Res::Def(index_def) = self.t.res(expr) else {
                    return unsupported("index resolution", expr);
                };
                let children = self.src.children(expr);
                let mutable = self.want_mut;
                let (place, base_ty) = self.adjusted_place(children[0])?;
                self.want_mut = false;
                let index_ty = self.node_ty(children[1]);
                let index = self.operand(children[1]);
                self.want_mut = mutable;
                let index = index?;
                if self.dead() {
                    return Ok(Place::Zst);
                }
                let method = if mutable {
                    match self
                        .world
                        .lang_def("index_mut")
                        .and_then(|trait_def| self.world.trait_method(trait_def, "index_mut"))
                    {
                        Some(method) => method,
                        None => return unsupported("IndexMut lang item", expr),
                    }
                } else {
                    index_def
                };
                let output = self.node_ty(expr);
                if let Some(inlined) = self.try_lower_vec_index(place, base_ty, index, index_ty, output, expr)? {
                    return Ok(inlined);
                }
                if let Some(inlined) = self.try_lower_str_index(place, base_ty, index, index_ty, output, expr)? {
                    return Ok(inlined);
                }
                if !mutable && let Some(inlined) = self.try_lower_btree_index(place, base_ty, index, index_ty, output, expr)? {
                    return Ok(inlined);
                }
                if !mutable && let Some(inlined) = self.try_lower_hashmap_index(place, base_ty, index, index_ty, output, expr)? {
                    return Ok(inlined);
                }
                let addr = self.place_addr(place, base_ty, expr)?;
                let (eff_base_ty, base_value) = if self.world.tys.kind(base_ty) == K::Array {
                    let slice_ty = self.world.tys.slice(self.world.tys.inner(base_ty));
                    let len = self.b.iconst(Type::I64, self.world.tys.b(base_ty) as u128);
                    (slice_ty, V::Pair(addr, len))
                } else {
                    let val = match place {
                        Place::Mem(_, Some(meta)) => V::Pair(addr, meta),
                        _ => V::Scalar(addr),
                    };
                    (base_ty, val)
                };
                let base_ref = self.world.tys.reference(eff_base_ty, mutable);
                let output_ref = self.world.tys.reference(output, mutable);
                let args = self.world.tys.tuple(&[eff_base_ty, index_ty]);
                let abi = self.abi_for(method, args, expr)?;
                let mut values = vec![(base_value, base_ref), (index, index_ty)];
                if abi.args.len() == 3 {
                    let token = self.src.hi(children[0]);
                    let location = self.location_token(token)?;
                    let location_ty = self.world.tys.ptr(Tys::UNIT, false);
                    values.push((V::Scalar(location), location_ty));
                }
                let result = self.call_args(&abi, &values, output_ref)?;
                if self.dead() {
                    return Ok(Place::Zst);
                }
                Ok(match result {
                    V::Scalar(ptr) => Place::Mem(ptr, None),
                    V::Pair(ptr, meta) => Place::Mem(ptr, Some(meta)),
                    _ => return unsupported("index result", expr),
                })
            }
            N::ExprIndex => {
                let children = self.src.children(expr);
                let (place, base_ty) = self.adjusted_place(children[0])?;
                let index_ty = self.node_ty(children[1]);
                let index_val = self.operand(children[1])?;
                if self.dead() {
                    return Ok(Place::Zst);
                }
                let (elem, len) = match self.world.tys.kind(base_ty) {
                    K::Array => {
                        let len = self.world.tys.b(base_ty);
                        (self.world.tys.inner(base_ty), self.b.iconst(Type::I64, len as u128))
                    }
                    K::Slice => match place {
                        Place::Mem(_, Some(meta)) => (self.world.tys.inner(base_ty), meta),
                        _ => return unsupported("slice place without a length", expr),
                    },
                    _ => return unsupported("index base", expr),
                };
                if index_ty != Tys::USIZE {
                    return self.lower_slice_range_place(place, base_ty, elem, len, (index_val, index_ty), expr);
                }
                let index = self.scalar(index_val, Tys::USIZE)?;
                let ok = self.b.icmp(IntCC::Ult, index, len);
                let good = self.b.create_block();
                let bad = self.b.create_block();
                self.b.brif(ok, good, &[], bad, &[]);
                self.b.switch_to_block(bad);
                self.b.set_cold(bad);
                let location = self.location(expr)?;
                self.panic_call("panic_bounds_check", &[index, len, location])?;
                self.b.switch_to_block(good);
                let lay = self.lay(elem)?;
                if lay.size == 0 {
                    return Ok(Place::Zst);
                }
                let addr = self.place_addr(place, base_ty, expr)?;
                let size = self.b.iconst(Type::I64, lay.size as u128);
                let offset = self.b.binary(BinaryOp::Imul, index, size);
                let offset = self.b.cast(CastOp::Bitcast, Type::Ptr, offset);
                let addr = self.b.binary(BinaryOp::Iadd, addr, offset);
                Ok(Place::Mem(addr, None))
            }
            N::ExprUnary if self.src.tok(self.src.lo(expr)) == T::Star => {
                let inner = self.src.children(expr)[0];
                if let Res::Def(deref_def) = self.t.res(expr) {
                    let mutable = self.want_mut;
                    let (place, base_ty) = self.adjusted_place(inner)?;
                    let pointee = self.node_ty(expr);
                    let addr = self.place_addr(place, base_ty, expr)?;
                    let result = if let Some(inlined) = self.try_inline_deref(addr, base_ty, pointee)? {
                        inlined
                    } else {
                        let method = if mutable {
                            self.world
                                .lang_def("deref_mut")
                                .and_then(|trait_def| self.world.trait_method(trait_def, "deref_mut"))
                                .ok_or(Error::Unsupported("DerefMut lang item", expr))?
                        } else {
                            deref_def
                        };
                        let self_ref = self.world.tys.reference(base_ty, mutable);
                        let target_ref = self.world.tys.reference(pointee, mutable);
                        let args = self.world.tys.tuple(&[base_ty]);
                        let abi = self.abi_for(method, args, expr)?;
                        self.call_args(&abi, &[(V::Scalar(addr), self_ref)], target_ref)?
                    };
                    if self.dead() {
                        return Ok(Place::Zst);
                    }
                    let lay = self.lay(pointee)?;
                    return Ok(match result {
                        V::Scalar(ptr) => {
                            if lay.size == 0 && lay.repr != Repr::Unsized {
                                Place::Zst
                            } else {
                                Place::Mem(ptr, None)
                            }
                        }
                        V::Pair(ptr, meta) => Place::Mem(ptr, Some(meta)),
                        _ => return unsupported("deref result", expr),
                    });
                }
                let inner_ty = self.adjusted_ty(inner);
                let is_box =
                    self.world.tys.kind(inner_ty) == K::Adt && self.world.lang_def("owned_box") == Some(self.world.tys.a(inner_ty));
                let value = if is_box {
                    let (p, _) = self.adjusted_place(inner)?;
                    if self.dead() {
                        return Ok(Place::Zst);
                    }
                    self.read(p, inner_ty)?
                } else {
                    self.operand(inner)?
                };
                if self.dead() {
                    return Ok(Place::Zst);
                }
                let pointee = self.node_ty(expr);
                let lay = self.lay(pointee)?;
                match value {
                    V::Scalar(ptr) => Ok(if lay.size == 0 && lay.repr != Repr::Unsized {
                        Place::Zst
                    } else {
                        Place::Mem(ptr, None)
                    }),
                    V::Pair(ptr, meta) => Ok(Place::Mem(ptr, Some(meta))),
                    V::Mem(addr) => {
                        let ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, 0);
                        if lay.repr == Repr::Unsized {
                            let inner_ty = self.adjusted_ty(inner);
                            let inner_lay = self.lay(inner_ty)?;
                            if let Repr::Pair(a, b) = inner_lay.repr {
                                let off = second_offset(a, b) as i32;
                                let meta = self
                                    .b
                                    .load(ir_scalar(b), MemFlags::aligned(b.prim.bytes().min(inner_lay.align)), addr, off);
                                return Ok(Place::Mem(ptr, Some(meta)));
                            }
                            if inner_lay.size == 16 {
                                let meta_ir = if self.world.tys.kind(pointee) == K::Dyn {
                                    Type::Ptr
                                } else {
                                    Type::I64
                                };
                                let meta = self.b.load(meta_ir, MemFlags::aligned(8), addr, 8);
                                return Ok(Place::Mem(ptr, Some(meta)));
                            }
                        }
                        Ok(Place::Mem(ptr, None))
                    }
                    V::Zst => Ok(Place::Zst),
                }
            }
            _ => {
                let adj = self.t.adj(expr);
                if !self.want_mut
                    && adj.derefs == 0
                    && adj.autoref == 0
                    && adj.coerce == Coerce::None
                    && let Some(promoted) = self.try_promote_const_place(expr)?
                {
                    return Ok(promoted);
                }
                let value = self.expr(expr)?;
                let ty = self.node_ty(expr);
                let value = if adj.derefs == 0 && adj.autoref == 0 {
                    self.apply_coerce(expr, value, ty)?
                } else {
                    value
                };
                if self.dead() {
                    return Ok(Place::Zst);
                }
                if self.needs_drop(ty)? {
                    if self.no_temps > 0 {
                        return unsupported("droppable temporary in a condition, scrutinee or extended let", expr);
                    }
                    let held = self.hold_temp(value, ty)?;
                    return self.spill(held, ty);
                }
                self.spill(value, ty)
            }
        }
    }

    fn adjusted_ty(&mut self, expr: u32) -> Ty {
        let adj = self.t.adj(expr);
        let mut ty = self.node_ty(expr);
        for _ in 0..adj.derefs {
            ty = match self.world.deref_target(ty) {
                Some((target, _)) => target,
                None => self.world.tys.inner(ty),
            };
        }
        if adj.autoref > 0 {
            ty = self.world.tys.reference(ty, adj.autoref == 2);
        }
        ty
    }

    fn field_layout(&mut self, ty: Ty, variant: u32) -> R<(std::sync::Arc<Layout>, crate::ty::SmallTys)> {
        let lay_id = layout_fresh(self.world, ty)?;
        let kind = self.world.tys.kind(ty);
        match kind {
            K::Tuple => Ok((
                std::sync::Arc::clone(&self.world.layouts[lay_id as usize]),
                self.world.tys.args_small(ty),
            )),
            K::Adt => {
                let def = self.world.tys.a(ty);
                if self.world.ext.def_src.contains_key(&def) {
                    self.world.load_adt(def);
                }
                let args = self.world.tys.args_small(ty);
                let (fields_def, variant_lay) = if self.world.kind(def) == DefKind::Enum {
                    let index = self
                        .world
                        .def_variant_idx
                        .get(&variant)
                        .copied()
                        .map(|i| i as usize)
                        .or_else(|| self.world.def_variants[def as usize].iter().position(|v| *v == variant))
                        .ok_or(Error::Unsupported("variant", NONE))?;
                    let lay_ref = &self.world.layouts[lay_id as usize];
                    let vlay_id = match lay_ref.variants.get(index) {
                        Some(&id) => id,
                        None if lay_ref.variant == index as u32 => lay_id,
                        None => return unsupported("variant of a single-variant enum layout", NONE),
                    };
                    (variant, std::sync::Arc::clone(&self.world.layouts[vlay_id as usize]))
                } else {
                    (def, std::sync::Arc::clone(&self.world.layouts[lay_id as usize]))
                };
                let n = self.world.def_fields[fields_def as usize].len();
                let no_args = args.is_empty();
                let fields = if n <= 8 {
                    let mut buf = [Ty::NONE; 8];
                    for i in 0..n {
                        let fty = self.world.def_fields[fields_def as usize][i].ty;
                        buf[i] = if no_args { fty } else { self.world.subst_ty(fty, &args) };
                    }
                    crate::ty::SmallTys::Inline(buf, n as u8)
                } else {
                    let mut out = Vec::with_capacity(n);
                    for i in 0..n {
                        let fty = self.world.def_fields[fields_def as usize][i].ty;
                        out.push(if no_args { fty } else { self.world.subst_ty(fty, &args) });
                    }
                    crate::ty::SmallTys::Heap(out)
                };
                Ok((variant_lay, fields))
            }
            _ => unsupported("fields of this type", NONE),
        }
    }

    fn project_field(&mut self, place: Place, ty: Ty, variant: u32, index: u32, node: u32) -> R<Place> {
        let lay_id = layout(self.world, ty)?;
        let (offset, field_ty) = match self.world.tys.kind(ty) {
            K::Tuple => {
                let lay_ref = &self.world.layouts[lay_id as usize];
                let offset = match lay_ref.offsets.get(index as usize).copied() {
                    Some(off) => off,
                    None if lay_ref.size == 0 => 0,
                    None => return unsupported("tuple field offset missing from layout", node),
                };
                let field_ty = self.world.tys.arg(ty, index as usize);
                (offset, field_ty)
            }
            K::Adt => {
                let def = self.world.tys.a(ty);
                let (fields_def, variant_lay_id) = if self.world.kind(def) == DefKind::Enum {
                    let vidx = self.world.def_variants[def as usize]
                        .iter()
                        .position(|v| *v == variant)
                        .ok_or(Error::Unsupported("variant", NONE))?;
                    let lay_ref = &self.world.layouts[lay_id as usize];
                    let v_lay_id = match lay_ref.variants.get(vidx) {
                        Some(&id) => id,
                        None if lay_ref.variant == vidx as u32 => lay_id,
                        None => return Ok(Place::Zst),
                    };
                    (variant, v_lay_id)
                } else {
                    (def, lay_id)
                };
                let offset = if self.world.kind(fields_def) == DefKind::Union {
                    0
                } else {
                    let lay_ref = &self.world.layouts[variant_lay_id as usize];
                    match lay_ref.offsets.get(index as usize).copied() {
                        Some(off) => off,
                        None if lay_ref.size == 0 => 0,
                        None if self.world.def_fields[fields_def as usize].len() == 1 && index == 0 => 0,
                        None => return unsupported("field offset missing from layout", node),
                    }
                };
                if self.world.def_fields[fields_def as usize].len() <= index as usize {
                    self.world.load_adt(def);
                }
                let Some(field_info) = self.world.def_fields[fields_def as usize].get(index as usize) else {
                    return unsupported("field definition missing", node);
                };
                let raw_field_ty = field_info.ty;
                let field_ty = if !self.world.tys.has_param(raw_field_ty) {
                    raw_field_ty
                } else {
                    let args = self.world.tys.args_small(ty);
                    self.world.subst_ty(raw_field_ty, &args)
                };
                (offset, field_ty)
            }
            _ => return unsupported("fields of this type", NONE),
        };
        let field_lay_id = layout(self.world, field_ty)?;
        let field_lay = &self.world.layouts[field_lay_id as usize];
        let field_size = field_lay.size;
        let field_unsized = field_lay.repr == Repr::Unsized;
        if field_size == 0 && !field_unsized {
            return Ok(Place::Zst);
        }
        let parent_size = self.world.layouts[lay_id as usize].size;
        match place {
            Place::Mem(addr, meta) => {
                let out_meta = if field_unsized { meta } else { None };
                Ok(Place::Mem(self.ptr_add(addr, offset), out_meta))
            }
            Place::Var(var) if offset == 0 && field_size == parent_size => Ok(Place::Var(var)),
            Place::Imm(val) if offset == 0 && field_size == parent_size => Ok(Place::Imm(val)),
            Place::ImmPair(a, b) => {
                if offset == 0 && field_size == parent_size {
                    return Ok(Place::ImmPair(a, b));
                }
                if let Repr::Pair(sa, sb) = self.world.layouts[lay_id as usize].repr {
                    let field_repr = self.world.layouts[field_lay_id as usize].repr;
                    if offset == 0 && matches!(field_repr, Repr::Scalar(fs) if ir_scalar(fs) == ir_scalar(sa)) {
                        return Ok(Place::Imm(a));
                    }
                    if offset == second_offset(sa, sb) && matches!(field_repr, Repr::Scalar(fs) if ir_scalar(fs) == ir_scalar(sb)) {
                        return Ok(Place::Imm(b));
                    }
                }
                let spilled = self.spill(V::Pair(a, b), ty)?;
                let Place::Mem(addr, _) = spilled else {
                    return unsupported("field of a register local", node);
                };
                Ok(Place::Mem(self.ptr_add(addr, offset), None))
            }
            Place::Var(_) | Place::Imm(_) => unsupported("field of a register local", node),
            Place::Zst => Ok(Place::Zst),
        }
    }

    fn expr(&mut self, expr: u32) -> R<V> {
        if self.dead() {
            return Ok(V::Zst);
        }
        let ty = self.node_ty(expr);
        match self.src.kind(expr) {
            N::ExprLit => self.lit(expr, ty),
            N::ExprParen => {
                let inner = self.src.children(expr)[0];
                self.operand(inner)
            }
            N::ExprPath => match self.t.res(expr) {
                Res::Local(local) => {
                    let place = self.place(expr)?;
                    let value = self.read(place, ty)?;
                    if let Some(flag) = self.flags.get(local as usize).copied().flatten() {
                        self.set_flag(flag, 0);
                        self.moves.insert(local, 1);
                    }
                    if let Some(list) = self.local_field_flags.get(&local).cloned() {
                        for (flag, key) in list {
                            self.set_flag(flag, 0);
                            self.moves.insert(key, 1);
                        }
                    }
                    Ok(value)
                }
                Res::Def(def) => match self.world.kind(def) {
                    DefKind::Fn | DefKind::AssocFn => Ok(V::Zst),
                    DefKind::Struct | DefKind::Variant if self.world.tys.kind(ty) == K::FnDef => Ok(V::Zst),
                    DefKind::Struct | DefKind::Variant if self.world.tys.kind(ty) == K::FnPtr && self.world.def_ctor_fn[def as usize] => {
                        let func = self.ensure_ctor_fn(def, ty, expr)?;
                        Ok(V::Scalar(self.b.func_addr(func)))
                    }
                    DefKind::Struct | DefKind::Variant if !self.world.def_ctor_fn[def as usize] => self.construct(ty, def, &[]),
                    DefKind::Const | DefKind::AssocConst => {
                        let resolved_def = if self.world.kind(def) == DefKind::AssocConst {
                            let parent = self.world.def_parent[def as usize];
                            if parent != NONE && self.world.kind(parent) == DefKind::Trait {
                                let nargs = self.node_args(expr);
                                if !nargs.is_none() && !self.world.tys.args_of(nargs).is_empty() {
                                    let cself = self.world.tys.arg(nargs, 0);
                                    let cname = self.world.def_name[def as usize];
                                    let mut picked: Option<(u32, u32)> = None;
                                    for &imp in &*self.world.trait_impls_for_owned(parent, cself) {
                                        if self.world.impl_self.get(&imp).copied() == Some(cself)
                                            && let Some(&item) = self.world.impl_items.get(&(imp, cname))
                                            && self.world.kind(item) == DefKind::AssocConst
                                            && picked.is_none_or(|(bimp, _)| imp < bimp)
                                        {
                                            picked = Some((imp, item));
                                        }
                                    }
                                    picked.map(|(_, item)| item).unwrap_or(def)
                                } else {
                                    def
                                }
                            } else {
                                def
                            }
                        } else {
                            def
                        };
                        if let Some(val) = self
                            .world
                            .const_values
                            .get(&resolved_def)
                            .cloned()
                            .or_else(|| self.world.ext_const_val(resolved_def))
                        {
                            self.const_val(&val, ty, expr)
                        } else if let Some(val) = crate::collect::eval_ext_std_const(self.world, resolved_def) {
                            self.const_val(&val, ty, expr)
                        } else if let Some((rec_id, mc_row)) = self.world.ext_const_mir(resolved_def) {
                            self.lower_ext_mir_const(rec_id, mc_row, ty, expr)
                        } else {
                            let cargs = self.node_args(expr);
                            if let Some(val) = self.try_eval_generic_assoc_const(resolved_def, cargs, 0) {
                                self.const_val(&val, ty, expr)
                            } else if let Some(val) = self.try_lower_promoted_fn_const(resolved_def, cargs, ty, expr)? {
                                Ok(val)
                            } else {
                                unsupported("path value kind (constants need const eval)", expr)
                            }
                        }
                    }
                    DefKind::Static => {
                        if let Some(&init_fn) = self.world.tls_statics.get(&def) {
                            return self.lower_tls_static(def, init_fn, ty, expr);
                        }
                        let id = self.static_data(def, ty, expr)?;
                        let ptr = self.b.data_addr(id, 0);
                        self.read(Place::Mem(ptr, None), ty)
                    }
                    _ => unsupported("path value kind (constants need const eval)", expr),
                },
                Res::ConstParam(index) => {
                    let c = *self.subst.get(index as usize).unwrap_or(&Ty::NONE);
                    if self.world.tys.kind(c) != K::ConstInt {
                        return unsupported("const generic value not concrete", expr);
                    }
                    let v = self.world.tys.a(c) as u128;
                    if ty == Tys::BOOL {
                        Ok(V::Scalar(self.b.iconst(Type::I8, v & 1)))
                    } else {
                        self.const_val(&ConstVal::Int(v), ty, expr)
                    }
                }
                Res::BodyConst(item) => {
                    let Some((_, val)) = self.t.body_consts.get(&item).cloned() else {
                        return unsupported("local const value", expr);
                    };
                    self.const_val(&val, ty, expr)
                }
                Res::PrimConst(kind, sym) => {
                    let name = self.world.syms.str(sym);
                    let Some((_, val)) = crate::collect::prim_assoc_const(kind, name) else {
                        return unsupported("primitive const", expr);
                    };
                    self.const_val(&val, ty, expr)
                }
                Res::PrimBytes(which) => {
                    if self.world.tys.kind(ty) == K::FnPtr {
                        let parts = self.world.tys.args_of(ty).to_vec();
                        if parts.len() == 2 {
                            let (in_ty, out_ty) = (parts[0], parts[1]);
                            let prim_ty = if which < 3 { in_ty } else { out_ty };
                            let sym = format!("__front_prim_bytes_{which}_{}", self.world.tys.kind(prim_ty) as u8);
                            let (sig, arg_passes, ret_pass) = fn_abi(self.world, ty)?;
                            let func_id = self
                                .ctx
                                .get_or_declare_func(self.module, &sym, sig.clone(), Linkage::Local, Visibility::Default);
                            if self.module.funcs[func_id.index()].body.is_none() {
                                let thunk_abi = std::sync::Arc::new(FnAbi {
                                    can_unwind: false,
                                    func: func_id,
                                    args: arg_passes.clone(),
                                    ret: ret_pass,
                                    sig,
                                    arg_casts: Vec::new(),
                                    ret_cast: Vec::new(),
                                });
                                let mut child =
                                    Lower::instance(self.world, self.src, self.t, self.module, self.ctx, thunk_abi, Vec::new())?;
                                child.ret_ty = out_ty;
                                let entry_params: Vec<Value> = child.b.block_params(child.b.entry_block()).to_vec();
                                let mut next = 0usize;
                                if ret_pass == Pass::Indirect {
                                    child.sret = Some(entry_params[0]);
                                    next = 1;
                                }
                                let arg_v = match arg_passes[0] {
                                    Pass::Ignore => V::Zst,
                                    Pass::Direct => V::Scalar(entry_params[next]),
                                    Pass::Pair => V::Pair(entry_params[next], entry_params[next + 1]),
                                    Pass::Indirect | Pass::IndirectOnStack => V::Mem(entry_params[next]),
                                    _ => return unsupported("prim bytes thunk arg pass", expr),
                                };
                                let res = if which < 3 {
                                    child.lower_to_bytes(which, arg_v, in_ty, out_ty, expr)?
                                } else {
                                    child.lower_from_bytes(which, arg_v, in_ty, out_ty, expr)?
                                };
                                child.emit_raw_return(res, out_ty, ret_pass, &[])?;
                                child.b.seal_all_blocks();
                                let finished = child.b.finish();
                                if self.module.funcs[func_id.index()].linkage == Linkage::Import {
                                    self.module.funcs[func_id.index()].linkage = Linkage::Local;
                                }
                                self.module.funcs[func_id.index()].body = Some(finished);
                            }
                            return Ok(V::Scalar(self.b.func_addr(func_id)));
                        }
                    }
                    Ok(V::Zst)
                }
                _ => unsupported("path value", expr),
            },
            N::ExprField => {
                if self.needs_drop(ty)? {
                    let base = self.src.children(expr)[0];
                    if self.t.adj(base).derefs == 0
                        && let Res::Field(index) = self.t.res(expr)
                    {
                        if let Some((local, path)) = self.local_field_path(expr) {
                            if let Some(&(flag, key)) = self.field_flags.get(&(local, path)) {
                                let place = self.place(expr)?;
                                if self.dead() {
                                    return Ok(V::Zst);
                                }
                                let value = self.read(place, ty)?;
                                self.set_flag(flag, 0);
                                self.moves.insert(key, 1);
                                return Ok(value);
                            }
                            if self.partial_prefixes.contains(&(local, path)) {
                                let mut matched: Vec<(StackSlot, u32)> = self
                                    .field_flags
                                    .iter()
                                    .filter(|&(&(l, p), _)| l == local && p.starts_with(&path))
                                    .map(|(_, &v)| v)
                                    .collect();
                                if !matched.is_empty() {
                                    matched.sort_by_key(|&(_, key)| key);
                                    let place = self.place(expr)?;
                                    if self.dead() {
                                        return Ok(V::Zst);
                                    }
                                    let value = self.read(place, ty)?;
                                    for (flag, key) in matched {
                                        self.set_flag(flag, 0);
                                        self.moves.insert(key, 1);
                                    }
                                    return Ok(value);
                                }
                            }
                        }
                        let base_is_place = matches!(self.src.kind(base), N::ExprPath | N::ExprField | N::ExprIndex | N::ExprUnary);
                        let base_ty = self.adjusted_ty(base);
                        let can_split_rvalue = !base_is_place
                            && match self.world.tys.kind(base_ty) {
                                K::Tuple => true,
                                K::Adt => {
                                    let def = self.world.tys.a(base_ty);
                                    self.world.kind(def) == DefKind::Struct && !self.world.has_drop_impl(def)
                                }
                                _ => false,
                            };
                        if can_split_rvalue {
                            let base_val = self.operand(base)?;
                            if self.dead() {
                                return Ok(V::Zst);
                            }
                            let base_place = self.spill(base_val, base_ty)?;
                            let (_, fields) = self.field_layout(base_ty, expr)?;
                            let fp = self.project_field(base_place, base_ty, NONE, index, expr)?;
                            let value = self.read(fp, ty)?;
                            let mut other_drops = Vec::new();
                            for (fi, fty) in fields.into_iter().enumerate() {
                                if fi as u32 != index && self.needs_drop(fty)? {
                                    other_drops.push((fi as u32, fty));
                                }
                            }
                            if other_drops.is_empty() {
                                return Ok(value);
                            }
                            let held = self.hold_temp(value, ty)?;
                            for (fi, fty) in other_drops {
                                if self.dead() {
                                    break;
                                }
                                let ofp = self.project_field(base_place, base_ty, NONE, fi, expr)?;
                                let faddr = self.place_addr(ofp, fty, expr)?;
                                let pad = self.cleanup_pad()?;
                                self.drop_glue(faddr, fty, pad)?;
                            }
                            self.temps.pop();
                            return Ok(held);
                        }
                    }
                    return unsupported("move out of a field or element", expr);
                }
                let place = self.place(expr)?;
                if self.dead() {
                    return Ok(V::Zst);
                }
                self.read(place, ty)
            }
            N::ExprIndex => {
                if self.needs_drop(ty)? {
                    return unsupported("move out of a field or element", expr);
                }
                let place = self.place(expr)?;
                if self.dead() {
                    return Ok(V::Zst);
                }
                self.read(place, ty)
            }
            N::ExprUnary => self.unary(expr, ty),
            N::ExprBinary => self.binary(expr, ty),
            N::ExprAssign => {
                let children = self.src.children(expr);
                if self.src.kind(children[0]) == N::ExprUnderscore {
                    let rhs_ty = self.adjusted_ty(children[1]);
                    let rhs = self.operand(children[1])?;
                    if !self.dead() && self.needs_drop(rhs_ty)? {
                        let sp = self.spill(rhs, rhs_ty)?;
                        let addr = self.place_addr(sp, rhs_ty, expr)?;
                        let pad = self.cleanup_pad()?;
                        self.drop_glue(addr, rhs_ty, pad)?;
                    }
                    return Ok(V::Zst);
                }
                if self.src.kind(children[0]) == N::ExprTuple {
                    let lhs_ty = self.node_ty(children[0]);
                    let rhs = self.operand(children[1])?;
                    if self.dead() {
                        return Ok(V::Zst);
                    }
                    let rhs_place = self.spill(rhs, lhs_ty)?;
                    let elems = self.src.children(children[0]);
                    for (idx, &el) in elems.iter().enumerate() {
                        let el_ty = self.node_ty(el);
                        let src_place = self.project_field(rhs_place, lhs_ty, NONE, idx as u32, expr)?;
                        let val = self.read(src_place, el_ty)?;
                        if self.src.kind(el) == N::ExprUnderscore {
                            if self.needs_drop(el_ty)? {
                                let sp = self.spill(val, el_ty)?;
                                let addr = self.place_addr(sp, el_ty, el)?;
                                let pad = self.cleanup_pad()?;
                                self.drop_glue(addr, el_ty, pad)?;
                            }
                            continue;
                        }
                        let dst = self.place_mut(el)?;
                        if self.dead() {
                            return Ok(V::Zst);
                        }
                        if self.needs_drop(el_ty)? {
                            if let (N::ExprPath, Res::Local(local)) = (self.src.kind(el), self.t.res(el))
                                && let Some(flag) = self.flags.get(local as usize).copied().flatten()
                            {
                                let Place::Mem(addr, _) = dst else {
                                    return unsupported("droppable local outside memory", expr);
                                };
                                let held = self.hold_temp(val, el_ty)?;
                                let pad = self.cleanup_pad()?;
                                self.drop_local(addr, flag, el_ty, local, pad)?;
                                self.release_temps(1);
                                self.store(dst, held, el_ty)?;
                                self.set_flag(flag, 1);
                                self.moves.remove(&local);
                            } else {
                                let Place::Mem(addr, _) = dst else {
                                    return unsupported("assignment of a droppable value to a place other than a local", expr);
                                };
                                let held = self.hold_temp(val, el_ty)?;
                                let pad = self.cleanup_pad()?;
                                self.drop_glue(addr, el_ty, pad)?;
                                self.release_temps(1);
                                self.store(dst, held, el_ty)?;
                            }
                        } else {
                            self.store(dst, val, el_ty)?;
                        }
                    }
                    return Ok(V::Zst);
                }
                let lhs_ty = self.node_ty(children[0]);
                let value = self.operand(children[1])?;
                if self.dead() {
                    return Ok(V::Zst);
                }
                let place = self.place_mut(children[0])?;
                if self.dead() {
                    return Ok(V::Zst);
                }
                if self.needs_drop(lhs_ty)? {
                    if let (N::ExprPath, Res::Local(local)) = (self.src.kind(children[0]), self.t.res(children[0]))
                        && let Some(flag) = self.flags.get(local as usize).copied().flatten()
                    {
                        let Place::Mem(addr, _) = place else {
                            return unsupported("droppable local outside memory", expr);
                        };
                        let held = self.hold_temp(value, lhs_ty)?;
                        let pad = self.cleanup_pad()?;
                        self.drop_local(addr, flag, lhs_ty, local, pad)?;
                        self.release_temps(1);
                        self.store(place, held, lhs_ty)?;
                        self.set_flag(flag, 1);
                        self.moves.remove(&local);
                        return Ok(V::Zst);
                    }
                    let Place::Mem(addr, _) = place else {
                        return unsupported("assignment of a droppable value to a place other than a local", expr);
                    };
                    let held = self.hold_temp(value, lhs_ty)?;
                    let pad = self.cleanup_pad()?;
                    self.drop_glue(addr, lhs_ty, pad)?;
                    self.release_temps(1);
                    self.store(place, held, lhs_ty)?;
                    return Ok(V::Zst);
                }
                self.store(place, value, lhs_ty)?;
                Ok(V::Zst)
            }
            N::ExprAssignOp => {
                let children = self.src.children(expr);
                let lhs_ty = self.node_ty(children[0]);
                let rhs_ty = self.adjusted_ty(children[1]);
                let lk = self.world.tys.kind(lhs_ty);
                let rk = self.world.tys.kind(rhs_ty);
                let prim_assign_op = (lk.is_int() || lk.is_float()) && (rk.is_int() || rk.is_float());
                if !prim_assign_op && let Res::Def(def) = self.t.res(expr) {
                    let place = self.place_mut(children[0])?;
                    if self.dead() {
                        return Ok(V::Zst);
                    }
                    let rhs = self.operand(children[1])?;
                    if self.dead() {
                        return Ok(V::Zst);
                    }
                    let addr = self.place_addr(place, lhs_ty, children[0])?;
                    let lhs_ref = self.world.tys.reference(lhs_ty, true);
                    let mut op_vals = vec![(V::Scalar(addr), lhs_ref), (rhs, rhs_ty)];
                    if let Some(val) = self.try_lower_std_call(def, &op_vals, Tys::UNIT, expr)? {
                        let _ = val;
                        return Ok(V::Zst);
                    }
                    let args = self.node_args(expr);
                    let abi = self.abi_for(def, args, expr)?;
                    if abi.args.len() == op_vals.len() + 1 {
                        let location = self.location(expr)?;
                        let location_ty = self.world.tys.ptr(Tys::UNIT, false);
                        op_vals.push((V::Scalar(location), location_ty));
                    }
                    let _ = self.call_args(&abi, &op_vals, Tys::UNIT)?;
                    return Ok(V::Zst);
                }
                let rhs = self.operand(children[1])?;
                if self.dead() {
                    return Ok(V::Zst);
                }
                let place = self.place_mut(children[0])?;
                if self.dead() {
                    return Ok(V::Zst);
                }
                let current = self.read(place, lhs_ty)?;
                let op = self.binop_text(expr);
                let a = self.scalar(current, lhs_ty)?;
                let b = self.scalar(rhs, rhs_ty)?;
                let result = self.arith(&op, a, b, lhs_ty, rhs_ty, expr)?;
                if self.dead() {
                    return Ok(V::Zst);
                }
                self.store(place, V::Scalar(result), lhs_ty)?;
                Ok(V::Zst)
            }
            N::ExprMac => {
                if let Res::MacroIndex(arr_def, idx_local) = self.t.res(expr) {
                    let arr_ty = self.world.def_ty[arr_def as usize];
                    let arr_val = if let Some(cv) = self.world.const_values.get(&arr_def).cloned() {
                        self.const_val(&cv, arr_ty, expr)?
                    } else if self.world.kind(arr_def) == DefKind::Static {
                        let id = self.static_data(arr_def, arr_ty, expr)?;
                        V::Mem(self.b.data_addr(id, 0))
                    } else {
                        return unsupported("macro call", expr);
                    };
                    let Place::Mem(base, _) = self.spill(arr_val, arr_ty)? else {
                        return unsupported("macro call", expr);
                    };
                    let idx_ty = self.world.tys.subst(self.t.locals[idx_local as usize].ty, &self.subst);
                    let idx_v = self.read(self.locals[idx_local as usize], idx_ty)?;
                    let idx_s = self.scalar(idx_v, idx_ty)?;
                    let idx_u64 = match self.world.tys.kind(idx_ty) {
                        K::U64 | K::I64 | K::Usize | K::Isize => idx_s,
                        k if k.is_signed() => self.b.cast(CastOp::Sext, Type::I64, idx_s),
                        _ => self.b.cast(CastOp::Zext, Type::I64, idx_s),
                    };
                    let (elem_size, _, _) = self.lay_basic(ty)?;
                    let stride = self.b.iconst(Type::I64, elem_size as u128);
                    let off = self.b.binary(BinaryOp::Imul, idx_u64, stride);
                    let off = self.b.cast(CastOp::Bitcast, Type::Ptr, off);
                    let ptr = self.b.binary(BinaryOp::Iadd, base, off);
                    return self.read(Place::Mem(ptr, None), ty);
                }
                unsupported("macro call", expr)
            }
            N::ExprCast => self.cast(expr, ty),
            N::ExprTry => self.lower_try(expr, ty),
            N::ExprFor => self.lower_for(expr),
            N::ExprClosure => self.lower_closure_expr(expr, ty),
            N::ExprAsync => self.lower_async_block_expr(expr, ty),
            N::ExprAwait => self.lower_await_expr(expr, ty),
            N::ExprRange => {
                let children = self.src.children(expr);
                let Res::Def(def) = self.t.res(expr) else {
                    return unsupported("range resolution", expr);
                };
                let mut values = Vec::new();
                for child in &children {
                    let child_ty = self.node_ty(*child);
                    let value = self.operand(*child)?;
                    if self.dead() {
                        return Ok(V::Zst);
                    }
                    values.push((value, child_ty));
                }
                if self.world.kind(def) == DefKind::Struct {
                    self.world.load_adt(def);
                    let fields: Vec<V> = values.into_iter().map(|(value, _)| value).collect();
                    if fields.len() != self.world.def_fields[def as usize].len() {
                        return unsupported("range fields", expr);
                    }
                    return self.construct(ty, def, &fields);
                }
                if values.len() == 2
                    && self.world.tys.kind(ty) == K::Adt
                    && self.world.lang_def("RangeInclusive") == Some(self.world.tys.a(ty))
                    && let Some(val) = self.try_lower_range_inclusive_new(values[0], values[1], ty, expr)?
                {
                    return Ok(val);
                }
                let args = self.node_args(expr);
                let abi = self.abi_for(def, args, expr)?;
                self.call_args(&abi, &values, ty)
            }
            N::ExprRef => {
                let inner = self.src.children(expr)[0];
                let lo = self.src.lo(expr);
                let raw = self.src.tok(lo + 1) == T::Ident
                    && self.src.text(lo + 1) == "raw"
                    && matches!(self.src.tok(lo + 2), T::KwConst | T::KwMut);
                let mutable = if raw {
                    self.src.tok(lo + 2) == T::KwMut
                } else {
                    self.src.tok(lo + 1) == T::KwMut
                };
                let (place, inner_ty) = self.adjusted_place_mut(inner, mutable)?;
                if self.dead() {
                    return Ok(V::Zst);
                }
                let addr = self.place_addr(place, inner_ty, expr)?;
                Ok(match place {
                    Place::Mem(_, Some(meta)) => V::Pair(addr, meta),
                    _ => V::Scalar(addr),
                })
            }
            N::ExprBlock | N::ExprConstBlock => {
                let children = self.src.children(expr);
                let has_label = children.iter().any(|child| self.src.kind(*child) == N::Label);
                if has_label {
                    let mut block = *children.iter().rfind(|c| self.src.kind(**c) != N::Label).expect("block");
                    if self.src.kind(block) == N::ExprBlock {
                        block = *self.src.children(block).last().expect("block");
                    }
                    let exit = self.b.create_block();
                    let dest = self.dest(ty)?;
                    let dummy_cont = self.b.create_block();
                    self.loops.push(LoopTarget {
                        depth: self.scopes.len(),
                        brk: exit,
                        cont: dummy_cont,
                        dest: dest.map(|place| (place, ty)),
                    });
                    let value = self.lower_block(block)?;
                    if !self.dead() {
                        if let Some((place, dest_ty)) = dest.map(|p| (p, ty)) {
                            self.store(place, value, dest_ty)?;
                        }
                        self.b.jump(exit, &[]);
                    }
                    self.loops.pop();
                    self.b.switch_to_block(exit);
                    if self.world.tys.kind(ty) == K::Never {
                        self.b.unreachable();
                        return Ok(V::Zst);
                    }
                    match dest {
                        Some(place) => self.read(place, ty),
                        None => Ok(V::Zst),
                    }
                } else {
                    let mut block = *children.last().expect("block");
                    if self.src.kind(block) == N::ExprBlock {
                        block = *self.src.children(block).last().expect("block");
                    }
                    let value = self.lower_block(block)?;
                    if self.dead() {
                        return Ok(V::Zst);
                    }
                    let block_ty = self.node_ty(block);
                    self.apply_value_adj(block, value, block_ty)
                }
            }
            N::ExprTuple => {
                let elems = self.src.children(expr);
                let mut values = Vec::new();
                for elem in &elems {
                    let value = self.operand(*elem)?;
                    if self.dead() {
                        return Ok(V::Zst);
                    }
                    values.push(value);
                }
                self.construct(ty, NONE, &values)
            }
            N::ExprArray => {
                if let Some(raw) = self.t.batch_arrays.get(&expr) {
                    let lay = self.lay(ty)?;
                    assert_eq!(raw.len(), lay.size as usize, "batch array byte length mismatch");
                    let name = format!("__front_arr_{}", self.module.datas.len());
                    let data_id = self.module.declare_data(Data {
                        name,
                        linkage: Linkage::Local,
                        visibility: Visibility::Default,
                        align: lay.align.max(1),
                        mutable: false,
                        tls: false,
                        section: None,
                        init: Some(DataInit::Bytes {
                            bytes: raw.clone(),
                            relocs: Vec::new(),
                        }),
                    });
                    let src_ptr = self.b.data_addr(data_id, 0);
                    let addr = self.slot(lay.size, lay.align)?;
                    let len = self.b.iconst(Type::I64, lay.size as u128);
                    self.b.memcpy(addr, src_ptr, len);
                    return self.canonical_owned(addr, ty);
                }
                let elems = self.src.children(expr);
                let lay = self.lay(ty)?;
                let elem_ty = self.world.tys.inner(ty);
                let elem_lay = self.lay(elem_ty)?;
                let addr = self.slot(lay.size, lay.align)?;
                for (index, elem) in elems.iter().enumerate() {
                    let value = self.operand(*elem)?;
                    if self.dead() {
                        return Ok(V::Zst);
                    }
                    let offset = self.b.iconst(Type::Ptr, (index as u64 * elem_lay.size) as u128);
                    let at = self.b.binary(BinaryOp::Iadd, addr, offset);
                    self.store(Place::Mem(at, None), value, elem_ty)?;
                }
                self.canonical_owned(addr, ty)
            }
            N::ExprRepeat => {
                let children = self.src.children(expr);
                let lay = self.lay(ty)?;
                let elem_ty = self.world.tys.inner(ty);
                let elem_lay = self.lay(elem_ty)?;
                let value = self.operand(children[0])?;
                if self.dead() {
                    return Ok(V::Zst);
                }
                let count = self.world.tys.b(ty) as u64;
                let addr = self.slot(lay.size, lay.align)?;
                if elem_lay.size == 0 || count == 0 {
                    return self.canonical_owned(addr, ty);
                }
                let header = self.b.create_block();
                let body = self.b.create_block();
                let exit = self.b.create_block();
                let index = self.b.append_block_param(header, Type::I64);
                let zero = self.b.iconst(Type::I64, 0);
                self.b.jump(header, &[zero]);
                self.b.switch_to_block(header);
                let limit = self.b.iconst(Type::I64, count as u128);
                let more = self.b.icmp(IntCC::Ult, index, limit);
                self.b.brif(more, body, &[], exit, &[]);
                self.b.switch_to_block(body);
                let size = self.b.iconst(Type::I64, elem_lay.size as u128);
                let offset = self.b.binary(BinaryOp::Imul, index, size);
                let offset = self.b.cast(CastOp::Bitcast, Type::Ptr, offset);
                let at = self.b.binary(BinaryOp::Iadd, addr, offset);
                self.store(Place::Mem(at, None), value, elem_ty)?;
                let one = self.b.iconst(Type::I64, 1);
                let next = self.b.binary(BinaryOp::Iadd, index, one);
                self.b.jump(header, &[next]);
                self.b.switch_to_block(exit);
                self.canonical_owned(addr, ty)
            }
            N::ExprStruct => {
                let children = self.src.children(expr);
                let Res::Def(def) = self.t.res(expr) else {
                    return unsupported("struct literal", expr);
                };
                let adt_def = if self.world.kind(def) == DefKind::Variant {
                    self.world.def_parent[def as usize]
                } else {
                    def
                };
                self.world.load_adt(adt_def);
                let count = self.world.def_fields[def as usize].len();
                let mut values: Vec<Option<V>> = vec![None; count];
                let mut base_node = None;
                for init in &children[1..] {
                    if self.src.kind(*init) == N::StructBase {
                        base_node = Some(self.src.children(*init)[0]);
                        continue;
                    }
                    if matches!(self.t.res(*init), Res::None) {
                        continue;
                    }
                    let Res::Field(index) = self.t.res(*init) else {
                        return unsupported("struct literal field", *init);
                    };
                    let value_node = *self.src.children(*init).last().expect("value");
                    let value = self.operand(value_node)?;
                    if self.dead() {
                        return Ok(V::Zst);
                    }
                    values[index as usize] = Some(value);
                }
                if let Some(base_expr) = base_node {
                    let (_, field_tys) = self.field_layout(ty, NONE)?;
                    let base_val = self.operand(base_expr)?;
                    if self.dead() {
                        return Ok(V::Zst);
                    }
                    let base_place = self.spill(base_val, ty)?;
                    for (index, slot) in values.iter_mut().enumerate() {
                        if slot.is_none() {
                            let fty = field_tys[index];
                            let fp = self.project_field(base_place, ty, NONE, index as u32, expr)?;
                            *slot = Some(self.read(fp, fty)?);
                        } else {
                            let fty = field_tys[index];
                            if self.needs_drop(fty)? {
                                let fp = self.project_field(base_place, ty, NONE, index as u32, expr)?;
                                let faddr = self.place_addr(fp, fty, expr)?;
                                let pad = self.cleanup_pad()?;
                                self.drop_glue(faddr, fty, pad)?;
                            }
                        }
                    }
                }
                if self.world.kind(def) == DefKind::Union {
                    let lay = self.lay(ty)?;
                    let addr = self.slot(lay.size.max(1), lay.align.max(1))?;
                    if lay.size > 0 {
                        let zero = self.b.iconst(Type::I8, 0);
                        let len = self.b.iconst(Type::I64, lay.size as u128);
                        self.b.memset(addr, zero, len);
                    }
                    let (_, field_tys) = self.field_layout(ty, NONE)?;
                    for (idx, val_opt) in values.into_iter().enumerate() {
                        if let Some(val) = val_opt
                            && let Some(&fty) = field_tys.get(idx)
                        {
                            self.store(Place::Mem(addr, None), val, fty)?;
                            break;
                        }
                    }
                    return self.read(Place::Mem(addr, None), ty);
                }
                let values: Vec<V> = values.into_iter().map(|value| value.unwrap_or(V::Zst)).collect();
                self.construct(ty, def, &values)
            }
            N::ExprCall => self.call(expr, ty),
            N::ExprMethod => self.method(expr, ty),
            N::ExprIf => self.lower_if(expr, ty),
            N::ExprMatch => self.lower_match(expr, ty),
            N::ExprWhile => {
                self.mark_loop_maybe(expr);
                let children = self.src.children(expr);
                let rest: Vec<u32> = children.iter().copied().filter(|child| self.src.kind(*child) != N::Label).collect();
                if self.src.kind(rest[0]) == N::ExprLet {
                    return self.lower_while_let(rest[0], rest[1]);
                }
                let header = self.b.create_block();
                let exit = self.b.create_block();
                self.b.jump(header, &[]);
                self.b.switch_to_block(header);
                let cond_scope = self.scopes.len();
                self.scopes.push_empty();
                self.loops.push(LoopTarget {
                    depth: cond_scope,
                    brk: exit,
                    cont: header,
                    dest: None,
                });
                self.cond(rest[0], exit)?;
                if !self.dead() {
                    self.lower_block(rest[1])?;
                    if !self.dead() {
                        self.drop_to(cond_scope)?;
                        if !self.dead() {
                            self.b.jump(header, &[]);
                        }
                    }
                }
                self.loops.pop();
                self.scopes.pop_discard();
                self.b.switch_to_block(exit);
                Ok(V::Zst)
            }
            N::ExprLoop => {
                self.mark_loop_maybe(expr);
                let children = self.src.children(expr);
                let body = *children.last().expect("loop body");
                let header = self.b.create_block();
                let exit = self.b.create_block();
                let dest = self.dest(ty)?;
                self.b.jump(header, &[]);
                self.b.switch_to_block(header);
                self.loops.push(LoopTarget {
                    depth: self.scopes.len(),
                    brk: exit,
                    cont: header,
                    dest: dest.map(|place| (place, ty)),
                });
                self.lower_block(body)?;
                if !self.dead() {
                    self.b.jump(header, &[]);
                }
                self.loops.pop();
                self.b.switch_to_block(exit);
                if self.world.tys.kind(ty) == K::Never {
                    self.b.unreachable();
                    return Ok(V::Zst);
                }
                match dest {
                    Some(place) => self.read(place, ty),
                    None => Ok(V::Zst),
                }
            }
            N::ExprBreak => {
                let Res::Field(target) = self.t.res(expr) else {
                    return unsupported("break target", expr);
                };
                let children = self.src.children(expr);
                let value_node = children.iter().copied().find(|child| self.src.kind(*child) != N::Label);
                let target = target as usize;
                if let Some(value_node) = value_node {
                    let value = self.operand(value_node)?;
                    if self.dead() {
                        return Ok(V::Zst);
                    }
                    if let Some((place, dest_ty)) = self.loops[target].dest {
                        self.store(place, value, dest_ty)?;
                    }
                }
                let depth = self.loops[target].depth;
                self.drop_to(depth)?;
                let brk = self.loops[target].brk;
                self.b.jump(brk, &[]);
                Ok(V::Zst)
            }
            N::ExprContinue => {
                let Res::Field(target) = self.t.res(expr) else {
                    return unsupported("continue target", expr);
                };
                let depth = self.loops[target as usize].depth;
                self.drop_to(depth)?;
                let cont = self.loops[target as usize].cont;
                self.b.jump(cont, &[]);
                Ok(V::Zst)
            }
            N::ExprReturn => {
                let children = self.src.children(expr);
                let value = match children.first() {
                    Some(value) => self.operand(*value)?,
                    None => V::Zst,
                };
                if self.dead() {
                    return Ok(V::Zst);
                }
                self.emit_return(value)?;
                Ok(V::Zst)
            }
            _ => unsupported("expression kind in lowering", expr),
        }
    }

    fn cast_slot(&mut self, ty: Ty, parts: &[(u64, Type)]) -> R<Value> {
        let (size, align, _) = self.lay_basic(ty)?;
        let end = parts.iter().map(|(offset, ty)| offset + ty.bytes() as u64).max().unwrap_or(0);
        self.slot(size.max(end), align.max(8))
    }

    fn cast_parts(&mut self, value: V, ty: Ty, parts: &[(u64, Type)]) -> R<Vec<Value>> {
        let addr = self.cast_slot(ty, parts)?;
        self.store(Place::Mem(addr, None), value, ty)?;
        let mut out = Vec::new();
        for (offset, part) in parts {
            out.push(self.b.load(*part, MemFlags::aligned(1), addr, *offset as i32));
        }
        Ok(out)
    }

    fn canonical_owned(&mut self, addr: Value, ty: Ty) -> R<V> {
        let (_, _, repr) = self.lay_basic(ty)?;
        match repr {
            Repr::Memory | Repr::Uninhabited => Ok(V::Mem(addr)),
            _ => self.canonical(addr, ty),
        }
    }

    fn dest(&mut self, ty: Ty) -> R<Option<Place>> {
        let (size, align, repr) = self.lay_basic(ty)?;
        if size == 0 || self.world.tys.kind(ty) == K::Never {
            return Ok(None);
        }
        if let Repr::Scalar(scalar) = repr {
            return Ok(Some(Place::Var(self.b.declare_var(ir_scalar(scalar)))));
        }
        let addr = self.slot(size, align)?;
        Ok(Some(Place::Mem(addr, None)))
    }

    fn construct(&mut self, ty: Ty, def: u32, values: &[V]) -> R<V> {
        let lay = self.lay(ty)?;
        let variant = if def != NONE && self.world.kind(def) == DefKind::Variant {
            def
        } else {
            NONE
        };
        if lay.size == 0 {
            return Ok(V::Zst);
        }
        let (variant_lay, fields) = self.field_layout(ty, variant)?;
        let is_union = self.world.tys.kind(ty) == K::Adt && self.world.kind(self.world.tys.a(ty)) == DefKind::Union;
        if !is_union && values.len() == fields.len() {
            match lay.repr {
                Repr::Scalar(scalar) => {
                    let target_ir = ir_scalar(scalar);
                    if variant == NONE && lay.tag.is_none() {
                        let mut single: Option<usize> = None;
                        let mut ok = true;
                        for (idx, &fty) in fields.iter().enumerate() {
                            let flay = self.lay(fty)?;
                            if flay.size == 0 {
                                continue;
                            }
                            let off =
                                variant_lay
                                    .offsets
                                    .get(idx)
                                    .copied()
                                    .unwrap_or(if fields.len() == 1 && idx == 0 { 0 } else { u64::MAX });
                            if single.is_none()
                                && off == 0
                                && flay.size == lay.size
                                && matches!(flay.repr, Repr::Scalar(fs) if ir_scalar(fs) == target_ir)
                            {
                                single = Some(idx);
                            } else {
                                ok = false;
                                break;
                            }
                        }
                        if ok && let Some(idx) = single {
                            let v = self.scalar(values[idx], fields[idx])?;
                            return Ok(V::Scalar(v));
                        }
                    } else if variant != NONE
                        && let Some((tag, tag_off, encoding)) = lay.tag
                    {
                        let v_idx = self.variant_index(variant);
                        let mut non_zst: Option<usize> = None;
                        let mut multi = false;
                        for (idx, &fty) in fields.iter().enumerate() {
                            if self.lay(fty)?.size != 0 {
                                if non_zst.is_some() {
                                    multi = true;
                                    break;
                                }
                                non_zst = Some(idx);
                            }
                        }
                        if !multi {
                            match (encoding, non_zst) {
                                (Encoding::Direct, None) if tag_off == 0 && ir_scalar(tag) == target_ir => {
                                    let imm = self.world.def_discr[variant as usize] & target_ir.mask();
                                    return Ok(V::Scalar(self.b.iconst(target_ir, imm)));
                                }
                                (
                                    Encoding::Niche {
                                        untagged,
                                        lo,
                                        hi: _,
                                        start,
                                    },
                                    None,
                                ) if v_idx != untagged && tag_off == 0 && ir_scalar(tag) == target_ir => {
                                    let imm = start.wrapping_add((v_idx - lo) as u128) & target_ir.mask();
                                    return Ok(V::Scalar(self.b.iconst(target_ir, imm)));
                                }
                                (Encoding::Niche { untagged, .. }, Some(idx)) if v_idx == untagged => {
                                    let flay = self.lay(fields[idx])?;
                                    let off = variant_lay.offsets.get(idx).copied().unwrap_or(if fields.len() == 1 && idx == 0 {
                                        0
                                    } else {
                                        u64::MAX
                                    });
                                    if off == 0
                                        && flay.size == lay.size
                                        && matches!(flay.repr, Repr::Scalar(fs) if ir_scalar(fs) == target_ir)
                                    {
                                        let v = self.scalar(values[idx], fields[idx])?;
                                        return Ok(V::Scalar(v));
                                    }
                                }
                                _ => {}
                            }
                        }
                    }
                }
                Repr::Pair(sa, sb) => {
                    let ta = ir_scalar(sa);
                    let tb = ir_scalar(sb);
                    let off2 = second_offset(sa, sb);
                    if variant == NONE && lay.tag.is_none() {
                        let mut fa: Option<usize> = None;
                        let mut fb: Option<usize> = None;
                        let mut fpair: Option<usize> = None;
                        let mut ok = true;
                        for (idx, &fty) in fields.iter().enumerate() {
                            let flay = self.lay(fty)?;
                            if flay.size == 0 {
                                continue;
                            }
                            let off =
                                variant_lay
                                    .offsets
                                    .get(idx)
                                    .copied()
                                    .unwrap_or(if fields.len() == 1 && idx == 0 { 0 } else { u64::MAX });
                            if off == 0
                                && matches!(flay.repr, Repr::Pair(pa, pb) if ir_scalar(pa) == ta && ir_scalar(pb) == tb)
                                && fa.is_none()
                                && fb.is_none()
                                && fpair.is_none()
                            {
                                fpair = Some(idx);
                            } else if off == 0
                                && matches!(flay.repr, Repr::Scalar(fs) if ir_scalar(fs) == ta)
                                && fa.is_none()
                                && fpair.is_none()
                            {
                                fa = Some(idx);
                            } else if off == off2
                                && matches!(flay.repr, Repr::Scalar(fs) if ir_scalar(fs) == tb)
                                && fb.is_none()
                                && fpair.is_none()
                            {
                                fb = Some(idx);
                            } else {
                                ok = false;
                                break;
                            }
                        }
                        if ok {
                            if let Some(idx) = fpair {
                                let (a, b) = self.pair(values[idx], fields[idx])?;
                                return Ok(V::Pair(a, b));
                            }
                            if let (Some(ia), Some(ib)) = (fa, fb) {
                                let a = self.scalar(values[ia], fields[ia])?;
                                let b = self.scalar(values[ib], fields[ib])?;
                                return Ok(V::Pair(a, b));
                            }
                        }
                    } else if variant != NONE
                        && let Some((tag, tag_off, encoding)) = lay.tag
                    {
                        let v_idx = self.variant_index(variant);
                        let mut non_zst: Option<usize> = None;
                        let mut multi = false;
                        for (idx, &fty) in fields.iter().enumerate() {
                            if self.lay(fty)?.size != 0 {
                                if non_zst.is_some() {
                                    multi = true;
                                    break;
                                }
                                non_zst = Some(idx);
                            }
                        }
                        if !multi {
                            match (encoding, non_zst) {
                                (Encoding::Direct, None) if tag_off == 0 && ir_scalar(tag) == ta => {
                                    let t_imm = self.world.def_discr[variant as usize] & ta.mask();
                                    let tv = self.b.iconst(ta, t_imm);
                                    let zv = self.zero(tb);
                                    return Ok(V::Pair(tv, zv));
                                }
                                (Encoding::Direct, Some(idx)) if tag_off == 0 && ir_scalar(tag) == ta => {
                                    let flay = self.lay(fields[idx])?;
                                    let off = variant_lay.offsets.get(idx).copied().unwrap_or(u64::MAX);
                                    if off == off2 && matches!(flay.repr, Repr::Scalar(fs) if ir_scalar(fs) == tb) {
                                        let t_imm = self.world.def_discr[variant as usize] & ta.mask();
                                        let tv = self.b.iconst(ta, t_imm);
                                        let pv = self.scalar(values[idx], fields[idx])?;
                                        return Ok(V::Pair(tv, pv));
                                    }
                                }
                                (Encoding::Niche { untagged, .. }, Some(idx)) if v_idx == untagged => {
                                    let flay = self.lay(fields[idx])?;
                                    let off = variant_lay.offsets.get(idx).copied().unwrap_or(if fields.len() == 1 && idx == 0 {
                                        0
                                    } else {
                                        u64::MAX
                                    });
                                    if off == 0 && matches!(flay.repr, Repr::Pair(pa, pb) if ir_scalar(pa) == ta && ir_scalar(pb) == tb) {
                                        let (a, b) = self.pair(values[idx], fields[idx])?;
                                        return Ok(V::Pair(a, b));
                                    }
                                }
                                (
                                    Encoding::Niche {
                                        untagged,
                                        lo,
                                        hi: _,
                                        start,
                                    },
                                    None,
                                ) if v_idx != untagged => {
                                    let imm = start.wrapping_add((v_idx - lo) as u128);
                                    if tag_off == 0 && ir_scalar(tag) == ta {
                                        let tv = self.b.iconst(ta, imm & ta.mask());
                                        let zv = self.zero(tb);
                                        return Ok(V::Pair(tv, zv));
                                    } else if tag_off == off2 && ir_scalar(tag) == tb {
                                        let zv = self.zero(ta);
                                        let tv = self.b.iconst(tb, imm & tb.mask());
                                        return Ok(V::Pair(zv, tv));
                                    }
                                }
                                _ => {}
                            }
                        }
                    }
                }
                _ => {}
            }
        }
        let addr = self.slot(lay.size.max(1), lay.align)?;
        for (index, value) in values.iter().enumerate() {
            let offset = if is_union {
                0
            } else {
                match variant_lay.offsets.get(index).copied() {
                    Some(off) => off,
                    None if variant_lay.size == 0 => 0,
                    None if fields.len() == 1 && index == 0 => 0,
                    None => return unsupported("field offset missing from layout", NONE),
                }
            };
            let field_ty = fields[index];
            self.store_at(addr, offset, *value, field_ty)?;
        }
        if variant != NONE {
            self.set_discriminant(addr, &lay, variant)?;
        }
        if lay.size == 0 {
            return Ok(V::Zst);
        }
        self.canonical_owned(addr, ty)
    }

    fn variant_index(&self, variant: u32) -> u32 {
        let parent = self.world.def_parent[variant as usize];
        self.world.def_variants[parent as usize]
            .iter()
            .position(|v| *v == variant)
            .expect("variant index") as u32
    }

    fn set_discriminant(&mut self, addr: Value, lay: &Layout, variant: u32) -> R<()> {
        let Some((tag, offset, encoding)) = lay.tag else {
            return Ok(());
        };
        let index = self.variant_index(variant);
        let value = match encoding {
            Encoding::Direct => self.world.def_discr[variant as usize],
            Encoding::Niche {
                untagged,
                lo,
                hi: _,
                start,
            } => {
                if index == untagged {
                    return Ok(());
                }
                start.wrapping_add((index - lo) as u128)
            }
        };
        let ty = ir_scalar(tag);
        let value = self.b.iconst(ty, value & ty.mask());
        self.b.store(MemFlags::aligned(tag.prim.bytes()), value, addr, offset as i32);
        Ok(())
    }

    fn variant_test(&mut self, place: Place, ty: Ty, variant: u32) -> R<Option<Value>> {
        let lid = layout_fresh(self.world, ty)?;
        let (lay_tag, lay_variant, lay_repr) = {
            let l = &self.world.layouts[lid as usize];
            (l.tag, l.variant, l.repr)
        };
        let Some((tag, offset, encoding)) = lay_tag else {
            if lay_variant != NONE && lay_variant != self.variant_index(variant) {
                return unsupported("pattern on an uninhabited variant", NONE);
            }
            return Ok(None);
        };
        let tag_ty = ir_scalar(tag);
        let raw = match place {
            Place::Var(var) => self.b.use_var(var),
            Place::Imm(val) => val,
            Place::ImmPair(a, b) => {
                if let Repr::Pair(sa, sb) = lay_repr {
                    if offset == 0 && ir_scalar(sa) == tag_ty {
                        a
                    } else if offset == second_offset(sa, sb) && ir_scalar(sb) == tag_ty {
                        b
                    } else {
                        let spilled = self.spill(V::Pair(a, b), ty)?;
                        let Place::Mem(addr, _) = spilled else {
                            return unsupported("variant test on register pair", NONE);
                        };
                        self.b.load(tag_ty, MemFlags::aligned(tag.prim.bytes()), addr, offset as i32)
                    }
                } else {
                    let spilled = self.spill(V::Pair(a, b), ty)?;
                    let Place::Mem(addr, _) = spilled else {
                        return unsupported("variant test on register pair", NONE);
                    };
                    self.b.load(tag_ty, MemFlags::aligned(tag.prim.bytes()), addr, offset as i32)
                }
            }
            Place::Mem(addr, _) => self.b.load(tag_ty, MemFlags::aligned(tag.prim.bytes()), addr, offset as i32),
            Place::Zst => return Ok(None),
        };
        let index = self.variant_index(variant);
        Ok(Some(match encoding {
            Encoding::Direct => {
                let expected = self.b.iconst(tag_ty, self.world.def_discr[variant as usize] & tag_ty.mask());
                self.b.icmp(IntCC::Eq, raw, expected)
            }
            Encoding::Niche { untagged, lo, hi, start } => {
                let start_value = self.b.iconst(tag_ty, start & tag_ty.mask());
                let relative = self.b.binary(BinaryOp::Isub, raw, start_value);
                if index == untagged {
                    let span = self.b.iconst(tag_ty, (hi - lo) as u128);
                    self.b.icmp(IntCC::Ugt, relative, span)
                } else {
                    let expected = self.b.iconst(tag_ty, (index - lo) as u128);
                    self.b.icmp(IntCC::Eq, relative, expected)
                }
            }
        }))
    }

    fn const_val(&mut self, val: &ConstVal, ty: Ty, expr: u32) -> R<V> {
        let kind = self.world.tys.kind(ty);
        match val {
            ConstVal::Int(value) => {
                if matches!(kind, K::Ptr | K::PtrMut) {
                    let raw = self.b.iconst(Type::I64, *value & Type::I64.mask());
                    return Ok(V::Scalar(self.b.cast(CastOp::Bitcast, Type::Ptr, raw)));
                }
                if !kind.is_int() {
                    return unsupported("const int for non-int type", expr);
                }
                let ir = int_ir(kind);
                Ok(V::Scalar(self.b.iconst(ir, value & ir.mask())))
            }
            ConstVal::Float(bits) => {
                let val = f64::from_bits(*bits);
                match kind {
                    K::F32 => Ok(V::Scalar(self.b.f32const(val as f32))),
                    K::F64 => Ok(V::Scalar(self.b.f64const(val))),
                    _ => unsupported("const float for non-float type", expr),
                }
            }
            ConstVal::Bool(b) => Ok(V::Scalar(self.b.iconst(Type::I8, u128::from(*b)))),
            ConstVal::Char(c) => Ok(V::Scalar(self.b.iconst(Type::I32, u128::from(*c)))),
            ConstVal::Str(s) => {
                let bytes = s.as_bytes().to_vec();
                let len = bytes.len() as u128;
                let data = self.data(bytes);
                let ptr = self.b.data_addr(data, 0);
                let len = self.b.iconst(Type::I64, len);
                Ok(V::Pair(ptr, len))
            }
            ConstVal::Bytes(bytes) => {
                let len = bytes.len() as u128;
                let data = self.data(bytes.clone());
                let ptr = self.b.data_addr(data, 0);
                let is_fat = kind == K::Ref && {
                    let inn = self.world.tys.inner(ty);
                    let ik = self.world.tys.kind(inn);
                    ik == K::Slice || (ik == K::Adt && self.world.name(self.world.tys.a(inn)) == "CStr")
                };
                if is_fat {
                    let len = self.b.iconst(Type::I64, len);
                    Ok(V::Pair(ptr, len))
                } else {
                    Ok(V::Scalar(ptr))
                }
            }
            ConstVal::Array(elems) => {
                if kind != K::Array {
                    return unsupported("const array for non-array type", expr);
                }
                let lay = self.lay(ty)?;
                let elem_ty = self.world.tys.inner(ty);
                let elem_lay = self.lay(elem_ty)?;
                if let Some(bytes) = self.pack_prim_const_array(elems, elem_ty, elem_lay.size) {
                    let id = self.data_aligned(bytes, lay.align);
                    let ptr = self.b.data_addr(id, 0);
                    return self.read(Place::Mem(ptr, None), ty);
                }
                let addr = self.slot(lay.size.max(1), lay.align)?;
                for (index, elem) in elems.iter().enumerate() {
                    let val = self.const_val(elem, elem_ty, expr)?;
                    let at = if index == 0 || elem_lay.size == 0 {
                        addr
                    } else {
                        let off = self.b.iconst(Type::Ptr, (index as u64 * elem_lay.size) as u128);
                        self.b.binary(BinaryOp::Iadd, addr, off)
                    };
                    self.store(Place::Mem(at, None), val, elem_ty)?;
                }
                self.canonical_owned(addr, ty)
            }
            ConstVal::Tuple(elems) => {
                if kind != K::Tuple {
                    return unsupported("const tuple for non-tuple type", expr);
                }
                let lay = self.lay(ty)?;
                if lay.size == 0 {
                    return Ok(V::Zst);
                }
                let elem_tys = self.world.tys.args_small(ty);
                if elem_tys.len() != elems.len() {
                    return unsupported("const tuple arity mismatch", expr);
                }
                let addr = self.slot(lay.size.max(1), lay.align)?;
                for (index, (elem, elem_ty)) in elems.iter().zip(elem_tys).enumerate() {
                    let val = self.const_val(elem, elem_ty, expr)?;
                    let off = lay.offsets[index];
                    let at = if off == 0 {
                        addr
                    } else {
                        let d = self.b.iconst(Type::Ptr, off as u128);
                        self.b.binary(BinaryOp::Iadd, addr, d)
                    };
                    self.store(Place::Mem(at, None), val, elem_ty)?;
                }
                self.canonical_owned(addr, ty)
            }
            ConstVal::Struct(def, fields) => {
                if matches!(self.world.kind(*def), DefKind::Fn | DefKind::AssocFn) && fields.is_empty() && kind == K::FnPtr {
                    let abi = self.abi_for(*def, Tys::UNIT, expr)?;
                    return Ok(V::Scalar(self.b.func_addr(abi.func)));
                }
                let variant = if self.world.kind(*def) == DefKind::Variant { *def } else { NONE };
                let (_, field_tys) = self.field_layout(ty, variant)?;
                if field_tys.len() != fields.len() {
                    return unsupported("const struct field count mismatch", expr);
                }
                let mut vals = Vec::with_capacity(fields.len());
                for (field, fty) in fields.iter().zip(field_tys) {
                    vals.push(self.const_val(field, fty, expr)?);
                }
                self.construct(ty, *def, &vals)
            }
            ConstVal::Ref(inner) => {
                if !kind.is_ref() {
                    return unsupported("const ref for non-ref type", expr);
                }
                let pointee = self.world.tys.inner(ty);
                if self.world.tys.kind(pointee) == K::Slice
                    && let ConstVal::Array(elems) = inner.as_ref()
                {
                    let elem_ty = self.world.tys.inner(pointee);
                    let arr_ty = self.world.tys.array(elem_ty, elems.len() as u32);
                    let data_id = self.const_val_static_data(inner, arr_ty, expr)?;
                    let ptr = self.b.data_addr(data_id, 0);
                    let len = self.b.iconst(Type::I64, elems.len() as u128);
                    return Ok(V::Pair(ptr, len));
                }
                let data_id = self.const_val_static_data(inner, pointee, expr)?;
                Ok(V::Scalar(self.b.data_addr(data_id, 0)))
            }
            ConstVal::RawBytes(raw) => {
                let lay = self.lay(ty)?;
                let data_id = if lay.align <= 8 && raw.len() == lay.size as usize {
                    self.data(raw.clone())
                } else {
                    self.const_val_static_data(val, ty, expr)?
                };
                let ptr = self.b.data_addr(data_id, 0);
                self.read(Place::Mem(ptr, None), ty)
            }
            ConstVal::StdInit(_) | ConstVal::Repeat(_, _) | ConstVal::Uninit => {
                let data_id = self.const_val_static_data(val, ty, expr)?;
                let ptr = self.b.data_addr(data_id, 0);
                self.read(Place::Mem(ptr, None), ty)
            }
        }
    }

    fn is_rodata_promotable_ty(&mut self, ty: Ty, depth: u8) -> bool {
        if depth >= 16 {
            return false;
        }
        let kind = self.world.tys.kind(ty);
        if kind.is_int()
            || kind.is_float()
            || matches!(
                kind,
                K::Bool | K::Char | K::Str | K::Never | K::Ref | K::Ptr | K::PtrMut | K::FnPtr | K::FnDef
            )
        {
            return true;
        }
        match kind {
            K::Array | K::Slice => self.is_rodata_promotable_ty(self.world.tys.inner(ty), depth + 1),
            K::Tuple => {
                let elems = self.world.tys.args_small(ty);
                elems.iter().all(|&e| self.is_rodata_promotable_ty(e, depth + 1))
            }
            K::Adt => {
                let def = self.world.tys.a(ty);
                let name = self.world.name(def);
                if matches!(
                    name,
                    "UnsafeCell" | "Cell" | "RefCell" | "Mutex" | "RwLock" | "OnceCell" | "OnceLock" | "SyncUnsafeCell"
                ) || name.starts_with("Atomic")
                    || self.has_explicit_drop_impl(ty)
                {
                    return false;
                }
                if self.world.ext.def_src.contains_key(&def) && !self.world.load_adt(def) {
                    return false;
                }
                let args = self.world.tys.args_small(ty);
                match self.world.kind(def) {
                    DefKind::Struct => {
                        let fields: Vec<Ty> = self.world.def_fields[def as usize].iter().map(|f| f.ty).collect();
                        fields.into_iter().all(|raw| {
                            let fty = if args.is_empty() { raw } else { self.world.subst_ty(raw, &args) };
                            !self.world.tys.has_param(fty) && self.is_rodata_promotable_ty(fty, depth + 1)
                        })
                    }
                    DefKind::Enum => {
                        let variants = self.world.def_variants[def as usize].clone();
                        variants.into_iter().all(|v| {
                            let fields: Vec<Ty> = self.world.def_fields[v as usize].iter().map(|f| f.ty).collect();
                            fields.into_iter().all(|raw| {
                                let fty = if args.is_empty() { raw } else { self.world.subst_ty(raw, &args) };
                                !self.world.tys.has_param(fty) && self.is_rodata_promotable_ty(fty, depth + 1)
                            })
                        })
                    }
                    _ => false,
                }
            }
            _ => false,
        }
    }

    fn resolve_const_def_for_expr(&mut self, def: u32, expr: u32) -> u32 {
        if self.world.kind(def) != DefKind::AssocConst {
            return def;
        }
        let parent = self.world.def_parent[def as usize];
        if parent == NONE || self.world.kind(parent) != DefKind::Trait {
            return def;
        }
        let nargs = self.node_args(expr);
        if nargs.is_none() || self.world.tys.args_of(nargs).is_empty() {
            return def;
        }
        let cself = self.world.tys.arg(nargs, 0);
        let cname = self.world.def_name[def as usize];
        let mut picked: Option<(u32, u32)> = None;
        for &imp in &*self.world.trait_impls_for_owned(parent, cself) {
            if self.world.impl_self.get(&imp).copied() == Some(cself)
                && let Some(&item) = self.world.impl_items.get(&(imp, cname))
                && self.world.kind(item) == DefKind::AssocConst
                && picked.is_none_or(|(bimp, _)| imp < bimp)
            {
                picked = Some((imp, item));
            }
        }
        picked.map(|(_, item)| item).unwrap_or(def)
    }

    fn try_eval_rvalue_const(&mut self, expr: u32, depth: u8) -> Option<ConstVal> {
        if depth >= 16 {
            return None;
        }
        let adj = self.t.adj(expr);
        if adj.derefs != 0 || adj.autoref != 0 || adj.coerce != Coerce::None {
            return None;
        }
        let ty = self.node_ty(expr);
        let kind = self.world.tys.kind(ty);
        match self.src.kind(expr) {
            N::ExprParen => {
                let inner = self.src.children(expr)[0];
                self.try_eval_rvalue_const(inner, depth + 1)
            }
            N::ExprPath => match self.t.res(expr) {
                Res::Def(def) if matches!(self.world.kind(def), DefKind::Const | DefKind::AssocConst) => {
                    let resolved = self.resolve_const_def_for_expr(def, expr);
                    self.world
                        .const_values
                        .get(&resolved)
                        .cloned()
                        .or_else(|| self.world.ext_const_val(resolved))
                        .or_else(|| crate::collect::eval_ext_std_const(self.world, resolved))
                }
                Res::Def(def)
                    if matches!(self.world.kind(def), DefKind::Variant | DefKind::Struct) && !self.world.def_ctor_fn[def as usize] =>
                {
                    Some(ConstVal::Struct(def, Vec::new()))
                }
                Res::ConstParam(index) => {
                    let c = *self.subst.get(index as usize).unwrap_or(&Ty::NONE);
                    if self.world.tys.kind(c) == K::ConstInt {
                        Some(ConstVal::Int(self.world.tys.a(c) as u128))
                    } else {
                        None
                    }
                }
                _ => None,
            },
            N::ExprLit => {
                let token = self.src.lo(expr);
                let text = self.src.text(token);
                match self.src.tok(token) {
                    T::Int if kind.is_int() => parse_int(text).map(ConstVal::Int),
                    T::Int | T::Float if kind.is_float() => {
                        let clean: String = text.chars().filter(|c| *c != '_').collect();
                        let clean = clean.trim_end_matches("f32").trim_end_matches("f64");
                        if clean.starts_with("0x") || clean.starts_with("0b") || clean.starts_with("0o") {
                            return None;
                        }
                        let v: f64 = clean.parse().ok()?;
                        Some(ConstVal::Float(v.to_bits()))
                    }
                    T::KwTrue => Some(ConstVal::Bool(true)),
                    T::KwFalse => Some(ConstVal::Bool(false)),
                    T::Char => char_value(text).map(ConstVal::Char),
                    T::Byte => {
                        let bytes = unescape_bytes(text)?;
                        if bytes.len() == 1 {
                            Some(ConstVal::Int(bytes[0] as u128))
                        } else {
                            None
                        }
                    }
                    T::Str | T::RawStr => {
                        let bytes = unescape_bytes(text)?;
                        String::from_utf8(bytes).ok().map(ConstVal::Str)
                    }
                    T::ByteStr | T::RawByteStr => unescape_bytes(text).map(ConstVal::Bytes),
                    _ => None,
                }
            }
            N::ExprUnary => {
                let op = self.src.tok(self.src.lo(expr));
                let inner = self.src.children(expr)[0];
                let iv = self.try_eval_rvalue_const(inner, depth + 1)?;
                match (op, iv) {
                    (T::Minus, ConstVal::Int(v)) if kind.is_int() => Some(ConstVal::Int(v.wrapping_neg())),
                    (T::Minus, ConstVal::Float(bits)) if kind.is_float() => Some(ConstVal::Float((-f64::from_bits(bits)).to_bits())),
                    (T::Bang, ConstVal::Bool(b)) => Some(ConstVal::Bool(!b)),
                    (T::Bang, ConstVal::Int(v)) if kind.is_int() => Some(ConstVal::Int(!v)),
                    _ => None,
                }
            }
            N::ExprArray if kind == K::Array => {
                let children = self.src.children(expr).to_vec();
                let mut elems = Vec::with_capacity(children.len());
                for child in children {
                    elems.push(self.try_eval_rvalue_const(child, depth + 1)?);
                }
                Some(ConstVal::Array(elems))
            }
            N::ExprRepeat if kind == K::Array => {
                let elem = self.try_eval_rvalue_const(self.src.children(expr)[0], depth + 1)?;
                let count = self.world.tys.b(ty) as usize;
                Some(ConstVal::Repeat(Box::new(elem), count))
            }
            N::ExprTuple if kind == K::Tuple => {
                let children = self.src.children(expr).to_vec();
                let mut elems = Vec::with_capacity(children.len());
                for child in children {
                    elems.push(self.try_eval_rvalue_const(child, depth + 1)?);
                }
                Some(ConstVal::Tuple(elems))
            }
            N::ExprRef => {
                let lo = self.src.lo(expr);
                if matches!(self.src.tok(lo + 1), T::KwMut) || (self.src.tok(lo + 1) == T::Ident && self.src.text(lo + 1) == "raw") {
                    return None;
                }
                let inner = self.src.children(expr)[0];
                let iv = self.try_eval_rvalue_const(inner, depth + 1)?;
                Some(ConstVal::Ref(Box::new(iv)))
            }
            _ => None,
        }
    }

    fn try_promote_const_place(&mut self, expr: u32) -> R<Option<Place>> {
        let ty = self.node_ty(expr);
        if !self.is_rodata_promotable_ty(ty, 0) || self.needs_drop(ty)? {
            return Ok(None);
        }
        let Some(val) = self.try_eval_rvalue_const(expr, 0) else {
            return Ok(None);
        };
        let lay = self.lay(ty)?;
        if lay.size == 0 {
            return Ok(Some(Place::Zst));
        }
        let mut bytes = vec![0u8; lay.size as usize];
        let mut relocs = Vec::new();
        if self.write_const_static_bytes(&val, ty, &mut bytes, 0, &mut relocs, expr).is_err() {
            return Ok(None);
        }
        let id = if relocs.is_empty() {
            self.data_aligned(bytes, lay.align)
        } else {
            let name = format!("__front_const_{}", self.module.datas.len());
            self.module.declare_data(Data {
                name,
                linkage: Linkage::Local,
                visibility: Visibility::Default,
                align: lay.align.max(1),
                mutable: false,
                tls: false,
                section: None,
                init: Some(DataInit::Bytes { bytes, relocs }),
            })
        };
        Ok(Some(Place::Mem(self.b.data_addr(id, 0), None)))
    }

    fn const_val_static_data(&mut self, val: &ConstVal, ty: Ty, expr: u32) -> R<nanorust_ir::DataId> {
        let lay = self.lay(ty)?;
        let size = lay.size.max(1) as usize;
        let mut bytes = vec![0u8; size];
        let mut relocs = Vec::new();
        if lay.size > 0 {
            self.write_const_static_bytes(val, ty, &mut bytes, 0, &mut relocs, expr)?;
        }
        if relocs.is_empty() {
            return Ok(self.data_aligned(bytes, lay.align));
        }
        let name = format!("__front_const_{}", self.module.datas.len());
        Ok(self.module.declare_data(Data {
            name,
            linkage: Linkage::Local,
            visibility: Visibility::Default,
            align: lay.align.max(1),
            mutable: false,
            tls: false,
            section: None,
            init: Some(DataInit::Bytes { bytes, relocs }),
        }))
    }

    fn write_const_static_bytes(
        &mut self,
        val: &ConstVal,
        ty: Ty,
        buf: &mut [u8],
        base_off: u32,
        relocs: &mut Vec<Reloc>,
        expr: u32,
    ) -> R<()> {
        let kind = self.world.tys.kind(ty);
        if kind == K::Adt {
            let adt = self.world.tys.a(ty);
            let name = self.world.name(adt);
            if matches!(name, "UnsafeCell" | "Cell" | "ManuallyDrop" | "MaybeUninit")
                && !self.world.tys.args_of(ty).is_empty()
                && !matches!(val, ConstVal::Struct(d, _) if *d == adt)
            {
                let inner = self.world.tys.arg(ty, 0);
                return self.write_const_static_bytes(val, inner, buf, base_off, relocs, expr);
            }
        }
        let lay = self.lay(ty)?;
        if lay.size == 0 {
            return Ok(());
        }
        let off = base_off as usize;
        match val {
            ConstVal::Int(v) => {
                let sz = lay.size as usize;
                if sz > 16 {
                    return unsupported("const static integer wider than 16 bytes", expr);
                }
                let le = v.to_le_bytes();
                buf[off..off + sz].copy_from_slice(&le[..sz]);
                Ok(())
            }
            ConstVal::Float(bits) => match kind {
                K::F32 => {
                    let f = (f64::from_bits(*bits) as f32).to_bits().to_le_bytes();
                    buf[off..off + 4].copy_from_slice(&f);
                    Ok(())
                }
                K::F64 => {
                    buf[off..off + 8].copy_from_slice(&bits.to_le_bytes());
                    Ok(())
                }
                _ => unsupported("const static float for non-float type", expr),
            },
            ConstVal::Bool(b) => {
                buf[off] = u8::from(*b);
                Ok(())
            }
            ConstVal::Char(c) => {
                buf[off..off + 4].copy_from_slice(&c.to_le_bytes());
                Ok(())
            }
            ConstVal::Str(s) => {
                let data = self.data(s.as_bytes().to_vec());
                relocs.push(Reloc {
                    offset: base_off,
                    target: SymbolRef::Data(data),
                    addend: 0,
                });
                buf[off + 8..off + 16].copy_from_slice(&(s.len() as u64).to_le_bytes());
                Ok(())
            }
            ConstVal::Bytes(b) => {
                let data = self.data(b.clone());
                relocs.push(Reloc {
                    offset: base_off,
                    target: SymbolRef::Data(data),
                    addend: 0,
                });
                let is_fat = kind == K::Ref && {
                    let inn = self.world.tys.inner(ty);
                    let ik = self.world.tys.kind(inn);
                    ik == K::Slice || (ik == K::Adt && self.world.name(self.world.tys.a(inn)) == "CStr")
                };
                if is_fat {
                    buf[off + 8..off + 16].copy_from_slice(&(b.len() as u64).to_le_bytes());
                }
                Ok(())
            }
            ConstVal::Array(elems) => {
                if kind != K::Array {
                    return unsupported("const static array for non-array type", expr);
                }
                let elem_ty = self.world.tys.inner(ty);
                let elem_lay = self.lay(elem_ty)?;
                for (i, elem) in elems.iter().enumerate() {
                    let elem_off = base_off + (i as u32) * (elem_lay.size as u32);
                    self.write_const_static_bytes(elem, elem_ty, buf, elem_off, relocs, expr)?;
                }
                Ok(())
            }
            ConstVal::Tuple(elems) => {
                if kind != K::Tuple {
                    return unsupported("const static tuple for non-tuple type", expr);
                }
                let elem_tys = self.world.tys.args_small(ty);
                for (i, (elem, elem_ty)) in elems.iter().zip(elem_tys).enumerate() {
                    let elem_off = base_off + lay.offsets[i] as u32;
                    self.write_const_static_bytes(elem, elem_ty, buf, elem_off, relocs, expr)?;
                }
                Ok(())
            }
            ConstVal::Struct(def, fields) => {
                if matches!(self.world.kind(*def), DefKind::Fn | DefKind::AssocFn) && fields.is_empty() && kind == K::FnPtr {
                    let abi = self.abi_for(*def, Tys::UNIT, expr)?;
                    relocs.push(Reloc {
                        offset: base_off,
                        target: SymbolRef::Func(abi.func),
                        addend: 0,
                    });
                    return Ok(());
                }
                let variant = if self.world.kind(*def) == DefKind::Variant { *def } else { NONE };
                let (vlay, field_tys) = self.field_layout(ty, variant)?;
                for (i, (field, fty)) in fields.iter().zip(field_tys).enumerate() {
                    let foff = base_off + vlay.offsets.get(i).copied().unwrap_or(0) as u32;
                    self.write_const_static_bytes(field, fty, buf, foff, relocs, expr)?;
                }
                if variant != NONE
                    && let Some((tag, tag_offset, encoding)) = lay.tag
                {
                    let index = self.variant_index(variant);
                    let tag_val = match encoding {
                        Encoding::Direct => Some(self.world.def_discr[variant as usize]),
                        Encoding::Niche {
                            untagged,
                            lo,
                            hi: _,
                            start,
                        } => {
                            if index == untagged {
                                None
                            } else {
                                Some(start.wrapping_add((index - lo) as u128))
                            }
                        }
                    };
                    if let Some(tv) = tag_val {
                        let sz = tag.prim.bytes() as usize;
                        let t_off = off + tag_offset as usize;
                        let le = tv.to_le_bytes();
                        buf[t_off..t_off + sz].copy_from_slice(&le[..sz]);
                    }
                }
                Ok(())
            }
            ConstVal::Ref(inner) => {
                if !kind.is_ref() {
                    return unsupported("const static ref for non-ref type", expr);
                }
                let pointee = self.world.tys.inner(ty);
                if self.world.tys.kind(pointee) == K::Slice
                    && let ConstVal::Array(elems) = inner.as_ref()
                {
                    let elem_ty = self.world.tys.inner(pointee);
                    let arr_ty = self.world.tys.array(elem_ty, elems.len() as u32);
                    let data = self.const_val_static_data(inner, arr_ty, expr)?;
                    relocs.push(Reloc {
                        offset: base_off,
                        target: SymbolRef::Data(data),
                        addend: 0,
                    });
                    buf[off + 8..off + 16].copy_from_slice(&(elems.len() as u64).to_le_bytes());
                    return Ok(());
                }
                let data = self.const_val_static_data(inner, pointee, expr)?;
                relocs.push(Reloc {
                    offset: base_off,
                    target: SymbolRef::Data(data),
                    addend: 0,
                });
                Ok(())
            }
            ConstVal::Uninit => Ok(()),
            ConstVal::Repeat(val, count) => {
                if matches!(
                    val.as_ref(),
                    ConstVal::Int(0) | ConstVal::Bool(false) | ConstVal::Char(0) | ConstVal::Uninit
                ) {
                    return Ok(());
                }
                if self.world.tys.kind(ty) != K::Array {
                    return unsupported("const repeat for non-array type", expr);
                }
                let elem_ty = self.world.tys.inner(ty);
                let elem_lay = self.lay(elem_ty)?;
                let stride = elem_lay.size as u32;
                for i in 0..*count {
                    self.write_const_static_bytes(val, elem_ty, buf, base_off + (i as u32) * stride, relocs, expr)?;
                }
                Ok(())
            }
            ConstVal::RawBytes(raw) => {
                let take = raw.len().min(buf.len().saturating_sub(off));
                buf[off..off + take].copy_from_slice(&raw[..take]);
                Ok(())
            }
            ConstVal::StdInit(init) => self.write_std_init_bytes(init, ty, buf, base_off, relocs, expr),
        }
    }

    fn write_std_init_bytes(
        &mut self,
        init: &StdInitKind,
        ty: Ty,
        buf: &mut [u8],
        base_off: u32,
        relocs: &mut Vec<Reloc>,
        expr: u32,
    ) -> R<()> {
        let lay = self.lay(ty)?;
        let off = base_off as usize;
        match init {
            StdInitKind::Once => {
                if lay.size == 4 {
                    buf[off..off + 4].copy_from_slice(&3u32.to_le_bytes());
                    return Ok(());
                }
                unsupported("static initializer", expr)
            }
            StdInitKind::OnceLock => {
                if self.world.tys.kind(ty) != K::Adt {
                    return unsupported("static initializer", expr);
                }
                let adt = self.world.tys.a(ty);
                self.world.load_adt(adt);
                let (vlay, field_tys) = self.field_layout(ty, NONE)?;
                let fields = self.world.def_fields[adt as usize].clone();
                for (i, (f, fty)) in fields.iter().zip(field_tys).enumerate() {
                    if self.world.syms.str(f.name) == "once" {
                        let foff = base_off + vlay.offsets[i] as u32;
                        return self.write_std_init_bytes(&StdInitKind::Once, fty, buf, foff, relocs, expr);
                    }
                }
                unsupported("static initializer", expr)
            }
            StdInitKind::Mutex(inner) | StdInitKind::RwLock(inner) => {
                if self.world.tys.kind(ty) != K::Adt {
                    return unsupported("static initializer", expr);
                }
                let adt = self.world.tys.a(ty);
                self.world.load_adt(adt);
                let (vlay, field_tys) = self.field_layout(ty, NONE)?;
                let fields = self.world.def_fields[adt as usize].clone();
                for (i, (f, fty)) in fields.iter().zip(field_tys.iter().copied()).enumerate() {
                    if self.world.syms.str(f.name) == "data" {
                        let foff = base_off + vlay.offsets[i] as u32;
                        let inner_ty = if self.world.tys.kind(fty) == K::Adt
                            && self.world.name(self.world.tys.a(fty)) == "UnsafeCell"
                            && !self.world.tys.args_of(fty).is_empty()
                        {
                            self.world.tys.arg(fty, 0)
                        } else {
                            fty
                        };
                        return self.write_const_static_bytes(inner, inner_ty, buf, foff, relocs, expr);
                    }
                }
                for (i, (f, fty)) in fields.iter().zip(field_tys).enumerate() {
                    if self.world.syms.str(f.name) == "inner" && self.world.tys.kind(fty) == K::Adt {
                        let foff = base_off + vlay.offsets[i] as u32;
                        return self.write_std_init_bytes(init, fty, buf, foff, relocs, expr);
                    }
                }
                unsupported("static initializer", expr)
            }
            StdInitKind::VecEmpty => {
                if self.world.tys.kind(ty) != K::Adt {
                    return unsupported("static initializer", expr);
                }
                let elem_align = if self.world.tys.args_of(ty).is_empty() {
                    1u64
                } else {
                    let elem_ty = self.world.tys.arg(ty, 0);
                    u64::from(self.lay(elem_ty)?.align.max(1))
                };
                let mut cur_ty = ty;
                let mut cur_off = off;
                for _ in 0..12 {
                    let ck = self.world.tys.kind(cur_ty);
                    if matches!(ck, K::Ptr | K::PtrMut) {
                        buf[cur_off..cur_off + 8].copy_from_slice(&elem_align.to_le_bytes());
                        return Ok(());
                    }
                    if ck != K::Adt {
                        break;
                    }
                    let adt = self.world.tys.a(cur_ty);
                    self.world.load_adt(adt);
                    let (vlay, field_tys) = self.field_layout(cur_ty, NONE)?;
                    let fields = self.world.def_fields[adt as usize].clone();
                    let mut next = None;
                    for (i, (f, fty)) in fields.iter().zip(field_tys.iter().copied()).enumerate() {
                        let fname = self.world.syms.str(f.name);
                        if matches!(fname, "vec" | "buf" | "inner" | "ptr" | "pointer" | "0") {
                            next = Some((fty, cur_off + vlay.offsets[i] as usize));
                            break;
                        }
                    }
                    if next.is_none() && field_tys.len() == 1 {
                        next = Some((field_tys[0], cur_off + vlay.offsets[0] as usize));
                    }
                    let Some((nty, noff)) = next else {
                        break;
                    };
                    cur_ty = nty;
                    cur_off = noff;
                }
                unsupported("static initializer", expr)
            }
            StdInitKind::BTreeMapEmpty => Ok(()),
        }
    }

    fn lower_ext_mir_const(&mut self, rec_id: u16, mc_row: u32, ty: Ty, expr: u32) -> R<V> {
        use nanorust_export::schema;
        use nanorust_export::section::S;
        let rec = self.world.ext.recs[rec_id as usize];
        let row = mc_row as usize;
        let kind = rec.u8(S::McKind, row);
        let a = rec.u32(S::McA, row);
        let value = rec.u128(S::McValue, row);
        match kind {
            schema::MC_ZERO_SIZED => Ok(V::Zst),
            schema::MC_INT => {
                let lay = self.lay(ty)?;
                if lay.size == 0 {
                    return Ok(V::Zst);
                }
                match lay.repr {
                    Repr::Uninhabited => Ok(V::Zst),
                    Repr::Scalar(scalar) => match scalar.prim {
                        Prim::F32 => Ok(V::Scalar(self.b.f32const(f32::from_bits(value as u32)))),
                        Prim::F64 => Ok(V::Scalar(self.b.f64const(f64::from_bits(value as u64)))),
                        _ => {
                            let ir = ir_scalar(scalar);
                            Ok(V::Scalar(self.b.iconst(ir, value & ir.mask())))
                        }
                    },
                    Repr::Pair(_, _) | Repr::Memory => {
                        let sz = lay.size.max(1) as usize;
                        let mut bytes = vec![0u8; sz];
                        let le = value.to_le_bytes();
                        let take = sz.min(16);
                        bytes[..take].copy_from_slice(&le[..take]);
                        let data = self.data(bytes);
                        let data_addr = self.b.data_addr(data, 0);
                        if lay.repr == Repr::Memory {
                            let slot = self.slot(lay.size, lay.align)?;
                            let len = self.b.iconst(Type::I64, lay.size as u128);
                            self.b.memcpy(slot, data_addr, len);
                            Ok(V::Mem(slot))
                        } else {
                            self.canonical_owned(data_addr, ty)
                        }
                    }
                    Repr::Unsized => unsupported("unsized extern mir const", expr),
                }
            }
            schema::MC_SLICE => {
                let data = self.lower_ext_global_alloc(rec_id, a, expr)?;
                let ptr = self.b.data_addr(data, 0);
                let len = self.b.iconst(Type::I64, value);
                Ok(V::Pair(ptr, len))
            }
            schema::MC_PTR => {
                let data = self.lower_ext_global_alloc(rec_id, a, expr)?;
                let ptr = self.b.data_addr(data, value as i32);
                Ok(V::Scalar(ptr))
            }
            schema::MC_INDIRECT => {
                let data = self.lower_ext_global_alloc(rec_id, a, expr)?;
                let data_addr = self.b.data_addr(data, value as i32);
                let lay = self.lay(ty)?;
                if lay.size == 0 {
                    return Ok(V::Zst);
                }
                match lay.repr {
                    Repr::Uninhabited => Ok(V::Zst),
                    Repr::Memory => {
                        let slot = self.slot(lay.size, lay.align)?;
                        let len = self.b.iconst(Type::I64, lay.size as u128);
                        self.b.memcpy(slot, data_addr, len);
                        Ok(V::Mem(slot))
                    }
                    _ => self.canonical_owned(data_addr, ty),
                }
            }
            _ => unsupported("extern mir const kind", expr),
        }
    }

    fn lower_ext_global_alloc(&mut self, rec_id: u16, ga_id: u32, expr: u32) -> R<nanorust_ir::DataId> {
        use nanorust_export::schema;
        use nanorust_export::section::S;
        if let Some(&id) = self.ctx.ext_allocs.get(&(rec_id, ga_id)) {
            return Ok(id);
        }
        let rec = self.world.ext.recs[rec_id as usize];
        let row = ga_id as usize;
        let kind = rec.u8(S::GaKind, row) & 7;
        let a = rec.u32(S::GaA, row);
        if kind != schema::GA_MEMORY {
            return unsupported("extern non-memory global alloc", expr);
        }
        let alloc = a as usize;
        let align = 1u32 << rec.u8(S::AllocAlign, alloc).min(30);
        let byte_range = rec.csr(S::AllocByteStart, alloc);
        let bytes: Vec<u8> = byte_range.map(|at| rec.u8(S::AllocBytes, at)).collect();
        let provs: Vec<(u64, u32)> = rec
            .csr(S::AllocProvStart, alloc)
            .map(|at| (rec.u64(S::ProvOffset, at), rec.u32(S::ProvRef, at)))
            .collect();
        let mut relocs = Vec::with_capacity(provs.len());
        for (offset, target_ga) in provs {
            let target_data = self.lower_ext_global_alloc(rec_id, target_ga, expr)?;
            let off = offset as usize;
            let addend = if off + 8 <= bytes.len() {
                i64::from_le_bytes(bytes[off..off + 8].try_into().expect("reloc addend"))
            } else {
                0
            };
            relocs.push(Reloc {
                offset: offset as u32,
                target: SymbolRef::Data(target_data),
                addend,
            });
        }
        let name = format!("__front_ext_alloc_{rec_id}_{ga_id}");
        let id = self.module.declare_data(Data {
            name,
            linkage: Linkage::Local,
            visibility: Visibility::Default,
            align,
            mutable: false,
            tls: false,
            section: None,
            init: Some(DataInit::Bytes { bytes, relocs }),
        });
        self.ctx.ext_allocs.insert((rec_id, ga_id), id);
        Ok(id)
    }

    fn test_const_pat(&mut self, def: u32, place: Place, ty: Ty, fail: Block, pat: u32) -> R<()> {
        if let Some(val) = self.world.const_values.get(&def).cloned().or_else(|| self.world.ext_const_val(def)) {
            return self.test_const_val(&val, place, ty, fail, pat);
        }
        if let Some((rec_id, mc_row)) = self.world.ext_const_mir(def) {
            let kind = self.world.tys.kind(ty);
            if !kind.is_int() && kind != K::Bool && kind != K::Char {
                return unsupported("non-scalar constant pattern", pat);
            }
            let value = self.pat_value_scalar(place, ty)?;
            let expected = match self.lower_ext_mir_const(rec_id, mc_row, ty, pat)? {
                V::Scalar(v) => v,
                _ => return unsupported("scalar constant pattern", pat),
            };
            let ok = self.b.icmp(IntCC::Eq, value, expected);
            let pass = self.b.create_block();
            self.b.brif(ok, pass, &[], fail, &[]);
            self.b.switch_to_block(pass);
            return Ok(());
        }
        unsupported("constant pattern", pat)
    }

    fn test_bytes_pat(&mut self, expected_bytes: &[u8], place: Place, ty: Ty, fail: Block, pat: u32) -> R<()> {
        let kind = self.world.tys.kind(ty);
        let inner_kind = if kind.is_ref() {
            self.world.tys.kind(self.world.tys.inner(ty))
        } else {
            kind
        };
        if !(kind == K::Str || matches!(inner_kind, K::Str | K::Slice | K::Array)) {
            return unsupported("non-scalar constant pattern", pat);
        }
        let (actual_ptr, actual_len) = if kind == K::Str {
            match place {
                Place::Mem(ptr, Some(len)) => (ptr, len),
                _ => return unsupported("non-scalar constant pattern", pat),
            }
        } else if inner_kind == K::Array {
            let v = self.read(place, ty)?;
            let len = self.world.tys.b(self.world.tys.inner(ty)) as u128;
            match v {
                V::Scalar(ptr) => (ptr, self.b.iconst(Type::I64, len)),
                _ => return unsupported("non-scalar constant pattern", pat),
            }
        } else {
            let v = self.read(place, ty)?;
            match v {
                V::Pair(ptr, len) => (ptr, len),
                _ => return unsupported("non-scalar constant pattern", pat),
            }
        };
        let exp_len = self.b.iconst(Type::I64, expected_bytes.len() as u128);
        let len_ok = self.b.icmp(IntCC::Eq, actual_len, exp_len);
        let check_bytes = self.b.create_block();
        self.b.brif(len_ok, check_bytes, &[], fail, &[]);
        self.b.switch_to_block(check_bytes);
        if !expected_bytes.is_empty() {
            let exp_data = self.data(expected_bytes.to_vec());
            let exp_ptr = self.b.data_addr(exp_data, 0);
            let loop_head = self.b.create_block();
            let loop_body = self.b.create_block();
            let done = self.b.create_block();
            let idx = self.b.append_block_param(loop_head, Type::I64);
            let zero = self.b.iconst(Type::I64, 0);
            self.b.jump(loop_head, &[zero]);
            self.b.switch_to_block(loop_head);
            let more = self.b.icmp(IntCC::Ult, idx, exp_len);
            self.b.brif(more, loop_body, &[], done, &[]);
            self.b.switch_to_block(loop_body);
            let off = self.b.cast(CastOp::Bitcast, Type::Ptr, idx);
            let p1 = self.b.binary(BinaryOp::Iadd, actual_ptr, off);
            let p2 = self.b.binary(BinaryOp::Iadd, exp_ptr, off);
            let b1 = self.b.load(Type::I8, MemFlags::aligned(1), p1, 0);
            let b2 = self.b.load(Type::I8, MemFlags::aligned(1), p2, 0);
            let eq = self.b.icmp(IntCC::Eq, b1, b2);
            let step = self.b.create_block();
            self.b.brif(eq, step, &[], fail, &[]);
            self.b.switch_to_block(step);
            let one = self.b.iconst(Type::I64, 1);
            let next_i = self.b.binary(BinaryOp::Iadd, idx, one);
            self.b.jump(loop_head, &[next_i]);
            self.b.switch_to_block(done);
        }
        Ok(())
    }

    fn place_addr_or_spill(&mut self, place: Place, ty: Ty, _node: u32) -> R<Value> {
        match place {
            Place::Mem(addr, None) => Ok(addr),
            _ => {
                let lay = self.lay(ty)?;
                let v = self.read(place, ty)?;
                let slot = self.slot(lay.size.max(1), lay.align.max(1))?;
                self.store(Place::Mem(slot, None), v, ty)?;
                Ok(slot)
            }
        }
    }

    fn test_const_val(&mut self, val: &ConstVal, place: Place, ty: Ty, fail: Block, pat: u32) -> R<()> {
        let kind = self.world.tys.kind(ty);
        if let ConstVal::Str(s) = val {
            return self.test_bytes_pat(s.as_bytes(), place, ty, fail, pat);
        }
        if let ConstVal::Bytes(b) = val {
            return self.test_bytes_pat(b, place, ty, fail, pat);
        }
        match val {
            ConstVal::Tuple(elems) if kind == K::Tuple => {
                let elem_tys = self.world.tys.args_small(ty);
                if elems.len() != elem_tys.len() {
                    return unsupported("tuple constant pattern arity", pat);
                }
                let lay = self.lay(ty)?;
                let base = if lay.size == 0 {
                    None
                } else {
                    Some(self.place_addr_or_spill(place, ty, pat)?)
                };
                for (idx, (ev, &et)) in elems.iter().zip(&*elem_tys).enumerate() {
                    let elay = self.lay(et)?;
                    let fp = if elay.size == 0 {
                        Place::Zst
                    } else {
                        let b = base.unwrap();
                        let off = lay.offsets[idx];
                        let addr = if off == 0 {
                            b
                        } else {
                            let o = self.b.iconst(Type::Ptr, off as u128);
                            self.b.binary(BinaryOp::Iadd, b, o)
                        };
                        Place::Mem(addr, None)
                    };
                    self.test_const_val(ev, fp, et, fail, pat)?;
                }
                return Ok(());
            }
            ConstVal::Array(elems) if kind == K::Array => {
                let len = self.world.tys.b(ty) as usize;
                let et = self.world.tys.inner(ty);
                if elems.len() != len {
                    return unsupported("array constant pattern length", pat);
                }
                let elay = self.lay(et)?;
                let base = if elay.size == 0 || len == 0 {
                    None
                } else {
                    Some(self.place_addr_or_spill(place, ty, pat)?)
                };
                for (idx, ev) in elems.iter().enumerate() {
                    let fp = if elay.size == 0 {
                        Place::Zst
                    } else {
                        let b = base.unwrap();
                        let off = (idx as u64) * elay.size;
                        let addr = if off == 0 {
                            b
                        } else {
                            let o = self.b.iconst(Type::Ptr, off as u128);
                            self.b.binary(BinaryOp::Iadd, b, o)
                        };
                        Place::Mem(addr, None)
                    };
                    self.test_const_val(ev, fp, et, fail, pat)?;
                }
                return Ok(());
            }
            ConstVal::Struct(def, fields) if kind == K::Adt => {
                let adt = self.world.tys.a(ty);
                self.world.load_adt(adt);
                let variant = if self.world.kind(*def) == DefKind::Variant {
                    Some(*def)
                } else {
                    None
                };
                let owner = variant.unwrap_or(adt);
                if let Some(vdef) = variant
                    && self.world.def_variants[adt as usize].len() > 1
                    && let Some(cond) = self.variant_test(place, ty, vdef)?
                {
                    let next = self.b.create_block();
                    self.b.brif(cond, next, &[], fail, &[]);
                    self.b.switch_to_block(next);
                }
                let targs = self.world.tys.args_small(ty);
                let field_defs = self.world.def_fields[owner as usize].clone();
                if fields.len() != field_defs.len() {
                    return unsupported("struct constant pattern fields", pat);
                }
                if fields.is_empty() {
                    return Ok(());
                }
                let (lay, _) = self.field_layout(ty, owner)?;
                let base = if lay.size == 0 {
                    None
                } else {
                    Some(self.place_addr_or_spill(place, ty, pat)?)
                };
                for (idx, (fv, fd)) in fields.iter().zip(&field_defs).enumerate() {
                    let ft = self.world.subst_ty(fd.ty, &targs);
                    let ft = self.world.normalize_deep(ft);
                    let flay = self.lay(ft)?;
                    let fp = if flay.size == 0 {
                        Place::Zst
                    } else {
                        let b = base.unwrap();
                        let off = lay.offsets[idx];
                        let addr = if off == 0 {
                            b
                        } else {
                            let o = self.b.iconst(Type::Ptr, off as u128);
                            self.b.binary(BinaryOp::Iadd, b, o)
                        };
                        Place::Mem(addr, None)
                    };
                    self.test_const_val(fv, fp, ft, fail, pat)?;
                }
                return Ok(());
            }
            _ => {}
        }
        if !kind.is_int() && kind != K::Bool && kind != K::Char {
            return unsupported("non-scalar constant pattern", pat);
        }
        let value = self.pat_value_scalar(place, ty)?;
        let expected = match self.const_val(val, ty, pat)? {
            V::Scalar(v) => v,
            _ => return unsupported("non-scalar constant pattern", pat),
        };
        let equal = self.b.icmp(IntCC::Eq, value, expected);
        let next = self.b.create_block();
        self.b.brif(equal, next, &[], fail, &[]);
        self.b.switch_to_block(next);
        Ok(())
    }

    fn lower_to_bytes(&mut self, which: u8, value: V, from_ty: Ty, to_ty: Ty, _expr: u32) -> R<V> {
        let kind = self.world.tys.kind(from_ty);
        let bytes = kind.int_bytes() as u64;
        let mut scalar = self.scalar(value, from_ty)?;
        if kind == K::F32 {
            scalar = self.b.cast(CastOp::Bitcast, Type::I32, scalar);
        } else if kind == K::F64 {
            scalar = self.b.cast(CastOp::Bitcast, Type::I64, scalar);
        }
        if which == 1 && bytes > 1 {
            scalar = self.b.unary(UnaryOp::Bswap, scalar);
        }
        let lay = self.lay(to_ty)?;
        let addr = self.slot(lay.size, lay.align.max(bytes as u32))?;
        self.b.store(MemFlags::aligned(1), scalar, addr, 0);
        self.canonical_owned(addr, to_ty)
    }

    fn lower_from_bytes(&mut self, which: u8, value: V, from_ty: Ty, to_ty: Ty, expr: u32) -> R<V> {
        let kind = self.world.tys.kind(to_ty);
        let bytes = kind.int_bytes() as u64;
        let place = self.spill(value, from_ty)?;
        let addr = self.place_addr(place, from_ty, expr)?;
        let int_ty = match bytes {
            1 => Type::I8,
            2 => Type::I16,
            4 => Type::I32,
            8 => Type::I64,
            16 => Type::I128,
            _ => return unsupported("byte size", expr),
        };
        let mut scalar = self.b.load(int_ty, MemFlags::aligned(1), addr, 0);
        if which == 4 && bytes > 1 {
            scalar = self.b.unary(UnaryOp::Bswap, scalar);
        }
        if kind == K::F32 {
            scalar = self.b.cast(CastOp::Bitcast, Type::F32, scalar);
        } else if kind == K::F64 {
            scalar = self.b.cast(CastOp::Bitcast, Type::F64, scalar);
        }
        Ok(V::Scalar(scalar))
    }

    fn lit(&mut self, expr: u32, ty: Ty) -> R<V> {
        let token = self.src.lo(expr);
        let text = self.src.text(token);
        let kind = self.world.tys.kind(ty);
        match self.src.tok(token) {
            T::Int if kind.is_int() => {
                let value = parse_int(text).ok_or(Error::Unsupported("integer literal", expr))?;
                let ir = int_ir(kind);
                Ok(V::Scalar(self.b.iconst(ir, value & ir.mask())))
            }
            T::Int | T::Float if kind.is_float() => {
                let clean: String = text.chars().filter(|c| *c != '_').collect();
                let clean = clean.trim_end_matches("f32").trim_end_matches("f64");
                if clean.starts_with("0x") || clean.starts_with("0b") || clean.starts_with("0o") {
                    return unsupported("float literal in a radix", expr);
                }
                if kind == K::F32 {
                    let value: f32 = clean.parse().map_err(|_| Error::Unsupported("float literal", expr))?;
                    Ok(V::Scalar(self.b.f32const(value)))
                } else {
                    let value: f64 = clean.parse().map_err(|_| Error::Unsupported("float literal", expr))?;
                    Ok(V::Scalar(self.b.f64const(value)))
                }
            }
            T::KwTrue => Ok(V::Scalar(self.b.iconst(Type::I8, 1))),
            T::KwFalse => Ok(V::Scalar(self.b.iconst(Type::I8, 0))),
            T::Char => {
                let value = char_value(text).ok_or(Error::Unsupported("char literal", expr))?;
                Ok(V::Scalar(self.b.iconst(Type::I32, value as u128)))
            }
            T::Byte => {
                let bytes = unescape_bytes(text).ok_or(Error::Unsupported("byte literal", expr))?;
                if bytes.len() != 1 {
                    return unsupported("byte literal", expr);
                }
                Ok(V::Scalar(self.b.iconst(Type::I8, bytes[0] as u128)))
            }
            T::Str | T::RawStr => {
                let bytes = unescape_bytes(text).ok_or(Error::Unsupported("string literal escape", expr))?;
                let len = bytes.len();
                let data = self.data(bytes);
                let ptr = self.b.data_addr(data, 0);
                let len = self.b.iconst(Type::I64, len as u128);
                Ok(V::Pair(ptr, len))
            }
            T::ByteStr | T::RawByteStr => {
                let bytes = unescape_bytes(text).ok_or(Error::Unsupported("byte string escape", expr))?;
                let data = self.data(bytes);
                Ok(V::Scalar(self.b.data_addr(data, 0)))
            }
            T::CStr | T::RawCStr => {
                let mut bytes = unescape_bytes(text).ok_or(Error::Unsupported("c-string escape", expr))?;
                bytes.push(0);
                let len = bytes.len();
                let data = self.data(bytes);
                let ptr = self.b.data_addr(data, 0);
                let len = self.b.iconst(Type::I64, len as u128);
                Ok(V::Pair(ptr, len))
            }
            _ => unsupported("literal", expr),
        }
    }

    fn pack_const_into(&mut self, val: &ConstVal, ty: Ty, dst: &mut [u8]) -> Option<()> {
        let k = self.world.tys.kind(ty);
        match val {
            ConstVal::Int(n) if k.is_int() && dst.len() <= 16 => {
                dst.copy_from_slice(&n.to_le_bytes()[..dst.len()]);
                Some(())
            }
            ConstVal::Bool(b) if k == K::Bool && dst.len() == 1 => {
                dst[0] = u8::from(*b);
                Some(())
            }
            ConstVal::Char(c) if k == K::Char && dst.len() == 4 => {
                dst.copy_from_slice(&(*c).to_le_bytes());
                Some(())
            }
            ConstVal::Struct(def, fields) if fields.is_empty() && k == K::Adt && self.world.kind(*def) == DefKind::Variant => {
                let lay = self.lay(ty).ok()?;
                let discr = self.world.def_discr[*def as usize];
                if lay.size == 0 {
                    return Some(());
                }
                let tag_size = lay.size as usize;
                if tag_size <= 16 && dst.len() >= tag_size {
                    dst[..tag_size].copy_from_slice(&discr.to_le_bytes()[..tag_size]);
                    return Some(());
                }
                None
            }
            ConstVal::Tuple(items) if k == K::Tuple => {
                let lay = self.lay(ty).ok()?;
                let arg_tys = self.world.tys.args_small(ty);
                if items.len() != arg_tys.len() || items.len() != lay.offsets.len() {
                    return None;
                }
                for ((item, &aty), &off) in items.iter().zip(&*arg_tys).zip(&lay.offsets) {
                    let alay = self.lay(aty).ok()?;
                    let o = off as usize;
                    let s = alay.size as usize;
                    if o + s > dst.len() {
                        return None;
                    }
                    self.pack_const_into(item, aty, &mut dst[o..o + s])?;
                }
                Some(())
            }
            _ => None,
        }
    }

    fn pack_prim_const_array(&mut self, elems: &[ConstVal], elem_ty: Ty, elem_size: u64) -> Option<Vec<u8>> {
        if elem_size == 0 || elems.is_empty() {
            return None;
        }
        let es = elem_size as usize;
        let mut bytes = vec![0u8; elems.len() * es];
        for (i, elem) in elems.iter().enumerate() {
            self.pack_const_into(elem, elem_ty, &mut bytes[i * es..(i + 1) * es])?;
        }
        Some(bytes)
    }

    fn lower_tls_static(&mut self, def: u32, init_fn: u32, ty: Ty, expr: u32) -> R<V> {
        let inner_ty = self.world.tys.arg(ty, 0);
        let lay = self.lay(inner_ty)?;
        let val_align = lay.align.max(1);
        let val_off = (1u64).div_ceil(u64::from(val_align)) * u64::from(val_align);
        let total = (val_off + lay.size).max(1);
        let data_id = if let Some(&id) = self.ctx.statics.get(&def) {
            id
        } else {
            let name = format!("__front_tls_static_{def}");
            let id = self.module.declare_data(Data {
                name,
                linkage: Linkage::Local,
                visibility: Visibility::Default,
                align: val_align.max(8),
                mutable: true,
                tls: true,
                section: None,
                init: Some(DataInit::Zeros(total)),
            });
            self.ctx.statics.insert(def, id);
            id
        };
        let base = self.b.tls_addr(data_id);
        let flag = self.b.load(Type::I8, MemFlags::aligned(1), base, 0);
        let zero = self.b.iconst(Type::I8, 0);
        let is_uninit = self.b.icmp(IntCC::Eq, flag, zero);
        let init_blk = self.b.create_block();
        let done_blk = self.b.create_block();
        self.b.brif(is_uninit, init_blk, &[], done_blk, &[]);
        self.b.switch_to_block(init_blk);
        let abi = self.abi_for(init_fn, Tys::UNIT, expr)?;
        let val = self.call_args(&abi, &[], inner_ty)?;
        if !self.dead() {
            let val_off_v = self.b.iconst(Type::Ptr, val_off as u128);
            let val_ptr = self.b.binary(BinaryOp::Iadd, base, val_off_v);
            self.store(Place::Mem(val_ptr, None), val, inner_ty)?;
            let one = self.b.iconst(Type::I8, 1);
            self.b.store(MemFlags::aligned(1), one, base, 0);
            self.b.jump(done_blk, &[]);
        }
        self.b.switch_to_block(done_blk);
        let val_off_v = self.b.iconst(Type::Ptr, val_off as u128);
        let val_ptr = self.b.binary(BinaryOp::Iadd, base, val_off_v);
        Ok(V::Scalar(val_ptr))
    }

    fn static_data(&mut self, def: u32, ty: Ty, expr: u32) -> R<nanorust_ir::DataId> {
        if let Some(&id) = self.ctx.statics.get(&def) {
            return Ok(id);
        }
        let lay = self.lay(ty)?;
        let size = lay.size.max(1);
        let init = match self.world.const_values.get(&def).cloned() {
            Some(ConstVal::Int(0)) | Some(ConstVal::Bool(false)) | Some(ConstVal::Char(0)) | Some(ConstVal::Uninit) => {
                DataInit::Zeros(size)
            }
            Some(ConstVal::Repeat(ref inner, _))
                if matches!(
                    inner.as_ref(),
                    ConstVal::Int(0) | ConstVal::Bool(false) | ConstVal::Char(0) | ConstVal::Uninit
                ) =>
            {
                DataInit::Zeros(size)
            }
            Some(val) => {
                let mut bytes = vec![0u8; size as usize];
                let mut relocs = Vec::new();
                if lay.size > 0 && self.write_const_static_bytes(&val, ty, &mut bytes, 0, &mut relocs, expr).is_err() {
                    return unsupported("static initializer", expr);
                }
                if relocs.is_empty() && bytes.iter().all(|&b| b == 0) {
                    DataInit::Zeros(size)
                } else {
                    DataInit::Bytes { bytes, relocs }
                }
            }
            None if lay.size == 0 => DataInit::Zeros(size),
            None => return unsupported("static initializer", expr),
        };
        let path = self.world.path(def);
        let name = format!("nanorust.front.static.{}.{def}", path.replace("::", "."));
        let id = self.module.declare_data(Data {
            name,
            linkage: Linkage::Local,
            visibility: Visibility::Default,
            align: lay.align.max(1),
            mutable: true,
            tls: false,
            section: None,
            init: Some(init),
        });
        self.ctx.statics.insert(def, id);
        Ok(id)
    }

    fn is_bitwise_copy(&self, ty: Ty) -> bool {
        match self.world.tys.kind(ty) {
            K::Bool | K::Char | K::F32 | K::F64 | K::Never | K::Ref | K::Ptr | K::PtrMut | K::FnPtr => true,
            k if k.is_int() => true,
            K::Array => self.is_bitwise_copy(self.world.tys.inner(ty)),
            K::Tuple => self.world.tys.args_of(ty).iter().all(|&a| self.is_bitwise_copy(a)),
            _ => false,
        }
    }

    fn is_default_trait_method(&self, def: u32) -> bool {
        if self.world.name(def) != "default" {
            return false;
        }
        let parent = self.world.def_parent[def as usize];
        parent != NONE && self.world.kind(parent) == DefKind::Trait && self.world.name(parent) == "Default"
    }

    fn is_zero_default_ty(&self, ty: Ty) -> bool {
        let k = self.world.tys.kind(ty);
        if k.is_int() || k.is_float() || matches!(k, K::Bool | K::Char | K::Ptr | K::PtrMut) {
            return true;
        }
        match k {
            K::Array => self.is_zero_default_ty(self.world.tys.inner(ty)),
            K::Tuple => self.world.tys.args_of(ty).iter().all(|&a| self.is_zero_default_ty(a)),
            K::Adt => {
                let d = self.world.tys.a(ty);
                self.world.name(d).starts_with("Atomic")
            }
            _ => false,
        }
    }

    fn lower_default_value(&mut self, ty: Ty, default_def: u32, expr: u32) -> R<V> {
        if self.is_zero_default_ty(ty) {
            return self.lower_zero_value(ty);
        }
        if let Some(val) = self.try_lower_default_std(ty, default_def, expr)? {
            return Ok(val);
        }
        if self.world.tys.kind(ty) == K::Array {
            let elem_ty = self.world.tys.inner(ty);
            let count = self.world.tys.b(ty) as u64;
            let lay = self.lay(ty)?;
            if lay.size == 0 || count == 0 {
                return Ok(V::Zst);
            }
            let elem_lay = self.lay(elem_ty)?;
            let out = self.slot(lay.size, lay.align)?;
            let header = self.b.create_block();
            let body = self.b.create_block();
            let exit = self.b.create_block();
            let index = self.b.append_block_param(header, Type::I64);
            let zero = self.b.iconst(Type::I64, 0);
            self.b.jump(header, &[zero]);
            self.b.switch_to_block(header);
            let limit = self.b.iconst(Type::I64, count as u128);
            let more = self.b.icmp(IntCC::Ult, index, limit);
            self.b.brif(more, body, &[], exit, &[]);
            self.b.switch_to_block(body);
            let esize = self.b.iconst(Type::I64, elem_lay.size as u128);
            let off = self.b.binary(BinaryOp::Imul, index, esize);
            let off = self.b.cast(CastOp::Bitcast, Type::Ptr, off);
            let dst_el = self.b.binary(BinaryOp::Iadd, out, off);
            let val = self.lower_default_value(elem_ty, default_def, expr)?;
            if !self.dead() {
                self.store(Place::Mem(dst_el, None), val, elem_ty)?;
                let one = self.b.iconst(Type::I64, 1);
                let next = self.b.binary(BinaryOp::Iadd, index, one);
                self.b.jump(header, &[next]);
            }
            self.b.switch_to_block(exit);
            return self.read(Place::Mem(out, None), ty);
        }
        let args = self.world.tys.tuple(&[ty]);
        let abi = self.abi_for(default_def, args, expr)?;
        self.call_args(&abi, &[], ty)
    }

    fn lower_zero_value(&mut self, ty: Ty) -> R<V> {
        let lay = self.lay(ty)?;
        if lay.size == 0 {
            return Ok(V::Zst);
        }
        let slot = self.b.create_slot(lay.size as u32, lay.align);
        let addr = self.b.stack_addr(slot, 0);
        let size = lay.size as i32;
        if size <= 128 {
            let z64 = self.b.iconst(Type::I64, 0);
            let mut off = 0i32;
            while off + 8 <= size {
                self.b.store(MemFlags::aligned(1), z64, addr, off);
                off += 8;
            }
            if off < size {
                let z8 = self.b.iconst(Type::I8, 0);
                while off < size {
                    self.b.store(MemFlags::aligned(1), z8, addr, off);
                    off += 1;
                }
            }
        } else {
            let hdr = self.b.create_block();
            let body = self.b.create_block();
            let done = self.b.create_block();
            let idx = self.b.append_block_param(hdr, Type::I64);
            let zero = self.b.iconst(Type::I64, 0);
            let limit = self.b.iconst(Type::I64, lay.size as u128);
            self.b.jump(hdr, &[zero]);
            self.b.switch_to_block(hdr);
            let cond = self.b.icmp(IntCC::Ult, idx, limit);
            self.b.brif(cond, body, &[], done, &[]);
            self.b.switch_to_block(body);
            let z8 = self.b.iconst(Type::I8, 0);
            let base_i64 = self.b.cast(CastOp::Bitcast, Type::I64, addr);
            let dst_i64 = self.b.binary(BinaryOp::Iadd, base_i64, idx);
            let dst = self.b.cast(CastOp::Bitcast, Type::Ptr, dst_i64);
            self.b.store(MemFlags::aligned(1), z8, dst, 0);
            let one = self.b.iconst(Type::I64, 1);
            let next = self.b.binary(BinaryOp::Iadd, idx, one);
            self.b.jump(hdr, &[next]);
            self.b.switch_to_block(done);
        }
        self.read(Place::Mem(addr, None), ty)
    }

    pub(super) fn lower_clone_value(&mut self, ptr: Value, ty: Ty, clone_def: u32, expr: u32) -> R<V> {
        if self.is_bitwise_copy(ty) {
            return self.read(Place::Mem(ptr, None), ty);
        }
        if let Some(val) = self.try_lower_clone_std(ptr, ty, clone_def, expr)? {
            return Ok(val);
        }
        if self.world.tys.kind(ty) == K::Array {
            let elem_ty = self.world.tys.inner(ty);
            let count = self.world.tys.b(ty) as u64;
            let lay = self.lay(ty)?;
            if lay.size == 0 || count == 0 {
                return Ok(V::Zst);
            }
            let elem_lay = self.lay(elem_ty)?;
            let out = self.slot(lay.size, lay.align)?;
            if !self.needs_drop(elem_ty)? && self.is_bitwise_copy(elem_ty) {
                let len = self.b.iconst(Type::I64, lay.size as u128);
                self.b.memcpy(out, ptr, len);
                return self.read(Place::Mem(out, None), ty);
            }
            let header = self.b.create_block();
            let body = self.b.create_block();
            let exit = self.b.create_block();
            let index = self.b.append_block_param(header, Type::I64);
            let zero = self.b.iconst(Type::I64, 0);
            self.b.jump(header, &[zero]);
            self.b.switch_to_block(header);
            let limit = self.b.iconst(Type::I64, count as u128);
            let more = self.b.icmp(IntCC::Ult, index, limit);
            self.b.brif(more, body, &[], exit, &[]);
            self.b.switch_to_block(body);
            let esize = self.b.iconst(Type::I64, elem_lay.size as u128);
            let off = self.b.binary(BinaryOp::Imul, index, esize);
            let off = self.b.cast(CastOp::Bitcast, Type::Ptr, off);
            let src_el = self.b.binary(BinaryOp::Iadd, ptr, off);
            let dst_el = self.b.binary(BinaryOp::Iadd, out, off);
            let cloned = self.lower_clone_value(src_el, elem_ty, clone_def, expr)?;
            if !self.dead() {
                self.store(Place::Mem(dst_el, None), cloned, elem_ty)?;
                let one = self.b.iconst(Type::I64, 1);
                let next = self.b.binary(BinaryOp::Iadd, index, one);
                self.b.jump(header, &[next]);
            }
            self.b.switch_to_block(exit);
            return self.read(Place::Mem(out, None), ty);
        }
        if self.world.tys.kind(ty) == K::Closure && !self.needs_drop(ty)? {
            return self.read(Place::Mem(ptr, None), ty);
        }
        if self.world.tys.kind(ty) == K::Tuple {
            let elems = self.world.tys.args_small(ty);
            let lay = self.lay(ty)?;
            if lay.size == 0 {
                return Ok(V::Zst);
            }
            let out = self.slot(lay.size, lay.align)?;
            let mut built: Vec<Value> = Vec::new();
            for (index, &elem_ty) in elems.iter().enumerate() {
                let off = lay.offsets[index];
                let src_ptr = if off == 0 {
                    ptr
                } else {
                    let d = self.b.iconst(Type::Ptr, off as u128);
                    self.b.binary(BinaryOp::Iadd, ptr, d)
                };
                let cloned = self.lower_clone_value(src_ptr, elem_ty, clone_def, expr)?;
                if self.dead() {
                    return Ok(V::Zst);
                }
                let dst_ptr = if off == 0 {
                    out
                } else {
                    let d = self.b.iconst(Type::Ptr, off as u128);
                    self.b.binary(BinaryOp::Iadd, out, d)
                };
                self.store(Place::Mem(dst_ptr, None), cloned, elem_ty)?;
                if self.needs_drop(elem_ty)? {
                    self.temps.push(Owned::Temp {
                        addr: dst_ptr,
                        ty: elem_ty,
                    });
                    built.push(dst_ptr);
                }
            }
            self.release_held(&built);
            return self.read(Place::Mem(out, None), ty);
        }
        let clone_args = self.world.tys.tuple(&[ty]);
        let clone_abi = self.abi_for(clone_def, clone_args, expr)?;
        let ref_ty = self.world.tys.reference(ty, false);
        self.call_args(&clone_abi, &[(V::Scalar(ptr), ref_ty)], ty)
    }

    fn is_clone_trait_method(&mut self, def: u32) -> bool {
        if self.world.name(def) != "clone" {
            return false;
        }
        let parent = self.world.def_parent[def as usize];
        parent != NONE && self.world.kind(parent) == DefKind::Trait && self.world.lang_def("clone") == Some(parent)
    }

    fn data(&mut self, bytes: Vec<u8>) -> nanorust_ir::DataId {
        if let Some(id) = self.ctx.datas.get(&bytes) {
            return *id;
        }
        let name = format!("nanorust.front.bytes.{}", self.ctx.datas.len());
        let id = self.module.declare_data(Data {
            name,
            linkage: Linkage::Local,
            visibility: Visibility::Default,
            align: 1,
            mutable: false,
            tls: false,
            section: None,
            init: Some(DataInit::Bytes {
                bytes: bytes.clone(),
                relocs: Vec::new(),
            }),
        });
        self.ctx.datas.insert(bytes, id);
        id
    }

    fn location(&mut self, node: u32) -> R<Value> {
        let mut outer = node;
        while (outer as usize + 1) < self.src.ast.kind.len()
            && self.src.kind(outer + 1) == N::ExprParen
            && self.src.first(outer + 1) == self.src.first(outer)
        {
            outer += 1;
        }
        let token = self.src.lo(outer);
        self.location_token(token)
    }

    fn location_token(&mut self, token: u32) -> R<Value> {
        let file = self.t.file;
        let (line, col) = if let Some(starts) = self.ctx.file_line_starts.get(file as usize)
            && !starts.is_empty()
        {
            let offset = self.src.tokens.start[token as usize] as usize;
            let line_idx = starts.partition_point(|&s| (s as usize) <= offset).saturating_sub(1);
            let line = (line_idx as u32) + 1;
            let line_start = starts[line_idx] as usize;
            let slice = &self.src.source[line_start..offset];
            let col = if slice.is_ascii() {
                (offset - line_start) as u32 + 1
            } else {
                slice.chars().count() as u32 + 1
            };
            (line, col)
        } else {
            self.src.line_col(token)
        };
        let key = (file, line, col);
        if let Some(id) = self.ctx.location_datas.get(&key) {
            return Ok(self.b.data_addr(*id, 0));
        }
        let fidx = file as usize;
        let path_len = self.ctx.file_names.get(fidx).map_or(0, String::len);
        let path_data = if let Some(Some(cached)) = self.ctx.file_path_datas.get(fidx) {
            *cached
        } else {
            let mut path_bytes = self.ctx.file_names.get(fidx).map_or_else(Vec::new, |p| {
                let mut v = Vec::with_capacity(p.len() + 1);
                v.extend_from_slice(p.as_bytes());
                v
            });
            path_bytes.push(0);
            let id = self.data(path_bytes);
            if fidx < self.ctx.file_path_datas.len() {
                self.ctx.file_path_datas[fidx] = Some(id);
            }
            id
        };
        let mut bytes = vec![0u8; 24];
        bytes[8..16].copy_from_slice(&(path_len as u64).to_le_bytes());
        bytes[16..20].copy_from_slice(&line.to_le_bytes());
        bytes[20..24].copy_from_slice(&col.to_le_bytes());
        let name = format!("nanorust.front.location.{}", self.ctx.location_datas.len());
        let id = self.module.declare_data(Data {
            name,
            linkage: Linkage::Local,
            visibility: Visibility::Default,
            align: 8,
            mutable: false,
            tls: false,
            section: None,
            init: Some(DataInit::Bytes {
                bytes,
                relocs: vec![Reloc {
                    offset: 0,
                    target: SymbolRef::Data(path_data),
                    addend: 0,
                }],
            }),
        });
        self.ctx.location_datas.insert(key, id);
        Ok(self.b.data_addr(id, 0))
    }

    #[inline]
    pub(super) fn is_std_ext_def(&self, def: u32) -> bool {
        let Some(&(rec_id, _)) = self.world.ext.def_src.get(&def) else {
            return false;
        };
        matches!(
            self.world.ext.recs[rec_id as usize].krate(),
            "core" | "alloc" | "std" | "hashbrown" | "libc"
        )
    }

    fn has_rust_alloc_import(&mut self) -> bool {
        if let Some(cached) = self.ctx.has_rust_alloc {
            return cached;
        }
        let has = self.ctx.imports.contains_key("__rust_alloc")
            || self.world.panic_symbols.contains_key("__rust_alloc")
            || self.sysroot_runtime_symbol("__rust_alloc").is_some();
        self.ctx.has_rust_alloc = Some(has);
        has
    }

    fn std_call_blocked_by_missing_alloc(&mut self, def: u32) -> bool {
        if !matches!(self.world.name(def), "make_mut") {
            return false;
        }
        !self.has_rust_alloc_import()
    }

    fn hashmap_reserve_has_ext_hasher(&self, def: u32, values: &[(V, Ty)]) -> bool {
        if self.world.name(def) != "reserve" || values.len() != 2 {
            return false;
        }
        let recv_ty = values[0].1;
        if self.world.tys.kind(recv_ty) != K::RefMut {
            return false;
        }
        let map_ty = self.world.tys.inner(recv_ty);
        if self.world.tys.kind(map_ty) != K::Adt || self.world.name(self.world.tys.a(map_ty)) != "HashMap" {
            return false;
        }
        let margs = self.world.tys.args_of(map_ty);
        let Some(&s_ty) = margs.get(2) else {
            return false;
        };
        if self.world.tys.kind(s_ty) != K::Adt || self.world.name(self.world.tys.a(s_ty)) != "BuildHasherDefault" {
            return false;
        }
        let Some(&h_ty) = self.world.tys.args_of(s_ty).first() else {
            return false;
        };
        self.world.tys.kind(h_ty) == K::Adt && self.world.ext.def_src.contains_key(&self.world.tys.a(h_ty))
    }

    fn std_method_blocked_by_missing_alloc(&mut self, def: u32) -> bool {
        if !matches!(
            self.world.name(def),
            "resize_with" | "split_off" | "dedup_by_key" | "make_mut" | "reserve" | "reserve_exact" | "entry"
        ) {
            return false;
        }
        !self.has_rust_alloc_import()
    }

    fn import(&mut self, name: &str, params: &[Type]) -> R<FuncId> {
        if let Some(id) = self.ctx.imports.get(name) {
            return Ok(*id);
        }
        let (symbol, sig) = if self.world.exported || !self.world.ext.recs.is_empty() {
            let found = match self.world.panic_symbols.get(name).cloned() {
                Some(found) => Some(found),
                None => self.world.lang_fn_symbol(name),
            };
            if let Some((symbol, sig)) = found {
                if sig.param_types() != params {
                    return unsupported("panic function with an unexpected signature", NONE);
                }
                (symbol, sig)
            } else if self.world.exported {
                return unsupported("panic function missing from the export", NONE);
            } else {
                (name.to_string(), Signature::new(params, &[]))
            }
        } else {
            (name.to_string(), Signature::new(params, &[]))
        };
        let id = self
            .ctx
            .get_or_declare_func(self.module, &symbol, sig, Linkage::Import, Visibility::Default);
        self.ctx.imports.insert(name.to_string(), id);
        Ok(id)
    }

    fn panic_call(&mut self, name: &str, args: &[Value]) -> R<()> {
        let types: Vec<Type> = args.iter().map(|arg| self.b.body.value_type(*arg)).collect();
        let func = self.import(name, &types)?;
        let current = self.b.current_block().expect("panic inside a block");
        self.b.set_cold(current);
        match self.cleanup_pad()? {
            Some(pad) => {
                let next = self.b.create_block();
                self.b.invoke(nanorust_ir::Callee::Direct(func), args, &[], (next, &[]), (pad, &[]));
                self.b.switch_to_block(next);
                self.b.trap();
            }
            None => {
                self.b.call(func, args, &[]);
                self.b.trap();
            }
        }
        Ok(())
    }

    fn panic_if(&mut self, cond: Value, name: &str, node: u32, extra: &[Value]) -> R<()> {
        let bad = self.b.create_block();
        let good = self.b.create_block();
        self.b.brif(cond, bad, &[], good, &[]);
        self.b.switch_to_block(bad);
        let location = self.location(node)?;
        let mut args = extra.to_vec();
        args.push(location);
        self.panic_call(name, &args)?;
        self.b.switch_to_block(good);
        Ok(())
    }

    fn binop_text(&self, expr: u32) -> String {
        let children = self.src.children(expr);
        let mut out = String::new();
        for token in self.src.hi(children[0])..self.src.lo(children[1]) {
            out.push_str(self.src.text(token));
        }
        if self.src.kind(expr) == N::ExprAssignOp {
            out.pop();
        }
        out
    }

    fn unary(&mut self, expr: u32, ty: Ty) -> R<V> {
        let inner = self.src.children(expr)[0];
        match self.src.tok(self.src.lo(expr)) {
            T::Star => {
                let place = self.place(expr)?;
                if self.dead() {
                    return Ok(V::Zst);
                }
                self.read(place, ty)
            }
            T::Minus => {
                if let Res::Def(def) = self.t.res(expr)
                    && !self.world.tys.kind(ty).is_float()
                    && !(self.world.tys.kind(ty).is_int() && self.world.tys.kind(ty).is_signed())
                {
                    let inner_ty = self.adjusted_ty(inner);
                    let inner_ty = self.coerced_ty(inner, inner_ty);
                    let value = self.operand(inner)?;
                    if self.dead() {
                        return Ok(V::Zst);
                    }
                    let args = self.node_args(expr);
                    let abi = self.abi_for(def, args, expr)?;
                    return self.call_args(&abi, &[(value, inner_ty)], ty);
                }
                let inner_ty = self.adjusted_ty(inner);
                if self.src.kind(inner) == N::ExprLit && self.world.tys.kind(ty).is_int() {
                    let text = self.src.text(self.src.lo(inner));
                    let value = parse_int(text).ok_or(Error::Unsupported("integer literal", inner))?;
                    let ir = int_ir(self.world.tys.kind(ty));
                    return Ok(V::Scalar(self.b.iconst(ir, value.wrapping_neg() & ir.mask())));
                }
                let value = self.operand(inner)?;
                if self.dead() {
                    return Ok(V::Zst);
                }
                let value = self.scalar(value, inner_ty)?;
                let kind = self.world.tys.kind(ty);
                if kind.is_float() {
                    return Ok(V::Scalar(self.b.unary(UnaryOp::Fneg, value)));
                }
                if self.world.overflow_checks {
                    let ir = int_ir(kind);
                    let min = self.b.iconst(ir, (1u128 << (ir.bits() - 1)) & ir.mask());
                    let overflow = self.b.icmp(IntCC::Eq, value, min);
                    self.panic_if(overflow, "panic_const_neg_overflow", expr, &[])?;
                }
                Ok(V::Scalar(self.b.unary(UnaryOp::Ineg, value)))
            }
            T::Bang => {
                if let Res::Def(def) = self.t.res(expr)
                    && !self.world.tys.kind(ty).is_int()
                    && self.world.tys.kind(ty) != K::Bool
                {
                    let inner_ty = self.adjusted_ty(inner);
                    let inner_ty = self.coerced_ty(inner, inner_ty);
                    let value = self.operand(inner)?;
                    if self.dead() {
                        return Ok(V::Zst);
                    }
                    let args = self.node_args(expr);
                    let abi = self.abi_for(def, args, expr)?;
                    return self.call_args(&abi, &[(value, inner_ty)], ty);
                }
                let inner_ty = self.adjusted_ty(inner);
                let value = self.operand(inner)?;
                if self.dead() {
                    return Ok(V::Zst);
                }
                let value = self.scalar(value, inner_ty)?;
                if self.world.tys.kind(ty) == K::Bool {
                    let one = self.b.iconst(Type::I8, 1);
                    return Ok(V::Scalar(self.b.binary(BinaryOp::Bxor, value, one)));
                }
                Ok(V::Scalar(self.b.unary(UnaryOp::Bnot, value)))
            }
            _ => unsupported("unary operator", expr),
        }
    }

    fn binary(&mut self, expr: u32, ty: Ty) -> R<V> {
        let children = self.src.children(expr);
        let op = self.binop_text(expr);
        if let Res::SliceEq(negate) = self.t.res(expr) {
            let (lp, lt) = self.adjusted_place(children[0])?;
            if self.dead() {
                return Ok(V::Zst);
            }
            let (rp, rt) = self.adjusted_place(children[1])?;
            if self.dead() {
                return Ok(V::Zst);
            }
            let extract = |this: &mut Self, p: Place, t: Ty, node: u32| -> R<(Value, Value, Ty)> {
                let mut cur_p = p;
                let mut cur_t = t;
                if this.world.tys.kind(cur_t).is_ref() {
                    let v = this.read(cur_p, cur_t)?;
                    cur_t = this.world.tys.inner(cur_t);
                    cur_p = match v {
                        V::Scalar(ptr) => Place::Mem(ptr, None),
                        V::Pair(ptr, meta) => Place::Mem(ptr, Some(meta)),
                        _ => return unsupported("slice eq ref", node),
                    };
                }
                let ptr = this.place_addr(cur_p, cur_t, node)?;
                match this.world.tys.kind(cur_t) {
                    K::Slice => {
                        let Place::Mem(_, Some(len)) = cur_p else {
                            return unsupported("slice eq len", node);
                        };
                        Ok((ptr, len, this.world.tys.inner(cur_t)))
                    }
                    K::Array => {
                        let len = this.b.iconst(Type::I64, this.world.tys.b(cur_t) as u128);
                        Ok((ptr, len, this.world.tys.inner(cur_t)))
                    }
                    _ => unsupported("slice eq operand", node),
                }
            };
            let (lptr, llen, elem_ty) = extract(self, lp, lt, children[0])?;
            let (rptr, rlen, _) = extract(self, rp, rt, children[1])?;
            let elem_lay = self.lay(elem_ty)?;
            let len_eq = self.b.icmp(IntCC::Eq, llen, rlen);
            let cmp_bb = self.b.create_block();
            let done_bb = self.b.create_block();
            let res_var = self.b.declare_var(Type::I8);
            let false_v = self.b.iconst(Type::I8, 0);
            self.b.def_var(res_var, false_v);
            self.b.brif(len_eq, cmp_bb, &[], done_bb, &[]);
            self.b.switch_to_block(cmp_bb);
            let byte_len = if elem_lay.size == 1 {
                llen
            } else {
                let es = self.b.iconst(Type::I64, elem_lay.size as u128);
                self.b.binary(BinaryOp::Imul, llen, es)
            };
            let memcmp = self.ctx.get_or_declare_func(
                self.module,
                "memcmp",
                Signature::new(&[Type::Ptr, Type::Ptr, Type::I64], &[Type::I32]),
                Linkage::Import,
                Visibility::Default,
            );
            let zero64 = self.b.iconst(Type::I64, 0);
            let is_zero = self.b.icmp(IntCC::Eq, byte_len, zero64);
            let call_bb = self.b.create_block();
            let true_v = self.b.iconst(Type::I8, 1);
            self.b.def_var(res_var, true_v);
            self.b.brif(is_zero, done_bb, &[], call_bb, &[]);
            self.b.switch_to_block(call_bb);
            let c = self.b.call(memcmp, &[lptr, rptr, byte_len], &[Type::I32])[0];
            let zero32 = self.b.iconst(Type::I32, 0);
            let eq = self.b.icmp(IntCC::Eq, c, zero32);
            self.b.def_var(res_var, eq);
            self.b.jump(done_bb, &[]);
            self.b.switch_to_block(done_bb);
            let mut out = self.b.use_var(res_var);
            if negate {
                let one = self.b.iconst(Type::I8, 1);
                out = self.b.binary(BinaryOp::Bxor, out, one);
            }
            return Ok(V::Scalar(out));
        }
        if let Res::Def(def) = self.t.res(expr) {
            let is_cmp = matches!(op.as_str(), "==" | "!=" | "<" | "<=" | ">" | ">=");
            let mut values = Vec::new();
            if is_cmp {
                for operand in [children[0], children[1]] {
                    let (place, place_ty) = self.adjusted_place(operand)?;
                    if self.dead() {
                        return Ok(V::Zst);
                    }
                    let addr = self.place_addr(place, place_ty, operand)?;
                    let ref_ty = self.world.tys.reference(place_ty, false);
                    let ref_val = match place {
                        Place::Mem(_, Some(meta)) => V::Pair(addr, meta),
                        _ => V::Scalar(addr),
                    };
                    values.push((ref_val, ref_ty));
                }
            } else {
                let mut held = Vec::new();
                for operand in [children[0], children[1]] {
                    let op_ty = self.adjusted_ty(operand);
                    let op_ty = self.coerced_ty(operand, op_ty);
                    let val = self.operand(operand)?;
                    if self.dead() {
                        return Ok(V::Zst);
                    }
                    let val = self.hold_arg(val, op_ty, &mut held)?;
                    values.push((val, op_ty));
                }
                self.release_held(&held);
            }
            let args = self.node_args(expr);
            if matches!(op.as_str(), "==" | "!=")
                && values.len() == 2
                && let Some(val) = self.try_inline_eq(values[0], values[1], op == "!=", expr)?
            {
                return Ok(val);
            }
            if matches!(op.as_str(), "<" | "<=" | ">" | ">=")
                && values.len() == 2
                && let Some(val) = self.try_inline_partial_ord(values[0], values[1], op.as_str(), expr)?
            {
                return Ok(val);
            }
            if !self.std_call_blocked_by_missing_alloc(def)
                && let Some(val) = self.try_lower_std_call(def, &values, ty, expr)?
            {
                return Ok(val);
            }
            if op == "!=" && self.is_default_external_ne(def, args) {
                let parent = self.world.def_parent[def as usize];
                if let Some(eq_def) = self.world.trait_method(parent, "eq") {
                    let eq_abi = self.abi_for(eq_def, args, expr)?;
                    if eq_abi.args.len() == values.len() + 1 {
                        let location = self.location(expr)?;
                        let location_ty = self.world.tys.ptr(Tys::UNIT, false);
                        values.push((V::Scalar(location), location_ty));
                    }
                    let eq_val = self.call_args(&eq_abi, &values, ty)?;
                    if self.dead() {
                        return Ok(V::Zst);
                    }
                    let b = self.scalar(eq_val, Tys::BOOL)?;
                    let one = self.b.iconst(Type::I8, 1);
                    return Ok(V::Scalar(self.b.binary(BinaryOp::Bxor, b, one)));
                }
            }
            match self.abi_for(def, args, expr) {
                Ok(abi) => {
                    if abi.args.len() == values.len() + 1 {
                        let location = self.location(expr)?;
                        let location_ty = self.world.tys.ptr(Tys::UNIT, false);
                        values.push((V::Scalar(location), location_ty));
                    }
                    return self.call_args(&abi, &values, ty);
                }
                Err(Error::Missing(_)) if op == "!=" && self.world.name(def) == "ne" => {
                    let parent = self.world.def_parent[def as usize];
                    if parent != NONE
                        && self.world.kind(parent) == DefKind::Trait
                        && let Some(eq_def) = self.world.trait_method(parent, "eq")
                    {
                        let eq_abi = self.abi_for(eq_def, args, expr)?;
                        if eq_abi.args.len() == values.len() + 1 {
                            let location = self.location(expr)?;
                            let location_ty = self.world.tys.ptr(Tys::UNIT, false);
                            values.push((V::Scalar(location), location_ty));
                        }
                        let eq_val = self.call_args(&eq_abi, &values, ty)?;
                        if self.dead() {
                            return Ok(V::Zst);
                        }
                        let b = self.scalar(eq_val, Tys::BOOL)?;
                        let one = self.b.iconst(Type::I8, 1);
                        return Ok(V::Scalar(self.b.binary(BinaryOp::Bxor, b, one)));
                    }
                    return self.abi_for(def, args, expr).and_then(|abi| {
                        if abi.args.len() == values.len() + 1 {
                            let location = self.location(expr)?;
                            let location_ty = self.world.tys.ptr(Tys::UNIT, false);
                            values.push((V::Scalar(location), location_ty));
                        }
                        self.call_args(&abi, &values, ty)
                    });
                }
                Err(e) => return Err(e),
            }
        }
        if op == "&&" || op == "||" {
            let lhs = self.operand(children[0])?;
            if self.dead() {
                return Ok(V::Zst);
            }
            let lhs = self.scalar(lhs, Tys::BOOL)?;
            let rhs_block = self.b.create_block();
            let join = self.b.create_block();
            let result = self.b.append_block_param(join, Type::I8);
            if op == "&&" {
                self.b.brif(lhs, rhs_block, &[], join, &[lhs]);
            } else {
                self.b.brif(lhs, join, &[lhs], rhs_block, &[]);
            }
            self.b.switch_to_block(rhs_block);
            let before = self.moves.clone();
            let rhs_temp_mark = self.temps.len();
            let rhs = self.operand(children[1])?;
            let after = self.moves.clone();
            self.moves = self.merge_moves(&[before, after]);
            if !self.dead() {
                let rhs = self.scalar(rhs, Tys::BOOL)?;
                while self.temps.len() > rhs_temp_mark {
                    let owned = self.temps.pop().expect("temp");
                    let pad = self.cleanup_pad()?;
                    if let Owned::Temp { addr, ty } = owned {
                        self.drop_glue(addr, ty, pad)?;
                    }
                }
                self.b.jump(join, &[rhs]);
            } else {
                self.temps.truncate(rhs_temp_mark);
            }
            self.b.switch_to_block(join);
            return Ok(V::Scalar(result));
        }
        let lhs_ty = self.adjusted_ty(children[0]);
        let rhs_ty = self.adjusted_ty(children[1]);
        let lhs = self.operand(children[0])?;
        if self.dead() {
            return Ok(V::Zst);
        }
        let rhs = self.operand(children[1])?;
        if self.dead() {
            return Ok(V::Zst);
        }
        let a = self.scalar(lhs, lhs_ty)?;
        let b = self.scalar(rhs, rhs_ty)?;
        if matches!(op.as_str(), "==" | "!=" | "<" | ">" | "<=" | ">=") {
            let kind = self.world.tys.kind(lhs_ty);
            let result = if kind.is_float() {
                self.b.fcmp(float_cc(&op), a, b)
            } else {
                self.b.icmp(int_cc(&op, kind.is_signed()), a, b)
            };
            let _ = ty;
            return Ok(V::Scalar(result));
        }
        let value = self.arith(&op, a, b, lhs_ty, rhs_ty, expr)?;
        Ok(V::Scalar(value))
    }

    fn arith(&mut self, op: &str, a: Value, b: Value, ty: Ty, rhs_ty: Ty, expr: u32) -> R<Value> {
        let kind = self.world.tys.kind(ty);
        if kind.is_float() {
            let op = match op {
                "+" => BinaryOp::Fadd,
                "-" => BinaryOp::Fsub,
                "*" => BinaryOp::Fmul,
                "/" => BinaryOp::Fdiv,
                "%" => BinaryOp::Frem,
                _ => return unsupported("float operator", expr),
            };
            return Ok(self.b.binary(op, a, b));
        }
        let signed = kind.is_signed();
        let ir = self.b.body.value_type(a);
        let checks = self.world.overflow_checks;
        let add_checks = checks && !nanorust_sim_core::armed(nanorust_sim_core::Canary::FrontOverflowUnchecked);
        let overflow_op = |name: &str| -> Option<(OverflowOp, &'static str)> {
            match (name, signed) {
                ("+", false) => Some((OverflowOp::Uadd, "panic_const_add_overflow")),
                ("+", true) => Some((OverflowOp::Sadd, "panic_const_add_overflow")),
                ("-", false) => Some((OverflowOp::Usub, "panic_const_sub_overflow")),
                ("-", true) => Some((OverflowOp::Ssub, "panic_const_sub_overflow")),
                ("*", false) => Some((OverflowOp::Umul, "panic_const_mul_overflow")),
                ("*", true) => Some((OverflowOp::Smul, "panic_const_mul_overflow")),
                _ => None,
            }
        };
        match op {
            "+" | "-" | "*" => {
                if (if op == "+" { add_checks } else { checks }) && kind != K::Bool {
                    let (overflow, panic) = overflow_op(op).expect("overflow op");
                    let (value, flag) = self.b.overflow(overflow, a, b);
                    self.panic_if(flag, panic, expr, &[])?;
                    Ok(value)
                } else {
                    let op = match op {
                        "+" => BinaryOp::Iadd,
                        "-" => BinaryOp::Isub,
                        _ => BinaryOp::Imul,
                    };
                    Ok(self.b.binary(op, a, b))
                }
            }
            "/" | "%" => {
                let is_div = op == "/";
                let zero = self.b.iconst(ir, 0);
                let by_zero = self.b.icmp(IntCC::Eq, b, zero);
                self.panic_if(
                    by_zero,
                    if is_div {
                        "panic_const_div_by_zero"
                    } else {
                        "panic_const_rem_by_zero"
                    },
                    expr,
                    &[],
                )?;
                if signed {
                    let minus_one = self.b.iconst(ir, ir.mask());
                    let min = self.b.iconst(ir, 1u128 << (ir.bits() - 1));
                    let is_minus_one = self.b.icmp(IntCC::Eq, b, minus_one);
                    let is_min = self.b.icmp(IntCC::Eq, a, min);
                    let both = self.b.binary(BinaryOp::Band, is_minus_one, is_min);
                    self.panic_if(
                        both,
                        if is_div {
                            "panic_const_div_overflow"
                        } else {
                            "panic_const_rem_overflow"
                        },
                        expr,
                        &[],
                    )?;
                }
                let op = match (is_div, signed) {
                    (true, true) => BinaryOp::Sdiv,
                    (true, false) => BinaryOp::Udiv,
                    (false, true) => BinaryOp::Srem,
                    (false, false) => BinaryOp::Urem,
                };
                Ok(self.b.binary(op, a, b))
            }
            "&" => Ok(self.b.binary(BinaryOp::Band, a, b)),
            "|" => Ok(self.b.binary(BinaryOp::Bor, a, b)),
            "^" => Ok(self.b.binary(BinaryOp::Bxor, a, b)),
            "<<" | ">>" => {
                let bits = ir.bits() as u128;
                let rhs_ir = self.b.body.value_type(b);
                if checks {
                    let limit = self.b.iconst(rhs_ir, bits);
                    let too_big = self.b.icmp(IntCC::Uge, b, limit);
                    self.panic_if(
                        too_big,
                        if op == "<<" {
                            "panic_const_shl_overflow"
                        } else {
                            "panic_const_shr_overflow"
                        },
                        expr,
                        &[],
                    )?;
                }
                let _ = rhs_ty;
                let mask = self.b.iconst(rhs_ir, bits - 1);
                let amount = self.b.binary(BinaryOp::Band, b, mask);
                let op = match (op, signed) {
                    ("<<", _) => BinaryOp::Ishl,
                    (_, true) => BinaryOp::Sshr,
                    _ => BinaryOp::Ushr,
                };
                Ok(self.b.binary(op, a, amount))
            }
            _ => unsupported("integer operator", expr),
        }
    }

    fn cast(&mut self, expr: u32, to: Ty) -> R<V> {
        let inner = self.src.children(expr)[0];
        let from = self.adjusted_ty(inner);
        let value = self.operand(inner)?;
        if self.dead() {
            return Ok(V::Zst);
        }
        if matches!(self.t.adj(inner).coerce, Coerce::Unsize | Coerce::UnsizeDyn(_) | Coerce::MutToConst) {
            return Ok(value);
        }
        let from = if self.t.adj(inner).coerce == Coerce::RefToPtr {
            let pointee = self.world.tys.inner(from);
            self.world.tys.ptr(pointee, true)
        } else {
            from
        };
        if from == to {
            return Ok(value);
        }
        let fk = self.world.tys.kind(from);
        let tk = self.world.tys.kind(to);
        if fk.is_ptr() && tk.is_ptr() {
            let fl = self.lay(from)?;
            let tl = self.lay(to)?;
            if matches!(fl.repr, Repr::Pair(..)) {
                if matches!(tl.repr, Repr::Pair(..)) {
                    let (p, m) = self.pair(value, from)?;
                    return Ok(V::Pair(p, m));
                }
                let (p, _) = self.pair(value, from)?;
                return Ok(V::Scalar(p));
            }
        }
        let value = self.scalar(value, from)?;
        let from_ir = self.b.body.value_type(value);
        let to_ir = match tk {
            k if k.is_int() => int_ir(k),
            K::Char => Type::I32,
            K::F32 => Type::F32,
            K::F64 => Type::F64,
            K::Ptr | K::PtrMut => Type::Ptr,
            K::FnPtr => Type::Ptr,
            _ => return unsupported("cast target", expr),
        };
        let from_signed =
            fk.is_signed() || (fk == K::Adt && self.lay(from).ok().is_some_and(|l| matches!(l.repr, Repr::Scalar(s) if s.signed)));
        let result = if fk.is_float() && tk.is_float() {
            if from_ir == to_ir {
                value
            } else if to_ir == Type::F64 {
                self.b.cast(CastOp::Fpromote, Type::F64, value)
            } else {
                self.b.cast(CastOp::Fdemote, Type::F32, value)
            }
        } else if fk.is_float() {
            self.b
                .cast(if tk.is_signed() { CastOp::FtoSSat } else { CastOp::FtoUSat }, to_ir, value)
        } else if tk.is_float() {
            self.b.cast(if from_signed { CastOp::StoF } else { CastOp::UtoF }, to_ir, value)
        } else if from_ir == to_ir {
            value
        } else if to_ir == Type::Ptr {
            let wide = if from_ir.bits() == 64 {
                value
            } else if from_ir.bits() > 64 {
                self.b.cast(CastOp::Trunc, Type::I64, value)
            } else {
                self.b.cast(if from_signed { CastOp::Sext } else { CastOp::Zext }, Type::I64, value)
            };
            self.b.cast(CastOp::Bitcast, Type::Ptr, wide)
        } else if from_ir == Type::Ptr {
            let as_i64 = self.b.cast(CastOp::Bitcast, Type::I64, value);
            if to_ir == Type::I64 {
                as_i64
            } else if to_ir.bits() < 64 {
                self.b.cast(CastOp::Trunc, to_ir, as_i64)
            } else {
                self.b.cast(CastOp::Zext, to_ir, as_i64)
            }
        } else if from_ir.bits() == to_ir.bits() {
            self.b.cast(CastOp::Bitcast, to_ir, value)
        } else if from_ir.bits() > to_ir.bits() {
            self.b.cast(CastOp::Trunc, to_ir, value)
        } else {
            self.b.cast(if from_signed { CastOp::Sext } else { CastOp::Zext }, to_ir, value)
        };
        Ok(V::Scalar(result))
    }

    fn call_args(&mut self, abi: &FnAbi, arg_values: &[(V, Ty)], ret_ty: Ty) -> R<V> {
        let pad = if abi.can_unwind { self.cleanup_pad()? } else { None };
        self.call_args_with_pad(abi, arg_values, ret_ty, pad)
    }

    pub(super) fn call_args_with_pad(&mut self, abi: &FnAbi, arg_values: &[(V, Ty)], ret_ty: Ty, pad: Option<Block>) -> R<V> {
        let mut args_buf = [Value::new(0); 16];
        let mut args_len = 0usize;
        let mut args_heap: Option<Vec<Value>> = None;
        let push_arg = |val: Value, buf: &mut [Value; 16], len: &mut usize, heap: &mut Option<Vec<Value>>| {
            if let Some(v) = heap.as_mut() {
                v.push(val);
            } else if *len < buf.len() {
                buf[*len] = val;
                *len += 1;
            } else {
                let mut v = Vec::with_capacity(32);
                v.extend_from_slice(buf);
                v.push(val);
                *heap = Some(v);
            }
        };
        let (ret_size, ret_align, ret_repr) = self.lay_basic(ret_ty)?;
        let sret = if abi.ret == Pass::Indirect {
            let addr = self.slot(ret_size, ret_align)?;
            push_arg(addr, &mut args_buf, &mut args_len, &mut args_heap);
            Some(addr)
        } else {
            None
        };
        let mut sig_idx = usize::from(sret.is_some());
        for (args_index, ((value, ty), pass)) in arg_values.iter().zip(&abi.args).enumerate() {
            match pass {
                Pass::Ignore => {}
                Pass::Direct => {
                    let mut scalar = self.scalar(*value, *ty)?;
                    if let Some(p) = abi.sig.params.get(sig_idx) {
                        let got = self.b.body.value_type(scalar);
                        if got != p.ty {
                            if matches!((got, p.ty), (Type::I64, Type::Ptr) | (Type::Ptr, Type::I64)) {
                                scalar = self.b.cast(CastOp::Bitcast, p.ty, scalar);
                            } else if got.is_int() && p.ty.is_int() {
                                let op = if got.bytes() > p.ty.bytes() {
                                    CastOp::Trunc
                                } else if self.world.tys.kind(*ty).is_signed() {
                                    CastOp::Sext
                                } else {
                                    CastOp::Zext
                                };
                                scalar = self.b.cast(op, p.ty, scalar);
                            }
                        }
                    }
                    sig_idx += 1;
                    push_arg(scalar, &mut args_buf, &mut args_len, &mut args_heap);
                }
                Pass::Pair => {
                    let (mut a, mut b) = self.pair(*value, *ty)?;
                    if let Some(p) = abi.sig.params.get(sig_idx) {
                        let got = self.b.body.value_type(a);
                        if got != p.ty {
                            if matches!((got, p.ty), (Type::I64, Type::Ptr) | (Type::Ptr, Type::I64)) {
                                a = self.b.cast(CastOp::Bitcast, p.ty, a);
                            } else if got.is_int() && p.ty.is_int() {
                                let op = if got.bytes() > p.ty.bytes() { CastOp::Trunc } else { CastOp::Zext };
                                a = self.b.cast(op, p.ty, a);
                            }
                        }
                    }
                    if let Some(p) = abi.sig.params.get(sig_idx + 1) {
                        let got = self.b.body.value_type(b);
                        if got != p.ty {
                            if matches!((got, p.ty), (Type::I64, Type::Ptr) | (Type::Ptr, Type::I64)) {
                                b = self.b.cast(CastOp::Bitcast, p.ty, b);
                            } else if got.is_int() && p.ty.is_int() {
                                let op = if got.bytes() > p.ty.bytes() { CastOp::Trunc } else { CastOp::Zext };
                                b = self.b.cast(op, p.ty, b);
                            }
                        }
                    }
                    sig_idx += 2;
                    push_arg(a, &mut args_buf, &mut args_len, &mut args_heap);
                    push_arg(b, &mut args_buf, &mut args_len, &mut args_heap);
                }
                Pass::Indirect | Pass::IndirectOnStack => {
                    let place = match value {
                        V::Mem(addr) => *addr,
                        other => match self.spill(*other, *ty)? {
                            Place::Mem(addr, _) => addr,
                            _ => return unsupported("indirect argument", NONE),
                        },
                    };
                    sig_idx += 1;
                    push_arg(place, &mut args_buf, &mut args_len, &mut args_heap);
                }
                Pass::Cast => {
                    let parts = abi.arg_casts[args_index].clone();
                    let values = self.cast_parts(*value, *ty, &parts)?;
                    sig_idx += values.len();
                    for v in values {
                        push_arg(v, &mut args_buf, &mut args_len, &mut args_heap);
                    }
                }
                Pass::Unsupported => return unsupported("argument passing mode", NONE),
            }
        }
        let mut ret_buf = [Type::I64; 4];
        let ret_heap: Option<Vec<Type>>;
        let returns: &[Type] = if abi.sig.returns.len() <= ret_buf.len() {
            for (i, r) in abi.sig.returns.iter().enumerate() {
                ret_buf[i] = r.ty;
            }
            &ret_buf[..abi.sig.returns.len()]
        } else {
            ret_heap = Some(abi.sig.return_types());
            ret_heap.as_deref().expect("ret_heap")
        };
        let results = if let Some(fixed_ir_params) = abi.sig.variadic {
            let mut full_params = abi.sig.params.clone();
            for &(value, ty) in &arg_values[abi.args.len()..] {
                let lay_id = layout(self.world, ty)?;
                let pass = pass_of(self.world, lay_id);
                let repr = self.world.layouts[lay_id as usize].repr;
                match (pass, repr) {
                    (Pass::Ignore, _) => {}
                    (Pass::Direct, Repr::Scalar(scalar)) => {
                        let mut sv = self.scalar(value, ty)?;
                        let ir_ty = self.b.body.value_type(sv);
                        let pushed_ty = match ir_ty {
                            Type::I8 | Type::I16 => {
                                let op = if scalar.signed { CastOp::Sext } else { CastOp::Zext };
                                sv = self.b.cast(op, Type::I32, sv);
                                Type::I32
                            }
                            Type::F32 => {
                                sv = self.b.cast(CastOp::Fpromote, Type::F64, sv);
                                Type::F64
                            }
                            other => other,
                        };
                        full_params.push(AbiParam::new(pushed_ty));
                        push_arg(sv, &mut args_buf, &mut args_len, &mut args_heap);
                    }
                    (Pass::Pair, Repr::Pair(a, b)) => {
                        let (va, vb) = self.pair(value, ty)?;
                        full_params.push(AbiParam::new(ir_scalar(a)));
                        full_params.push(AbiParam::new(ir_scalar(b)));
                        push_arg(va, &mut args_buf, &mut args_len, &mut args_heap);
                        push_arg(vb, &mut args_buf, &mut args_len, &mut args_heap);
                    }
                    _ => {
                        let place = match value {
                            V::Mem(addr) => addr,
                            other => match self.spill(other, ty)? {
                                Place::Mem(addr, _) => addr,
                                _ => return unsupported("variadic indirect argument", NONE),
                            },
                        };
                        full_params.push(AbiParam::new(Type::Ptr));
                        push_arg(place, &mut args_buf, &mut args_len, &mut args_heap);
                    }
                }
            }
            let args_slice: &[Value] = match args_heap.as_deref() {
                Some(v) => v,
                None => &args_buf[..args_len],
            };
            let call_sig = Signature {
                call_conv: abi.sig.call_conv,
                params: full_params,
                returns: abi.sig.returns.clone(),
                variadic: Some(fixed_ir_params),
            };
            let sig_id = self.module.add_sig(call_sig);
            let callee_ptr = self.b.func_addr(abi.func);
            match pad {
                Some(pad) => {
                    let mut all = Vec::with_capacity(args_slice.len() + 1);
                    all.push(callee_ptr);
                    all.extend_from_slice(args_slice);
                    let next = self.b.create_block();
                    let results = self
                        .b
                        .invoke(nanorust_ir::Callee::Indirect(sig_id), &all, returns, (next, &[]), (pad, &[]));
                    self.b.switch_to_block(next);
                    results
                }
                None => self.b.call_indirect(sig_id, callee_ptr, args_slice, returns),
            }
        } else {
            let args_slice: &[Value] = match args_heap.as_deref() {
                Some(v) => v,
                None => &args_buf[..args_len],
            };
            match pad {
                Some(pad) => {
                    let next = self.b.create_block();
                    let results = self
                        .b
                        .invoke(nanorust_ir::Callee::Direct(abi.func), args_slice, returns, (next, &[]), (pad, &[]));
                    self.b.switch_to_block(next);
                    results
                }
                None => self.b.call(abi.func, args_slice, returns),
            }
        };
        if self.world.tys.kind(ret_ty) == K::Never || ret_repr == Repr::Uninhabited {
            self.b.unreachable();
            return Ok(V::Zst);
        }
        Ok(match abi.ret {
            Pass::Ignore => V::Zst,
            Pass::Direct => V::Scalar(results[0]),
            Pass::Pair => V::Pair(results[0], results[1]),
            Pass::Indirect => V::Mem(sret.expect("sret")),
            Pass::Cast => {
                let addr = self.cast_slot(ret_ty, &abi.ret_cast)?;
                for ((offset, _), value) in abi.ret_cast.iter().zip(results) {
                    self.b.store(MemFlags::aligned(1), value, addr, *offset as i32);
                }
                self.canonical_owned(addr, ret_ty)?
            }
            _ => return unsupported("return mode", NONE),
        })
    }

    fn call(&mut self, expr: u32, ty: Ty) -> R<V> {
        let children = self.src.children(expr);
        let callee = children[0];
        match self.t.res(expr) {
            Res::Def(def) => {
                let mut vbuf = [(V::Zst, Ty::NONE); 8];
                let mut vlen = 0usize;
                let mut vheap: Option<Vec<(V, Ty)>> = None;
                let mut held = Vec::new();
                for arg in &children[1..] {
                    let arg_ty = self.adjusted_ty(*arg);
                    let arg_ty = self.coerced_ty(*arg, arg_ty);
                    let value = self.operand(*arg)?;
                    if self.dead() {
                        return Ok(V::Zst);
                    }
                    let value = self.hold_arg(value, arg_ty, &mut held)?;
                    if let Some(v) = vheap.as_mut() {
                        v.push((value, arg_ty));
                    } else if vlen < vbuf.len() {
                        vbuf[vlen] = (value, arg_ty);
                        vlen += 1;
                    } else {
                        let mut v = Vec::with_capacity(16);
                        v.extend_from_slice(&vbuf);
                        v.push((value, arg_ty));
                        vheap = Some(v);
                    }
                }
                self.release_held(&held);
                let args = self.node_args(callee);
                let values: &[(V, Ty)] = match vheap.as_deref() {
                    Some(v) => v,
                    None => &vbuf[..vlen],
                };
                let is_ext_def = self.world.ext.def_src.contains_key(&def);
                let is_std_ext = is_ext_def && self.is_std_ext_def(def);
                if (!is_ext_def || is_std_ext)
                    && !self.std_call_blocked_by_missing_alloc(def)
                    && let Some(val) = self.try_lower_std_call(def, values, ty, expr)?
                {
                    return Ok(val);
                }
                if is_std_ext {
                    if let Some(val) = self.try_num_intrinsic(def, values, ty)? {
                        return Ok(val);
                    }
                    if let Some(val) = self.try_vec_or_string_ctor(def, values, ty, expr)? {
                        return Ok(val);
                    }
                    if !self.std_method_blocked_by_missing_alloc(def)
                        && let Some(val) = self.try_lower_extra_std_method(def, values, ty, expr)?
                    {
                        return Ok(val);
                    }
                }
                if values.len() == 1
                    && self.world.name(def) == "from"
                    && let Some(val) = self.try_lower_conversion(values[0].0, values[0].1, ty, expr)?
                {
                    return Ok(val);
                }
                if values.len() == 2
                    && ty == Tys::BOOL
                    && self.world.name(def) == "eq"
                    && self.world.ext.def_src.contains_key(&def)
                    && self.world.path_small(def).starts_with("core::ptr::")
                {
                    let a_ty = values[0].1;
                    let b_ty = values[1].1;
                    let a_lay = self.lay(a_ty)?;
                    let b_lay = self.lay(b_ty)?;
                    if a_lay.size == 8 && b_lay.size == 8 {
                        let a = self.scalar(values[0].0, a_ty)?;
                        let b = self.scalar(values[1].0, b_ty)?;
                        return Ok(V::Scalar(self.b.icmp(IntCC::Eq, a, b)));
                    }
                    if a_lay.size == 16 && b_lay.size == 16 {
                        let (a0, a1) = self.pair(values[0].0, a_ty)?;
                        let (b0, b1) = self.pair(values[1].0, b_ty)?;
                        let eq0 = self.b.icmp(IntCC::Eq, a0, b0);
                        let eq1 = self.b.icmp(IntCC::Eq, a1, b1);
                        return Ok(V::Scalar(self.b.binary(BinaryOp::Band, eq0, eq1)));
                    }
                }
                if values.len() == 1 && self.is_clone_trait_method(def) && self.world.tys.kind(values[0].1).is_ref() {
                    let ptr = self.scalar(values[0].0, values[0].1)?;
                    if self.is_bitwise_copy(ty) || matches!(self.world.tys.kind(ty), K::Tuple | K::Array) {
                        return self.lower_clone_value(ptr, ty, def, expr);
                    }
                    if self.world.tys.inner(values[0].1) == ty
                        && let Some(val) = self.try_lower_clone_std(ptr, ty, def, expr)?
                    {
                        return Ok(val);
                    }
                }
                if values.is_empty() && self.is_default_trait_method(def) && self.world.tys.kind(ty) == K::Array {
                    return self.lower_default_value(ty, def, expr);
                }
                let abi = self.abi_for(def, args, expr)?;
                let cur_len = match vheap.as_ref() {
                    Some(v) => v.len(),
                    None => vlen,
                };
                if abi.sig.variadic.is_none() && abi.args.len() == cur_len + 1 {
                    let location = self.location(expr)?;
                    let location_ty = self.world.tys.ptr(Tys::UNIT, false);
                    if let Some(v) = vheap.as_mut() {
                        v.push((V::Scalar(location), location_ty));
                    } else if vlen < vbuf.len() {
                        vbuf[vlen] = (V::Scalar(location), location_ty);
                        vlen += 1;
                    } else {
                        let mut v = Vec::with_capacity(16);
                        v.extend_from_slice(&vbuf);
                        v.push((V::Scalar(location), location_ty));
                        vheap = Some(v);
                    }
                } else if abi.sig.variadic.is_none() && cur_len > abi.args.len() && self.world.ext.def_src.contains_key(&def) && {
                    let p = self.world.path_small(def);
                    p.starts_with("core::arch::") || p.starts_with("core::core_arch::")
                } {
                    if let Some(v) = vheap.as_mut() {
                        v.truncate(abi.args.len());
                    } else {
                        vlen = abi.args.len();
                    }
                }
                let final_values: &[(V, Ty)] = match vheap.as_deref() {
                    Some(v) => v,
                    None => &vbuf[..vlen],
                };
                self.call_args(&abi, final_values, ty)
            }
            Res::Builtin => {
                let Res::Def(ctor) = self.t.res(callee) else {
                    return unsupported("constructor call", expr);
                };
                let mut vbuf = [V::Zst; 8];
                let mut vlen = 0usize;
                let mut vheap: Option<Vec<V>> = None;
                for arg in &children[1..] {
                    let value = self.operand(*arg)?;
                    if self.dead() {
                        return Ok(V::Zst);
                    }
                    if let Some(v) = vheap.as_mut() {
                        v.push(value);
                    } else if vlen < vbuf.len() {
                        vbuf[vlen] = value;
                        vlen += 1;
                    } else {
                        let mut v = Vec::with_capacity(16);
                        v.extend_from_slice(&vbuf);
                        v.push(value);
                        vheap = Some(v);
                    }
                }
                let slice = match vheap.as_deref() {
                    Some(v) => v,
                    None => &vbuf[..vlen],
                };
                self.construct(ty, ctor, slice)
            }
            Res::PrimBytes(which) => {
                let arg_ty = self.adjusted_ty(children[1]);
                let value = self.operand(children[1])?;
                if self.dead() {
                    return Ok(V::Zst);
                }
                if which < 3 {
                    self.lower_to_bytes(which, value, arg_ty, ty, expr)
                } else {
                    self.lower_from_bytes(which, value, arg_ty, ty, expr)
                }
            }
            Res::Mac(tag) => self.lower_mac_call(tag, expr, &children[1..], ty),
            Res::FnPtr => self.lower_fn_ptr_call(callee, &children[1..], ty, expr),
            Res::Closure(_) | Res::FnTraitCall => self.lower_closure_direct_call(callee, &children[1..], ty, expr),
            _ => unsupported("call kind", expr),
        }
    }

    fn abi_param_for_scalar(scalar: Scalar) -> nanorust_ir::AbiParam {
        let ir = ir_scalar(scalar);
        let kind = if scalar.prim.bytes() < 4 && scalar.prim != Prim::F32 && scalar.prim != Prim::F64 && scalar.prim != Prim::Ptr {
            if scalar.signed {
                nanorust_ir::ParamKind::Sext
            } else {
                nanorust_ir::ParamKind::Zext
            }
        } else {
            nanorust_ir::ParamKind::Plain
        };
        nanorust_ir::AbiParam { ty: ir, kind }
    }

    fn lower_fn_ptr_call(&mut self, callee: u32, arg_nodes: &[u32], ret_ty: Ty, expr: u32) -> R<V> {
        let callee_ty = self.adjusted_ty(callee);
        let callee_val = self.operand(callee)?;
        if self.dead() {
            return Ok(V::Zst);
        }
        let mut held = Vec::new();
        let callee_val = self.hold_arg(callee_val, callee_ty, &mut held)?;
        let mut values = Vec::new();
        for arg in arg_nodes {
            let arg_ty = self.adjusted_ty(*arg);
            let arg_ty = self.coerced_ty(*arg, arg_ty);
            let value = self.operand(*arg)?;
            if self.dead() {
                return Ok(V::Zst);
            }
            let value = self.hold_arg(value, arg_ty, &mut held)?;
            values.push((value, arg_ty));
        }
        self.release_held(&held);
        let callee_ptr = self.scalar(callee_val, callee_ty)?;
        let ret_lay = self.lay(ret_ty)?;
        let mut params = Vec::new();
        let mut returns = Vec::new();
        let mut ir_args = Vec::new();
        let mut sret_addr = None;
        let ret_pass = if ret_lay.size == 0 || ret_lay.repr == Repr::Uninhabited {
            Pass::Ignore
        } else {
            match ret_lay.repr {
                Repr::Scalar(sc) => {
                    returns.push(Self::abi_param_for_scalar(sc));
                    Pass::Direct
                }
                Repr::Pair(a, b) if a.prim != Prim::I128 && b.prim != Prim::I128 => {
                    returns.push(Self::abi_param_for_scalar(a));
                    returns.push(Self::abi_param_for_scalar(b));
                    Pass::Pair
                }
                _ => {
                    let slot = self.b.create_slot(ret_lay.size as u32, ret_lay.align);
                    let addr = self.b.stack_addr(slot, 0);
                    params.push(AbiParam {
                        ty: Type::Ptr,
                        kind: ParamKind::Sret,
                    });
                    ir_args.push(addr);
                    sret_addr = Some(addr);
                    Pass::Indirect
                }
            }
        };
        for (value, arg_ty) in &values {
            let lay = self.lay(*arg_ty)?;
            if lay.size == 0 || lay.repr == Repr::Uninhabited {
                continue;
            }
            match lay.repr {
                Repr::Scalar(sc) => {
                    params.push(Self::abi_param_for_scalar(sc));
                    ir_args.push(self.scalar(*value, *arg_ty)?);
                }
                Repr::Pair(a, b) if a.prim != Prim::I128 && b.prim != Prim::I128 => {
                    params.push(Self::abi_param_for_scalar(a));
                    params.push(Self::abi_param_for_scalar(b));
                    let (va, vb) = self.pair(*value, *arg_ty)?;
                    ir_args.push(va);
                    ir_args.push(vb);
                }
                _ => {
                    let place = self.spill(*value, *arg_ty)?;
                    let addr = self.place_addr(place, *arg_ty, expr)?;
                    params.push(AbiParam::new(Type::Ptr));
                    ir_args.push(addr);
                }
            }
        }
        let sig = Signature {
            call_conv: nanorust_ir::CallConv::C,
            params,
            returns,
            variadic: None,
        };
        let ret_types = sig.return_types();
        let sig_id = self.module.add_sig(sig);
        let pad = self.cleanup_pad()?;
        let results = match pad {
            Some(pad) => {
                let mut all = Vec::with_capacity(ir_args.len() + 1);
                all.push(callee_ptr);
                all.extend_from_slice(&ir_args);
                let next = self.b.create_block();
                let results = self
                    .b
                    .invoke(nanorust_ir::Callee::Indirect(sig_id), &all, &ret_types, (next, &[]), (pad, &[]));
                self.b.switch_to_block(next);
                results
            }
            None => self.b.call_indirect(sig_id, callee_ptr, &ir_args, &ret_types),
        };
        if self.world.tys.kind(ret_ty) == K::Never || ret_lay.repr == Repr::Uninhabited {
            self.b.unreachable();
            return Ok(V::Zst);
        }
        Ok(match ret_pass {
            Pass::Ignore => V::Zst,
            Pass::Direct => V::Scalar(results[0]),
            Pass::Pair => V::Pair(results[0], results[1]),
            Pass::Indirect => V::Mem(sret_addr.expect("sret")),
            _ => return unsupported("indirect call return mode", expr),
        })
    }

    fn lower_mac_call(&mut self, tag: u8, expr: u32, args: &[u32], ty: Ty) -> R<V> {
        match tag {
            0 => {
                let msg = self.operand(args[0])?;
                if self.dead() {
                    return Ok(V::Zst);
                }
                let Some(panic_def) = self.world.path_def("core::panicking::panic") else {
                    return unsupported("core::panicking::panic", expr);
                };
                let abi = self.abi_for(panic_def, Tys::UNIT, expr)?;
                let str_ref = self.world.tys.reference(Tys::STR, false);
                let mut values = vec![(msg, str_ref)];
                if abi.args.len() == 2 {
                    let location = self.location(expr)?;
                    values.push((V::Scalar(location), self.world.tys.ptr(Tys::UNIT, false)));
                }
                let _ = self.call_args(&abi, &values, Tys::NEVER)?;
                if !self.dead() {
                    self.b.unreachable();
                }
                Ok(V::Zst)
            }
            1..=5 | 11 => {
                let (writer_node, tpl_node, fmt_args) = if tag == 5 || tag == 11 {
                    (Some(args[0]), args[1], &args[2..])
                } else {
                    (None, args[0], &args[1..])
                };
                let writer_val = if let Some(w) = writer_node {
                    let w_ty = self.adjusted_ty(w);
                    if self.world.tys.kind(w_ty).is_ref() {
                        let v = self.operand(w)?;
                        if self.dead() {
                            return Ok(V::Zst);
                        }
                        Some((v, w_ty))
                    } else {
                        let place = self.place(w)?;
                        if self.dead() {
                            return Ok(V::Zst);
                        }
                        let addr = self.place_addr(place, w_ty, w)?;
                        let ref_ty = self.world.tys.reference(w_ty, true);
                        Some((V::Scalar(addr), ref_ty))
                    }
                } else {
                    None
                };
                let arguments = self.build_fmt_arguments(tpl_node, fmt_args, expr)?;
                if self.dead() {
                    return Ok(V::Zst);
                }
                let Some(args_def) = self.world.path_def("core::fmt::Arguments") else {
                    return unsupported("core::fmt::Arguments", expr);
                };
                let args_ty = self.world.tys.adt(args_def, &[Tys::REGION]);
                match tag {
                    1 => {
                        let Some(def) = self.world.path_def("core::panicking::panic_fmt") else {
                            return unsupported("core::panicking::panic_fmt", expr);
                        };
                        let abi = self.abi_for(def, Tys::UNIT, expr)?;
                        let mut values = vec![(arguments, args_ty)];
                        if abi.args.len() == 2 {
                            let location = self.location(expr)?;
                            values.push((V::Scalar(location), self.world.tys.ptr(Tys::UNIT, false)));
                        }
                        let _ = self.call_args(&abi, &values, Tys::NEVER)?;
                        if !self.dead() {
                            self.b.unreachable();
                        }
                        Ok(V::Zst)
                    }
                    2 => {
                        let abi = if let Some(inner) = self.world.ext_def_by_path("alloc::fmt::format::format_inner")
                            && self.world.ext_mono(inner, Tys::UNIT).is_some()
                            && let Ok(abi) = self.abi_for(inner, Tys::UNIT, expr)
                        {
                            abi
                        } else {
                            let def = self
                                .world
                                .path_def("alloc::fmt::format")
                                .ok_or(Error::Unsupported("alloc::fmt::format", expr))?;
                            self.abi_for(def, Tys::UNIT, expr)?
                        };
                        self.call_args(&abi, &[(arguments, args_ty)], ty)
                    }
                    3 | 4 => {
                        let (primary, fallback) = if tag == 3 {
                            ("std::io::_print", "std::io::stdio::_print")
                        } else {
                            ("std::io::_eprint", "std::io::stdio::_eprint")
                        };
                        let Some(def) = self.world.path_def(primary).or_else(|| self.world.path_def(fallback)) else {
                            return unsupported("std::io print", expr);
                        };
                        let abi = self.abi_for(def, Tys::UNIT, expr)?;
                        self.call_args(&abi, &[(arguments, args_ty)], Tys::UNIT)
                    }
                    _ => {
                        let (mut w_val, mut w_ty) = writer_val.expect("writer");
                        let mut w_inner = if self.world.tys.kind(w_ty).is_ref() {
                            self.world.tys.inner(w_ty)
                        } else {
                            return unsupported("write! receiver", expr);
                        };
                        while self.world.tys.kind(w_inner).is_ref() {
                            let ptr = self.scalar(w_val, w_ty)?;
                            w_val = self.read(Place::Mem(ptr, None), w_inner)?;
                            w_ty = w_inner;
                            w_inner = self.world.tys.inner(w_ty);
                        }
                        if self.world.tys.kind(w_inner) == K::Dyn {
                            let dyn_id = self.world.tys.a(w_inner);
                            let Some((dyn_trait, _)) = self.world.dyn_principal_trait(dyn_id) else {
                                return unsupported("dyn write! without principal trait", expr);
                            };
                            let Some(method) = self.world.trait_method(dyn_trait, "write_fmt") else {
                                return unsupported("Write::write_fmt", expr);
                            };
                            let m_args = self.world.tys.tuple(&[w_inner]);
                            return self.lower_dyn_method_call(method, m_args, &[(w_val, w_ty), (arguments, args_ty)], ty, expr);
                        }
                        if tag != 11
                            && let Some(out) = self.try_lower_fmt_write_fmt(w_val, w_ty, w_inner, arguments, args_ty, ty, expr)?
                        {
                            return Ok(out);
                        }
                        if tag == 11
                            && let Some(out) = self.try_lower_io_write_fmt(w_val, w_ty, w_inner, arguments, args_ty, ty, expr)?
                        {
                            return Ok(out);
                        }
                        let trait_path = if tag == 11 { "std::io::Write" } else { "core::fmt::Write" };
                        let Some(write_trait) = self.world.path_def(trait_path) else {
                            return unsupported(trait_path, expr);
                        };
                        let Some(method) = self.world.trait_method(write_trait, "write_fmt") else {
                            return unsupported("Write::write_fmt", expr);
                        };
                        let m_args = self.world.tys.tuple(&[w_inner]);
                        let abi = self.abi_for(method, m_args, expr)?;
                        self.call_args(&abi, &[(w_val, w_ty), (arguments, args_ty)], ty)
                    }
                }
            }
            6 => {
                let elem_ty = self.adjusted_ty(args[0]);
                let elem = self.operand(args[0])?;
                if self.dead() {
                    return Ok(V::Zst);
                }
                let mut held = Vec::new();
                let elem = self.hold_arg(elem, elem_ty, &mut held)?;
                let count = self.operand(args[1])?;
                self.release_held(&held);
                if self.dead() {
                    return Ok(V::Zst);
                }
                if let Some(inlined) = self.try_lower_vec_from_elem(elem, elem_ty, count, ty, expr)? {
                    return Ok(inlined);
                }
                let Some(def) = self.world.path_def("alloc::vec::from_elem_global") else {
                    return unsupported("alloc::vec::from_elem_global", expr);
                };
                let g_args = self.world.tys.tuple(&[elem_ty]);
                let abi = self.abi_for(def, g_args, expr)?;
                self.call_args(&abi, &[(elem, elem_ty), (count, Tys::USIZE)], ty)
            }
            10 => self.build_fmt_arguments(args[0], &args[1..], expr),
            12 => {
                let inner_ty = self.world.tys.arg(ty, 0);
                let lay = self.lay(inner_ty)?;
                let align = lay.align.max(8);
                let val_off = align as u64;
                let total = val_off + lay.size;
                let data_name = format!("__front_tls_{}_{}", self.t.def, self.module.datas.len());
                let data_id = self.module.declare_data(Data {
                    name: data_name,
                    linkage: Linkage::Local,
                    visibility: Visibility::Default,
                    mutable: true,
                    tls: true,
                    align,
                    section: None,
                    init: Some(DataInit::Zeros(total)),
                });
                let base = self.b.tls_addr(data_id);
                let off_c = self.b.iconst(Type::Ptr, val_off as u128);
                let val_ptr = self.b.binary(BinaryOp::Iadd, base, off_c);
                let flag = self.b.load(Type::I8, MemFlags::aligned(1), base, 0);
                let init_bb = self.b.create_block();
                let done_bb = self.b.create_block();
                self.b.brif(flag, done_bb, &[], init_bb, &[]);
                self.b.switch_to_block(init_bb);
                let init_ty = self.adjusted_ty(args[0]);
                let init_val = self.operand(args[0])?;
                let init_res = self.call_callable_val(init_val, init_ty, &[], inner_ty, expr)?;
                if !self.dead() {
                    self.store(Place::Mem(val_ptr, None), init_res, inner_ty)?;
                    let one = self.b.iconst(Type::I8, 1);
                    self.b.store(MemFlags::aligned(1), one, base, 0);
                    self.b.jump(done_bb, &[]);
                }
                self.b.switch_to_block(done_bb);
                Ok(V::Scalar(val_ptr))
            }
            13 => self.lower_asm(expr, args),
            14 => {
                let p_ty = self.adjusted_ty(args[0]);
                let p_val = self.operand(args[0])?;
                let l_ty = self.adjusted_ty(args[1]);
                let l_val = self.operand(args[1])?;
                if self.dead() {
                    return Ok(V::Zst);
                }
                let ptr = self.scalar(p_val, p_ty)?;
                let len = self.scalar(l_val, l_ty)?;
                if !self.world.exported && !self.has_sysroot_nrx() {
                    let write_fn = self.ctx.get_or_declare_func(
                        self.module,
                        "__nanorust_write_stdout",
                        Signature::new(&[Type::Ptr, Type::I64], &[Type::I64]),
                        Linkage::Import,
                        Visibility::Default,
                    );
                    let res = self.b.call(write_fn, &[ptr, len], &[Type::I64])[0];
                    Ok(V::Scalar(res))
                } else {
                    let write_fn = self.ctx.get_or_declare_func(
                        self.module,
                        "write",
                        Signature::new(&[Type::I32, Type::Ptr, Type::I64], &[Type::I64]),
                        Linkage::Import,
                        Visibility::Default,
                    );
                    let fd = self.b.iconst(Type::I32, 2);
                    let res = self.b.call(write_fn, &[fd, ptr, len], &[Type::I64])[0];
                    Ok(V::Scalar(res))
                }
            }
            15 => {
                if !self.world.exported && !self.has_sysroot_nrx() {
                    let sym = format!("__nanorust_{}", "panic_abort");
                    let abort_fn =
                        self.ctx
                            .get_or_declare_func(self.module, &sym, Signature::new(&[], &[]), Linkage::Import, Visibility::Default);
                    self.b.call(abort_fn, &[], &[]);
                    self.b.unreachable();
                } else {
                    self.b.trap();
                }
                Ok(V::Zst)
            }
            _ => unsupported("unknown builtin macro", expr),
        }
    }

    fn lower_asm(&mut self, expr: u32, args: &[u32]) -> R<V> {
        if args.len() < 2 {
            return unsupported("__nr_asm args", expr);
        }
        let tpl = unescape_bytes(self.src.text(self.src.lo(args[0])))
            .and_then(|b| String::from_utf8(b).ok())
            .ok_or(Error::Unsupported("asm template", args[0]))?;
        let opts = unescape_bytes(self.src.text(self.src.lo(args[1])))
            .and_then(|b| String::from_utf8(b).ok())
            .ok_or(Error::Unsupported("asm options", args[1]))?;
        let mut att_syntax = false;
        let mut noreturn = false;
        let mut raw_tpl = false;
        for opt in opts.split(',') {
            match opt.trim() {
                "att_syntax" => att_syntax = true,
                "noreturn" => noreturn = true,
                "raw" => raw_tpl = true,
                _ => {}
            }
        }
        let mut specs: Vec<nanorust_asm::Operand> = Vec::new();
        let mut names: Vec<String> = Vec::new();
        let mut inputs: Vec<(usize, V, Ty)> = Vec::new();
        let mut outputs: Vec<(usize, Place, Ty)> = Vec::new();
        let mut i = 2usize;
        while i < args.len() {
            let desc = unescape_bytes(self.src.text(self.src.lo(args[i])))
                .and_then(|b| String::from_utf8(b).ok())
                .ok_or(Error::Unsupported("asm operand descriptor", args[i]))?;
            let mut parts = desc.splitn(3, ':');
            let kind = parts.next().unwrap_or("");
            let reg = parts.next().unwrap_or("");
            let op_name = parts.next().unwrap_or("").to_string();
            i += 1;
            let op_idx = specs.len();
            names.push(op_name);
            match kind {
                "in" => {
                    let constraint = asm_constraint(reg, expr)?;
                    let in_node = args[i];
                    i += 1;
                    let adj_ty = self.adjusted_ty(in_node);
                    let in_ty = self.coerced_ty(in_node, adj_ty);
                    let val = self.operand(in_node)?;
                    if self.dead() {
                        return Ok(V::Zst);
                    }
                    inputs.push((op_idx, val, in_ty));
                    specs.push(nanorust_asm::Operand {
                        constraint,
                        input: true,
                        output: false,
                        late: false,
                        clobber_only: false,
                        constant: None,
                        symbol: None,
                    });
                }
                "out" | "lateout" => {
                    let constraint = asm_constraint(reg, expr)?;
                    let out_node = args[i];
                    i += 1;
                    let out_ty = self.adjusted_ty(out_node);
                    let place = self.place(out_node)?;
                    if self.dead() {
                        return Ok(V::Zst);
                    }
                    outputs.push((op_idx, place, out_ty));
                    specs.push(nanorust_asm::Operand {
                        constraint,
                        input: false,
                        output: true,
                        late: kind == "lateout",
                        clobber_only: false,
                        constant: None,
                        symbol: None,
                    });
                }
                "out_wild" | "lateout_wild" => {
                    let constraint = asm_constraint(reg, expr)?;
                    specs.push(nanorust_asm::Operand {
                        constraint,
                        input: false,
                        output: true,
                        late: kind == "lateout_wild",
                        clobber_only: true,
                        constant: None,
                        symbol: None,
                    });
                }
                "inout_split" | "inlateout_split" => {
                    let constraint = asm_constraint(reg, expr)?;
                    let in_node = args[i];
                    let out_node = args[i + 1];
                    i += 2;
                    let adj_ty = self.adjusted_ty(in_node);
                    let in_ty = self.coerced_ty(in_node, adj_ty);
                    let val = self.operand(in_node)?;
                    if self.dead() {
                        return Ok(V::Zst);
                    }
                    let out_ty = self.adjusted_ty(out_node);
                    let place = self.place(out_node)?;
                    if self.dead() {
                        return Ok(V::Zst);
                    }
                    inputs.push((op_idx, val, in_ty));
                    outputs.push((op_idx, place, out_ty));
                    specs.push(nanorust_asm::Operand {
                        constraint,
                        input: true,
                        output: true,
                        late: kind == "inlateout_split",
                        clobber_only: false,
                        constant: None,
                        symbol: None,
                    });
                }
                "inout_wild" | "inlateout_wild" => {
                    let constraint = asm_constraint(reg, expr)?;
                    let in_node = args[i];
                    i += 1;
                    let adj_ty = self.adjusted_ty(in_node);
                    let in_ty = self.coerced_ty(in_node, adj_ty);
                    let val = self.operand(in_node)?;
                    if self.dead() {
                        return Ok(V::Zst);
                    }
                    inputs.push((op_idx, val, in_ty));
                    specs.push(nanorust_asm::Operand {
                        constraint,
                        input: true,
                        output: true,
                        late: kind == "inlateout_wild",
                        clobber_only: true,
                        constant: None,
                        symbol: None,
                    });
                }
                "inout_same" | "inlateout_same" => {
                    let constraint = asm_constraint(reg, expr)?;
                    let place_node = args[i];
                    i += 1;
                    let place_ty = self.adjusted_ty(place_node);
                    let place = self.place(place_node)?;
                    if self.dead() {
                        return Ok(V::Zst);
                    }
                    let val = self.read(place, place_ty)?;
                    inputs.push((op_idx, val, place_ty));
                    outputs.push((op_idx, place, place_ty));
                    specs.push(nanorust_asm::Operand {
                        constraint,
                        input: true,
                        output: true,
                        late: kind == "inlateout_same",
                        clobber_only: false,
                        constant: None,
                        symbol: None,
                    });
                }
                "const" => {
                    let cnode = args[i];
                    i += 1;
                    let cval = if self.src.kind(cnode) == N::ExprLit {
                        parse_int(self.src.text(self.src.lo(cnode))).map(|v| v as i128)
                    } else if let Res::Def(d) = self.t.res(cnode) {
                        match self.world.const_values.get(&d) {
                            Some(ConstVal::Int(v)) => Some(*v as i128),
                            _ => None,
                        }
                    } else {
                        None
                    };
                    let Some(cval) = cval else {
                        return unsupported("asm const operand", cnode);
                    };
                    specs.push(nanorust_asm::Operand {
                        constraint: nanorust_asm::Constraint::Class(nanorust_asm::Class::Reg),
                        input: false,
                        output: false,
                        late: false,
                        clobber_only: false,
                        constant: Some(cval),
                        symbol: None,
                    });
                }
                "sym" => {
                    let snode = args[i];
                    i += 1;
                    let Res::Def(d) = self.t.res(snode) else {
                        return unsupported("asm sym operand", snode);
                    };
                    let sym = self
                        .world
                        .extern_symbols
                        .get(&d)
                        .cloned()
                        .unwrap_or_else(|| cold_fn_symbol(&self.ctx.crate_name, self.world, d, &[]));
                    specs.push(nanorust_asm::Operand {
                        constraint: nanorust_asm::Constraint::Class(nanorust_asm::Class::Reg),
                        input: false,
                        output: false,
                        late: false,
                        clobber_only: false,
                        constant: None,
                        symbol: Some(sym),
                    });
                }
                _ => return unsupported("asm operand kind", expr),
            }
        }
        let pieces = if raw_tpl {
            vec![nanorust_asm::Piece::Text(tpl)]
        } else {
            parse_asm_template(&tpl, &names, specs.len(), expr)?
        };
        let block = nanorust_asm::Block {
            pieces,
            operands: specs,
            att_syntax,
            noreturn,
        };
        let helper = if cfg!(target_arch = "aarch64") {
            nanorust_asm::aarch64::assemble_helper(&block)
        } else {
            nanorust_asm::assemble_helper(&block)
        }
        .map_err(|_| Error::Unsupported("inline assembly encoding", expr))?;
        let mut h: u64 = 0xcbf29ce484222325;
        for &b in self.ctx.crate_name.as_bytes() {
            h ^= b as u64;
            h = h.wrapping_mul(0x100000001b3);
        }
        for &b in &helper.code {
            h ^= b as u64;
            h = h.wrapping_mul(0x100000001b3);
        }
        for r in &helper.relocs {
            h ^= r.offset as u64;
            h = h.wrapping_mul(0x100000001b3);
            for &b in r.symbol.as_bytes() {
                h ^= b as u64;
                h = h.wrapping_mul(0x100000001b3);
            }
        }
        let name = format!("__nr_asm_{h:016x}");
        let sig = Signature::new(&[Type::Ptr, Type::Ptr], &[]);
        let func = self
            .ctx
            .get_or_declare_func(self.module, &name, sig, Linkage::Import, Visibility::Default);
        let relocs = helper
            .relocs
            .into_iter()
            .map(|r| nanorust_backend::PrecompiledReloc {
                offset: r.offset as u64,
                symbol: r.symbol,
                addend: r.addend,
                kind: asm_reloc_kind(r.kind),
            })
            .collect();
        self.ctx.precompiled.entry(name).or_insert(nanorust_backend::Precompiled {
            code: helper.code,
            relocs,
            linkage: Linkage::Local,
            visibility: Visibility::Default,
            symbols: Vec::new(),
        });
        let used = block
            .operands
            .iter()
            .enumerate()
            .filter(|(_, o)| o.input || (o.output && !o.clobber_only))
            .map(|(idx, _)| idx + 1)
            .max()
            .unwrap_or(1);
        let buf_size = (used * nanorust_asm::SLOT_BYTES) as u64;
        let in_buf = self.slot(buf_size, 16)?;
        let out_buf = self.slot(buf_size, 16)?;
        for (idx, val, ty) in inputs {
            let off = (idx * nanorust_asm::SLOT_BYTES) as i32;
            let lay = self.lay(ty)?;
            match lay.repr {
                Repr::Scalar(scalar) => {
                    let sv = self.scalar(val, ty)?;
                    let vt = self.b.body.value_type(sv);
                    if vt.is_float() {
                        let zero = self.b.iconst(Type::I64, 0);
                        self.b.store(MemFlags::aligned(8), zero, in_buf, off);
                        self.b.store(MemFlags::aligned(8), zero, in_buf, off + 8);
                        self.b.store(MemFlags::aligned(8), sv, in_buf, off);
                    } else {
                        let wide = if vt == Type::I64 {
                            sv
                        } else if vt == Type::Ptr {
                            self.b.cast(CastOp::Bitcast, Type::I64, sv)
                        } else if scalar.signed {
                            self.b.cast(CastOp::Sext, Type::I64, sv)
                        } else {
                            self.b.cast(CastOp::Zext, Type::I64, sv)
                        };
                        self.b.store(MemFlags::aligned(8), wide, in_buf, off);
                    }
                }
                _ => {
                    let place = self.spill(val, ty)?;
                    let src_ptr = self.place_addr(place, ty, expr)?;
                    let off_v = self.b.iconst(Type::Ptr, off as u128);
                    let dst_ptr = self.b.binary(BinaryOp::Iadd, in_buf, off_v);
                    let sz = self.b.iconst(Type::Ptr, lay.size as u128);
                    self.b.memcpy(dst_ptr, src_ptr, sz);
                }
            }
        }
        self.b.call(func, &[in_buf, out_buf], &[]);
        if noreturn {
            self.b.unreachable();
            return Ok(V::Zst);
        }
        for (idx, place, ty) in outputs {
            let off = (idx * nanorust_asm::SLOT_BYTES) as i32;
            let lay = self.lay(ty)?;
            match lay.repr {
                Repr::Scalar(scalar) => {
                    let target_ty = ir_scalar(scalar);
                    let out_v = if target_ty.is_float() {
                        self.b.load(target_ty, MemFlags::aligned(8), out_buf, off)
                    } else {
                        let wide = self.b.load(Type::I64, MemFlags::aligned(8), out_buf, off);
                        if target_ty == Type::I64 {
                            wide
                        } else if target_ty == Type::Ptr {
                            self.b.cast(CastOp::Bitcast, Type::Ptr, wide)
                        } else {
                            self.b.cast(CastOp::Trunc, target_ty, wide)
                        }
                    };
                    self.store(place, V::Scalar(out_v), ty)?;
                }
                _ => {
                    let dst_ptr = self.place_addr(place, ty, expr)?;
                    let off_v = self.b.iconst(Type::Ptr, off as u128);
                    let src_ptr = self.b.binary(BinaryOp::Iadd, out_buf, off_v);
                    let sz = self.b.iconst(Type::Ptr, lay.size as u128);
                    self.b.memcpy(dst_ptr, src_ptr, sz);
                }
            }
        }
        Ok(V::Zst)
    }

    fn build_fmt_arguments(&mut self, tpl_node: u32, fmt_args: &[u32], expr: u32) -> R<V> {
        let token = self.src.lo(tpl_node);
        let Some(tpl_bytes) = unescape_bytes(self.src.text(token)) else {
            return unsupported("format template", tpl_node);
        };
        let Ok(tpl_str) = String::from_utf8(tpl_bytes) else {
            return unsupported("format template utf8", tpl_node);
        };
        let Some(pieces) = nanorust_syntax::builtin::parse_template(&tpl_str) else {
            return unsupported("format template parse", tpl_node);
        };
        let mut bytecode: Vec<u8> = Vec::new();
        let mut specs: Vec<String> = Vec::new();
        for piece in pieces {
            match piece {
                nanorust_syntax::builtin::Piece::Literal(text) => {
                    let mut rem = text.as_bytes();
                    while !rem.is_empty() {
                        let chunk = rem.len().min(127);
                        bytecode.push(chunk as u8);
                        bytecode.extend_from_slice(&rem[..chunk]);
                        rem = &rem[chunk..];
                    }
                }
                nanorust_syntax::builtin::Piece::Argument(_, spec) => {
                    let fill_bits = spec.fill.unwrap_or(' ') as u32;
                    let align_bits: u32 = match spec.align {
                        Some('<') => 0 << 29,
                        Some('>') => 1 << 29,
                        Some('^') => 2 << 29,
                        _ => 3 << 29,
                    };
                    let mut flags: u32 = fill_bits | align_bits;
                    if spec.sign == Some('+') {
                        flags |= 1 << 21;
                    } else if spec.sign == Some('-') {
                        flags |= 1 << 22;
                    }
                    if spec.alternate {
                        flags |= 1 << 23;
                    }
                    if spec.zero {
                        flags |= 1 << 24;
                    }
                    if spec.ty == "x?" {
                        flags |= 1 << 25;
                    } else if spec.ty == "X?" {
                        flags |= 1 << 26;
                    }
                    let (width_val, width_indirect): (Option<u16>, bool) = match &spec.width {
                        nanorust_syntax::builtin::Count::Is(s) => (s.parse::<u16>().ok(), false),
                        nanorust_syntax::builtin::Count::Param(nanorust_syntax::builtin::ArgRef::Index(idx)) => {
                            (u16::try_from(*idx).ok(), true)
                        }
                        _ => (None, false),
                    };
                    let (prec_val, prec_indirect): (Option<u16>, bool) = match &spec.precision {
                        nanorust_syntax::builtin::Count::Is(s) => (s.parse::<u16>().ok(), false),
                        nanorust_syntax::builtin::Count::Param(nanorust_syntax::builtin::ArgRef::Index(idx)) => {
                            (u16::try_from(*idx).ok(), true)
                        }
                        _ => (None, false),
                    };
                    if width_val.is_some() {
                        flags |= 1 << 27;
                    }
                    if prec_val.is_some() {
                        flags |= 1 << 28;
                    }
                    let default_flags: u32 = (' ' as u32) | (3 << 29);
                    let mut hdr: u8 = 0xc0;
                    if flags != default_flags {
                        hdr |= 1 << 0;
                    }
                    if width_val.is_some() {
                        hdr |= 1 << 1;
                    }
                    if prec_val.is_some() {
                        hdr |= 1 << 2;
                    }
                    if width_indirect {
                        hdr |= 1 << 4;
                    }
                    if prec_indirect {
                        hdr |= 1 << 5;
                    }
                    bytecode.push(hdr);
                    if flags != default_flags {
                        bytecode.extend_from_slice(&flags.to_le_bytes());
                    }
                    if let Some(w) = width_val {
                        bytecode.extend_from_slice(&w.to_le_bytes());
                    }
                    if let Some(p) = prec_val {
                        bytecode.extend_from_slice(&p.to_le_bytes());
                    }
                    specs.push(spec.ty);
                }
            }
        }
        bytecode.push(0x00);
        if fmt_args.len() < specs.len() {
            return unsupported("format arg count mismatch", expr);
        }
        let tpl_data = self.data_aligned(bytecode, 8);
        let tpl_ptr = self.b.data_addr(tpl_data, 0);
        if fmt_args.is_empty() {
            return Ok(V::Pair(tpl_ptr, tpl_ptr));
        }
        let mut evals: Vec<(Value, Value)> = Vec::with_capacity(fmt_args.len());
        for (&arg_node, spec_ty) in fmt_args[..specs.len()].iter().zip(specs.iter()) {
            let arg_ty = self.adjusted_ty(arg_node);
            if !self.world.tys.kind(arg_ty).is_ref() {
                return unsupported("format argument reference", arg_node);
            }
            let trait_path = match spec_ty.as_str() {
                "" => "core::fmt::Display",
                "?" | "x?" | "X?" => "core::fmt::Debug",
                "x" => "core::fmt::LowerHex",
                "X" => "core::fmt::UpperHex",
                "b" => "core::fmt::Binary",
                "o" => "core::fmt::Octal",
                "p" => "core::fmt::Pointer",
                "e" => "core::fmt::LowerExp",
                "E" => "core::fmt::UpperExp",
                _ => return unsupported("format spec", arg_node),
            };
            let mut cur_ty = arg_ty;
            let mut cur_inner = self.world.tys.inner(cur_ty);
            let mut cur_val = self.operand(arg_node)?;
            if self.dead() {
                return Ok(V::Zst);
            }
            if trait_path != "core::fmt::Pointer" {
                while self.world.tys.kind(cur_inner).is_ref() {
                    let p = self.scalar(cur_val, cur_ty)?;
                    cur_val = self.read(Place::Mem(p, None), cur_inner)?;
                    cur_ty = cur_inner;
                    cur_inner = self.world.tys.inner(cur_ty);
                }
            }
            let ptr = match cur_val {
                V::Scalar(p) => p,
                V::Pair(_, _) | V::Mem(_) | V::Zst => {
                    let place = self.spill(cur_val, cur_ty)?;
                    self.place_addr(place, cur_ty, arg_node)?
                }
            };
            let Some(trait_def) = self.world.path_def(trait_path) else {
                return unsupported("format trait", arg_node);
            };
            let Some(fmt_method) = self.world.trait_method(trait_def, "fmt") else {
                return unsupported("format trait fmt", arg_node);
            };
            let fn_ptr = if matches!(trait_path, "core::fmt::Display" | "core::fmt::Debug")
                && cur_inner == Tys::STR
                && matches!(cur_val, V::Pair(_, _))
                && let Some(fp) = self.fmt_str_ref_thunk(fmt_method, trait_def, arg_node)?
            {
                fp
            } else if matches!(trait_path, "core::fmt::Display" | "core::fmt::Debug")
                && self.world.tys.kind(cur_inner) == K::Adt
                && self.world.prelude_def("String", true) == Some(self.world.tys.a(cur_inner))
                && let Some(fp) = self.fmt_string_thunk(cur_inner, fmt_method, trait_def, arg_node)?
            {
                fp
            } else if matches!(trait_path, "core::fmt::Display" | "core::fmt::Debug")
                && self.world.tys.kind(cur_inner) == K::Adt
                && self.world.path_small(self.world.tys.a(cur_inner)) == "alloc::borrow::Cow"
                && let Some(fp) = self.fmt_cow_str_thunk(cur_inner, fmt_method, trait_def, arg_node)?
            {
                fp
            } else if matches!(trait_path, "core::fmt::Display" | "core::fmt::Debug")
                && self.world.tys.kind(cur_inner) == K::Adt
                && self.world.lang_def("owned_box") == Some(self.world.tys.a(cur_inner))
                && self.world.tys.args_of(cur_inner).first().copied() == Some(Tys::STR)
                && let Some(fp) = self.fmt_str_ref_thunk(fmt_method, trait_def, arg_node)?
            {
                fp
            } else if matches!(trait_path, "core::fmt::Display" | "core::fmt::Debug")
                && !matches!(cur_val, V::Pair(_, _))
                && let Some(fp) = self.fmt_box_dyn_error_thunk(cur_inner, trait_path == "core::fmt::Debug", arg_node)?
            {
                fp
            } else if trait_path == "core::fmt::Debug"
                && let Some(fp) = self.fmt_debug_thunk(if matches!(cur_val, V::Pair(_, _)) { cur_ty } else { cur_inner }, arg_node)?
            {
                fp
            } else {
                let fmt_self = if matches!(cur_val, V::Pair(_, _)) { cur_ty } else { cur_inner };
                let m_args = self.world.tys.tuple(&[fmt_self]);
                let abi = self.abi_for(fmt_method, m_args, arg_node)?;
                self.b.func_addr(abi.func)
            };
            evals.push((ptr, fn_ptr));
        }
        for &arg_node in &fmt_args[specs.len()..] {
            let arg_ty = self.adjusted_ty(arg_node);
            let val = self.operand(arg_node)?;
            if self.dead() {
                return Ok(V::Zst);
            }
            let mut cur_ty = arg_ty;
            let mut cur_val = val;
            while self.world.tys.kind(cur_ty).is_ref() {
                let inner_ty = self.world.tys.inner(cur_ty);
                let ptr = self.scalar(cur_val, cur_ty)?;
                cur_val = self.read(Place::Mem(ptr, None), inner_ty)?;
                cur_ty = inner_ty;
            }
            let raw = self.scalar(cur_val, cur_ty)?;
            let rty = self.b.body.value_type(raw);
            let count_u64 = if rty == Type::I64 {
                raw
            } else if rty == Type::Ptr {
                self.b.cast(CastOp::Bitcast, Type::I64, raw)
            } else {
                self.b.cast(CastOp::Zext, Type::I64, raw)
            };
            let mask = self.b.iconst(Type::I64, 0xffff);
            let clamped = self.b.binary(BinaryOp::Band, count_u64, mask);
            let zero = self.b.iconst(Type::I64, 0);
            evals.push((zero, clamped));
        }
        let args_slot = self.slot((evals.len() * 16) as u64, 8)?;
        for (i, (w0, w1)) in evals.into_iter().enumerate() {
            let off = (i * 16) as i32;
            self.b.store(MemFlags::aligned(8), w0, args_slot, off);
            self.b.store(MemFlags::aligned(8), w1, args_slot, off + 8);
        }
        Ok(V::Pair(tpl_ptr, args_slot))
    }

    fn data_aligned(&mut self, bytes: Vec<u8>, align: u32) -> nanorust_ir::DataId {
        if align <= 1 {
            return self.data(bytes);
        }
        let name = format!("__front_fmt_{}", self.ctx.datas.len() + self.module.datas.len());
        self.module.declare_data(Data {
            name,
            linkage: Linkage::Local,
            visibility: Visibility::Default,
            mutable: false,
            tls: false,
            align,
            section: None,
            init: Some(DataInit::Bytes { bytes, relocs: Vec::new() }),
        })
    }

    fn coerced_ty(&mut self, expr: u32, ty: Ty) -> Ty {
        match self.t.adj(expr).coerce {
            Coerce::Unsize => {
                let pointee = self.world.tys.inner(ty);
                let elem = self.world.tys.inner(pointee);
                let slice = self.world.tys.slice(elem);
                let mutable = self.world.tys.kind(ty) == K::RefMut;
                self.world.tys.reference(slice, mutable)
            }
            Coerce::UnsizeDyn(target) => self.sub(target),
            _ => ty,
        }
    }

    fn vtable_supertraits(&mut self, trait_def: u32, self_ty: Ty, trait_args: &[Ty]) -> Vec<(u32, Vec<Ty>)> {
        let auto_defs = [
            self.world.lang_def("send"),
            self.world.lang_def("sync"),
            self.world.lang_def("unpin"),
            self.world.lang_def("freeze"),
            self.world.lang_def("sized"),
            self.world.lang_def("copy"),
        ];
        let mut base_prefix = Vec::with_capacity(trait_args.len() + 1);
        base_prefix.push(self_ty);
        base_prefix.extend_from_slice(trait_args);
        let mut out: Vec<(u32, Vec<Ty>)> = Vec::new();
        let mut queue: std::collections::VecDeque<(u32, Vec<Ty>)> = std::collections::VecDeque::new();
        queue.push_back((trait_def, base_prefix));
        let mut visited: Vec<u32> = vec![trait_def];
        while let Some((cur_t, cur_p)) = queue.pop_front() {
            if visited.len() > 32 {
                break;
            }
            for (st, sp) in self.world.supertraits(cur_t, &cur_p) {
                if auto_defs.contains(&Some(st)) || visited.contains(&st) {
                    continue;
                }
                let sp_path = self.world.path_small(st);
                if matches!(
                    sp_path.as_str(),
                    "core::marker::Send"
                        | "core::marker::Sync"
                        | "core::marker::Unpin"
                        | "core::marker::Sized"
                        | "core::marker::Copy"
                        | "core::panic::unwind_safe::UnwindSafe"
                        | "core::panic::unwind_safe::RefUnwindSafe"
                ) {
                    continue;
                }
                visited.push(st);
                let sargs = if sp.len() > 1 { sp[1..].to_vec() } else { Vec::new() };
                out.push((st, sargs));
                queue.push_back((st, sp));
            }
        }
        out
    }

    fn dyn_vtable_has_method(&mut self, dyn_id: u32, method_def: u32) -> bool {
        let Some((td, targs)) = self.world.dyn_principal_trait(dyn_id) else {
            return false;
        };
        if self.world.trait_vtable_methods(td).contains(&method_def) {
            return true;
        }
        let sups = self.vtable_supertraits(td, Tys::UNIT, &targs);
        for (st, _) in sups {
            if self.world.trait_vtable_methods(st).contains(&method_def) {
                return true;
            }
        }
        false
    }

    fn ensure_vtable(&mut self, concrete_ty: Ty, dyn_id: u32, node: u32) -> R<nanorust_ir::DataId> {
        let key = (concrete_ty, dyn_id);
        if let Some(&id) = self.ctx.vtables.get(&key) {
            return Ok(id);
        }
        let lay = self.lay(concrete_ty)?;
        let (total_bytes, mut relocs) = if let Some((ck, inputs, output)) = self.world.dyn_fn_sig(dyn_id)
            && matches!(self.world.tys.kind(concrete_ty), K::Closure | K::FnDef)
        {
            let (abi, has_env) = if self.world.tys.kind(concrete_ty) == K::Closure {
                let id = self.world.tys.a(concrete_ty);
                let cargs = self.world.tys.args_small(concrete_ty);
                let abi = self.ensure_closure_fn(id, &cargs, node)?;
                let has_env = !self.world.closures[id as usize].captures.is_empty();
                (abi, has_env)
            } else {
                let fdef = self.world.tys.a(concrete_ty);
                let fargs = self.world.tys.args_small(concrete_ty);
                let args_tuple = self.world.tys.tuple(&fargs);
                let abi = self.abi_for(fdef, args_tuple, node)?;
                (abi, false)
            };
            let target_func = if has_env {
                abi.func
            } else {
                let mut thunk_parts = vec![self.world.tys.ptr(Tys::UNIT, false)];
                thunk_parts.extend_from_slice(&inputs);
                thunk_parts.push(output);
                let thunk_fn = self.world.tys.fn_ptr(&thunk_parts, 0);
                let (tsig, _, _) = fn_abi(self.world, thunk_fn)?;
                let thunk_name = format!(
                    "__front_dyn_fn_thunk_{:016x}_{:016x}",
                    self.stable_ty_hash(concrete_ty),
                    self.stable_dyn_hash(dyn_id)
                );
                let thunk_id = self
                    .ctx
                    .get_or_declare_func(self.module, &thunk_name, tsig.clone(), Linkage::Local, Visibility::Default);
                if self.module.func(thunk_id).body.is_none() {
                    let mut tb = FunctionBuilder::new(&tsig);
                    let entry = tb.entry_block();
                    let params: Vec<Value> = tb.block_params(entry).to_vec();
                    let sret_count = usize::from(abi.ret == Pass::Indirect);
                    let mut fwd = Vec::with_capacity(params.len().saturating_sub(1));
                    for (i, &p) in params.iter().enumerate() {
                        if i == sret_count {
                            continue;
                        }
                        fwd.push(p);
                    }
                    let call_res = tb.call(abi.func, &fwd, &tsig.return_types()).to_vec();
                    tb.ret(&call_res);
                    if self.module.funcs[thunk_id.index()].linkage == Linkage::Import {
                        self.module.funcs[thunk_id.index()].linkage = Linkage::Local;
                    }
                    self.module.funcs[thunk_id.index()].body = Some(tb.finish());
                }
                thunk_id
            };
            let slot = match ck {
                crate::world::ClosureKind::FnOnce | crate::world::ClosureKind::Async => 0usize,
                crate::world::ClosureKind::FnMut => 1usize,
                crate::world::ClosureKind::Fn => 2usize,
            };
            let relocs = vec![Reloc {
                offset: ((3 + slot) * 8) as u32,
                target: SymbolRef::Func(target_func),
                addend: 0,
            }];
            ((3 + 3) * 8, relocs)
        } else {
            let Some((trait_def, trait_args)) = self.world.dyn_principal_trait(dyn_id) else {
                return unsupported("dyn trait vtable without principal trait", node);
            };
            let methods = self.world.trait_vtable_methods(trait_def);
            let mut relocs = Vec::new();
            for (slot, method_def) in methods.iter().enumerate() {
                let mut margs = vec![concrete_ty];
                margs.extend(trait_args.iter().copied());
                let raw_sig = if self.world.ext.def_src.contains_key(method_def) {
                    self.world.ext_def_ty(*method_def)
                } else {
                    self.world.def_ty[*method_def as usize]
                };
                if !raw_sig.is_none() && raw_sig != Tys::ERROR {
                    let subst_sig = self.world.subst_ty(raw_sig, &margs);
                    if self.world.tys.has_param(subst_sig) {
                        continue;
                    }
                }
                if (self.world.path_eq(*method_def, "core::future::future::Future::poll")
                    || self.world.path_eq(*method_def, "core::future::Future::poll"))
                    && self.is_local_async_future(concrete_ty)
                {
                    let poll_abi = self.ensure_async_poll_abi(concrete_ty, node)?;
                    relocs.push(Reloc {
                        offset: ((3 + slot) * 8) as u32,
                        target: SymbolRef::Func(poll_abi.func),
                        addend: 0,
                    });
                    continue;
                }
                if self.world.path_eq(*method_def, "core::any::Any::type_id") {
                    let tid_fn = self.ensure_any_type_id_fn(concrete_ty);
                    relocs.push(Reloc {
                        offset: ((3 + slot) * 8) as u32,
                        target: SymbolRef::Func(tid_fn),
                        addend: 0,
                    });
                    continue;
                }
                if self.world.path_eq(*method_def, "core::fmt::Debug::fmt") {
                    let need_thunk = match self.world.resolve_trait_call(*method_def, &[concrete_ty]) {
                        Some((impl_fn, rlist)) => {
                            let rargs = self.world.tys.tuple(&rlist);
                            self.world.ext.def_src.contains_key(&impl_fn) && self.world.ext_mono(impl_fn, rargs).is_none()
                        }
                        None => true,
                    };
                    if need_thunk && let Some(tid) = self.fmt_debug_thunk_fn(concrete_ty, node)? {
                        relocs.push(Reloc {
                            offset: ((3 + slot) * 8) as u32,
                            target: SymbolRef::Func(tid),
                            addend: 0,
                        });
                        continue;
                    }
                }
                if self.world.tys.kind(concrete_ty) == K::Adt
                    && self.world.path_small(self.world.tys.a(concrete_ty)) == "alloc::io::buffered::bufwriter::BufWriter"
                    && matches!(
                        self.world.path_small(trait_def).as_str(),
                        "std::io::Write" | "core::io::write::Write"
                    )
                    && let Some((inner_off, inner_ty)) = self.field_offset_by_name(concrete_ty, "inner")?
                {
                    let mname = self.world.name(*method_def).to_string();
                    if mname == "by_ref" {
                        let by_ref_sig = Signature::new(&[Type::Ptr], &[Type::Ptr]);
                        let by_ref_name = format!("__front_bw_by_ref_{:016x}", self.stable_ty_hash(concrete_ty));
                        let by_ref_id = self.ctx.get_or_declare_func(
                            self.module,
                            &by_ref_name,
                            by_ref_sig.clone(),
                            Linkage::Local,
                            Visibility::Default,
                        );
                        if self.module.func(by_ref_id).body.is_none() {
                            let mut tb = FunctionBuilder::new(&by_ref_sig);
                            let e = tb.entry_block();
                            let p = tb.block_params(e)[0];
                            tb.ret(&[p]);
                            if self.module.funcs[by_ref_id.index()].linkage == Linkage::Import {
                                self.module.funcs[by_ref_id.index()].linkage = Linkage::Local;
                            }
                            self.module.funcs[by_ref_id.index()].body = Some(tb.finish());
                        }
                        relocs.push(Reloc {
                            offset: ((3 + slot) * 8) as u32,
                            target: SymbolRef::Func(by_ref_id),
                            addend: 0,
                        });
                        continue;
                    }
                    let inner_margs = self.world.tys.tuple(&[inner_ty]);
                    if let Some((impl_fn, rlist)) = self.world.resolve_trait_call(*method_def, &[inner_ty]) {
                        let rargs = self.world.tys.tuple(&rlist);
                        if self.world.ext_mono(impl_fn, rargs).is_some() {
                            let inner_abi = self.abi_for(impl_fn, rargs, node)?;
                            let inner_h = Self::stable_str_hash(&self.module.funcs[inner_abi.func.index()].name);
                            let thunk_name = format!("__front_bw_{}_{:016x}_{:016x}", mname, self.stable_ty_hash(concrete_ty), inner_h);
                            let thunk_id = self.ctx.get_or_declare_func(
                                self.module,
                                &thunk_name,
                                inner_abi.sig.clone(),
                                Linkage::Local,
                                Visibility::Default,
                            );
                            if self.module.func(thunk_id).body.is_none() {
                                let mut tb = FunctionBuilder::new(&inner_abi.sig);
                                let e = tb.entry_block();
                                let mut call_args: Vec<Value> = tb.block_params(e).to_vec();
                                let self_idx = if inner_abi.ret == Pass::Indirect { 1 } else { 0 };
                                if self_idx < call_args.len() && inner_off != 0 {
                                    let off_v = tb.iconst(Type::Ptr, inner_off as u128);
                                    call_args[self_idx] = tb.binary(BinaryOp::Iadd, call_args[self_idx], off_v);
                                }
                                let ret_types: Vec<Type> = inner_abi.sig.returns.iter().map(|r| r.ty).collect();
                                let res = tb.call(inner_abi.func, &call_args, &ret_types);
                                tb.ret(&res);
                                if self.module.funcs[thunk_id.index()].linkage == Linkage::Import {
                                    self.module.funcs[thunk_id.index()].linkage = Linkage::Local;
                                }
                                self.module.funcs[thunk_id.index()].body = Some(tb.finish());
                            }
                            relocs.push(Reloc {
                                offset: ((3 + slot) * 8) as u32,
                                target: SymbolRef::Func(thunk_id),
                                addend: 0,
                            });
                            continue;
                        }
                    }
                    let m_raw_sig = self.world.ext_def_ty(*method_def);
                    if !m_raw_sig.is_none() && m_raw_sig != Tys::ERROR {
                        let m_sub = self.world.subst_ty(m_raw_sig, &[concrete_ty]);
                        let m_norm = self.world.normalize_deep(m_sub);
                        if !self.world.tys.has_param(m_norm)
                            && let Ok((msig, _, mret_pass)) = fn_abi(self.world, m_norm)
                            && matches!(
                                mname.as_str(),
                                "flush" | "is_write_vectored" | "write_all" | "write_all_vectored" | "write_fmt"
                            )
                        {
                            let thunk_name = format!("__front_bw_synth_{}_{:016x}", mname, self.stable_ty_hash(concrete_ty));
                            let thunk_id =
                                self.ctx
                                    .get_or_declare_func(self.module, &thunk_name, msig.clone(), Linkage::Local, Visibility::Default);
                            if self.module.func(thunk_id).body.is_none() {
                                let saved_b = std::mem::replace(&mut self.b, FunctionBuilder::new(&msig));

                                let saved_async = self.async_cx.take();
                                let saved_chain = std::mem::take(&mut self.chain_cache);
                                let saved_scopes = std::mem::take(&mut self.scopes);
                                let saved_temps = std::mem::take(&mut self.temps);
                                let saved_no_temps = self.no_temps;
                                self.no_temps = 1;
                                let e = self.b.entry_block();
                                let params: Vec<Value> = self.b.block_params(e).to_vec();
                                let m_ret_ty = *self.world.tys.args_of(m_norm).last().unwrap_or(&Tys::UNIT);
                                let built_ok = match mname.as_str() {
                                    "is_write_vectored" => {
                                        let z = self.b.iconst(Type::I8, 0);
                                        self.b.ret(&[z]);
                                        true
                                    }
                                    "flush" | "write_all_vectored" => {
                                        if self.world.tys.kind(m_ret_ty) == K::Adt
                                            && let Some(ok_v) = self.adt_variant_by_name(self.world.tys.a(m_ret_ty), "Ok")
                                            && let Ok(ov) = self.construct(m_ret_ty, ok_v, &[V::Zst])
                                        {
                                            if mret_pass == Pass::Indirect && !params.is_empty() {
                                                let _ = self.store(Place::Mem(params[0], None), ov, m_ret_ty);
                                                self.b.ret(&[]);
                                            } else if let Ok(sc) = self.scalar(ov, m_ret_ty) {
                                                self.b.ret(&[sc]);
                                            } else {
                                                self.b.ret(&[]);
                                            }
                                            true
                                        } else {
                                            false
                                        }
                                    }
                                    "write_all" => {
                                        let s_idx = if mret_pass == Pass::Indirect { 1 } else { 0 };
                                        if params.len() >= s_idx + 3 {
                                            let w_ptr = params[s_idx];
                                            let b_ptr = params[s_idx + 1];
                                            let b_len = params[s_idx + 2];
                                            let w_ref = self.world.tys.reference(concrete_ty, true);
                                            if let Ok(Some(rv)) =
                                                self.emit_io_write_all(V::Scalar(w_ptr), w_ref, concrete_ty, b_ptr, b_len, m_ret_ty, node)
                                            {
                                                if mret_pass == Pass::Indirect {
                                                    let _ = self.store(Place::Mem(params[0], None), rv, m_ret_ty);
                                                    self.b.ret(&[]);
                                                } else if let Ok(sc) = self.scalar(rv, m_ret_ty) {
                                                    self.b.ret(&[sc]);
                                                } else {
                                                    self.b.ret(&[]);
                                                }
                                                true
                                            } else {
                                                false
                                            }
                                        } else {
                                            false
                                        }
                                    }
                                    "write_fmt" => {
                                        let s_idx = if mret_pass == Pass::Indirect { 1 } else { 0 };
                                        let args_ty = self.world.tys.args_of(m_norm).get(1).copied().unwrap_or(Tys::UNIT);
                                        if params.len() >= s_idx + 3 {
                                            let w_ptr = params[s_idx];
                                            let w_ref = self.world.tys.reference(concrete_ty, true);
                                            let a_val = V::Pair(params[s_idx + 1], params[s_idx + 2]);
                                            if let Ok(Some(rv)) = self.try_lower_io_write_fmt(
                                                V::Scalar(w_ptr),
                                                w_ref,
                                                concrete_ty,
                                                a_val,
                                                args_ty,
                                                m_ret_ty,
                                                node,
                                            ) {
                                                if mret_pass == Pass::Indirect {
                                                    let _ = self.store(Place::Mem(params[0], None), rv, m_ret_ty);
                                                    self.b.ret(&[]);
                                                } else if let Ok(sc) = self.scalar(rv, m_ret_ty) {
                                                    self.b.ret(&[sc]);
                                                } else {
                                                    self.b.ret(&[]);
                                                }
                                                true
                                            } else {
                                                false
                                            }
                                        } else {
                                            false
                                        }
                                    }
                                    _ => false,
                                };
                                self.chain_cache = saved_chain;
                                self.scopes = saved_scopes;
                                self.temps = saved_temps;
                                self.no_temps = saved_no_temps;

                                self.async_cx = saved_async;
                                let finished = std::mem::replace(&mut self.b, saved_b).finish();
                                if built_ok {
                                    if self.module.funcs[thunk_id.index()].linkage == Linkage::Import {
                                        self.module.funcs[thunk_id.index()].linkage = Linkage::Local;
                                    }
                                    self.module.funcs[thunk_id.index()].body = Some(finished);
                                }
                            }
                            if self.module.func(thunk_id).body.is_some() {
                                relocs.push(Reloc {
                                    offset: ((3 + slot) * 8) as u32,
                                    target: SymbolRef::Func(thunk_id),
                                    addend: 0,
                                });
                                continue;
                            }
                        }
                    }
                    let _ = inner_margs;
                }
                if self.world.lang_def("iterator") == Some(trait_def)
                    && let Some(item_ty) = self.iter_item_ty(concrete_ty)?
                {
                    let need_iter_thunk = match self.world.resolve_trait_call(*method_def, &[concrete_ty]) {
                        Some((impl_fn, rlist)) => {
                            let rargs = self.world.tys.tuple(&rlist);
                            self.world.ext.def_src.contains_key(&impl_fn) && self.world.ext_mono(impl_fn, rargs).is_none()
                        }
                        None => true,
                    };
                    if need_iter_thunk {
                        let mname = self.world.name(*method_def).to_string();
                        let m_raw_sig = self.world.ext_def_ty(*method_def);
                        if !m_raw_sig.is_none() && m_raw_sig != Tys::ERROR {
                            let m_sub = self.world.subst_ty(m_raw_sig, &margs);
                            let m_norm = self.world.normalize_deep(m_sub);
                            if !self.world.tys.has_param(m_norm)
                                && let Ok((msig, _, mret_pass)) = fn_abi(self.world, m_norm)
                                && matches!(
                                    mname.as_str(),
                                    "next" | "size_hint" | "nth" | "advance_by" | "__iterator_get_unchecked"
                                )
                            {
                                let thunk_name = format!("__front_iter_{}_{:016x}", mname, self.stable_ty_hash(concrete_ty));
                                let thunk_id = self.ctx.get_or_declare_func(
                                    self.module,
                                    &thunk_name,
                                    msig.clone(),
                                    Linkage::Local,
                                    Visibility::Default,
                                );
                                if self.module.func(thunk_id).body.is_none() {
                                    let saved_b = std::mem::replace(&mut self.b, FunctionBuilder::new(&msig));

                                    let saved_async = self.async_cx.take();
                                    let saved_chain = std::mem::take(&mut self.chain_cache);
                                    let saved_scopes = std::mem::take(&mut self.scopes);
                                    let saved_temps = std::mem::take(&mut self.temps);
                                    let saved_no_temps = self.no_temps;
                                    self.no_temps = 1;
                                    let e = self.b.entry_block();
                                    let params: Vec<Value> = self.b.block_params(e).to_vec();
                                    let m_ret_ty = *self.world.tys.args_of(m_norm).last().unwrap_or(&Tys::UNIT);
                                    let s_idx = if mret_pass == Pass::Indirect { 1 } else { 0 };
                                    let built_ok = match mname.as_str() {
                                        "next" => {
                                            if params.len() > s_idx
                                                && let Ok(Some(rv)) = self.emit_iter_next(params[s_idx], concrete_ty, m_ret_ty, node)
                                            {
                                                if mret_pass == Pass::Indirect {
                                                    let _ = self.store(Place::Mem(params[0], None), rv, m_ret_ty);
                                                    self.b.ret(&[]);
                                                } else if let Ok(lay) = self.lay(m_ret_ty) {
                                                    match lay.repr {
                                                        Repr::Uninhabited => self.b.ret(&[]),
                                                        Repr::Scalar(_) => {
                                                            if let Ok(sc) = self.scalar(rv, m_ret_ty) {
                                                                self.b.ret(&[sc]);
                                                            } else {
                                                                self.b.ret(&[]);
                                                            }
                                                        }
                                                        Repr::Pair(_, _) => {
                                                            if let Ok((a, b)) = self.pair(rv, m_ret_ty) {
                                                                self.b.ret(&[a, b]);
                                                            } else {
                                                                self.b.ret(&[]);
                                                            }
                                                        }
                                                        _ => self.b.ret(&[]),
                                                    }
                                                } else {
                                                    self.b.ret(&[]);
                                                }
                                                true
                                            } else {
                                                false
                                            }
                                        }
                                        "size_hint" => {
                                            if let Some(opt_def) = self.world.prelude_def("Option", true)
                                                && let Some(none_v) = self.adt_variant_by_name(opt_def, "None")
                                                && let Some(&opt_ty) = self.world.tys.args_of(m_ret_ty).get(1)
                                                && let Ok(nv) = self.construct(opt_ty, none_v, &[])
                                                && {
                                                    let z64 = self.b.iconst(Type::I64, 0);
                                                    self.construct(m_ret_ty, NONE, &[V::Scalar(z64), nv])
                                                }
                                                .map(|tup| {
                                                    if mret_pass == Pass::Indirect {
                                                        let _ = self.store(Place::Mem(params[0], None), tup, m_ret_ty);
                                                        self.b.ret(&[]);
                                                    } else if let Ok((a, b)) = self.pair(tup, m_ret_ty) {
                                                        self.b.ret(&[a, b]);
                                                    } else {
                                                        self.b.ret(&[]);
                                                    }
                                                })
                                                .is_ok()
                                            {
                                                true
                                            } else {
                                                false
                                            }
                                        }
                                        "nth" => {
                                            if params.len() > s_idx + 1
                                                && let Some(opt_def) = self.world.prelude_def("Option", true)
                                                && let Some(some_v) = self.adt_variant_by_name(opt_def, "Some")
                                            {
                                                let self_ptr = params[s_idx];
                                                let rem_var = self.b.declare_var(Type::I64);
                                                self.b.def_var(rem_var, params[s_idx + 1]);
                                                let zero64 = self.b.iconst(Type::I64, 0);
                                                let one64 = self.b.iconst(Type::I64, 1);
                                                let hdr = self.b.create_block();
                                                let skip_bb = self.b.create_block();
                                                let final_bb = self.b.create_block();
                                                let done_bb = self.b.create_block();
                                                let out_dest = self.dest(m_ret_ty).ok().flatten();
                                                self.b.jump(hdr, &[]);
                                                self.b.switch_to_block(hdr);
                                                let rem = self.b.use_var(rem_var);
                                                let has_skip = self.b.icmp(IntCC::Ne, rem, zero64);
                                                self.b.brif(has_skip, skip_bb, &[], final_bb, &[]);
                                                self.b.switch_to_block(skip_bb);
                                                let ok_step = if let Ok(Some(sv)) =
                                                    self.emit_iter_next(self_ptr, concrete_ty, m_ret_ty, node)
                                                    && let Ok(sp) = self.spill(sv, m_ret_ty)
                                                    && let Ok(Some(is_some)) = self.variant_test(sp, m_ret_ty, some_v)
                                                {
                                                    let next_bb = self.b.create_block();
                                                    let stop_bb = self.b.create_block();
                                                    self.b.brif(is_some, next_bb, &[], stop_bb, &[]);
                                                    self.b.switch_to_block(next_bb);
                                                    let dec = self.b.binary(BinaryOp::Isub, rem, one64);
                                                    self.b.def_var(rem_var, dec);
                                                    self.b.jump(hdr, &[]);
                                                    self.b.switch_to_block(stop_bb);
                                                    if let Some(d) = out_dest
                                                        && let Ok(nv) = self.read(sp, m_ret_ty)
                                                    {
                                                        let _ = self.store(d, nv, m_ret_ty);
                                                    }
                                                    self.b.jump(done_bb, &[]);
                                                    true
                                                } else {
                                                    false
                                                };
                                                if ok_step {
                                                    self.b.switch_to_block(final_bb);
                                                    if let Ok(Some(fv)) = self.emit_iter_next(self_ptr, concrete_ty, m_ret_ty, node) {
                                                        if let Some(d) = out_dest {
                                                            let _ = self.store(d, fv, m_ret_ty);
                                                        }
                                                        self.b.jump(done_bb, &[]);
                                                        self.b.switch_to_block(done_bb);
                                                        if let Some(d) = out_dest
                                                            && let Ok(rv) = self.read(d, m_ret_ty)
                                                        {
                                                            if mret_pass == Pass::Indirect {
                                                                let _ = self.store(Place::Mem(params[0], None), rv, m_ret_ty);
                                                                self.b.ret(&[]);
                                                            } else if let Ok(lay) = self.lay(m_ret_ty) {
                                                                match lay.repr {
                                                                    Repr::Uninhabited => self.b.ret(&[]),
                                                                    Repr::Scalar(_) => {
                                                                        if let Ok(sc) = self.scalar(rv, m_ret_ty) {
                                                                            self.b.ret(&[sc]);
                                                                        } else {
                                                                            self.b.ret(&[]);
                                                                        }
                                                                    }
                                                                    Repr::Pair(_, _) => {
                                                                        if let Ok((a, b)) = self.pair(rv, m_ret_ty) {
                                                                            self.b.ret(&[a, b]);
                                                                        } else {
                                                                            self.b.ret(&[]);
                                                                        }
                                                                    }
                                                                    _ => self.b.ret(&[]),
                                                                }
                                                            } else {
                                                                self.b.ret(&[]);
                                                            }
                                                        } else {
                                                            self.b.ret(&[]);
                                                        }
                                                        true
                                                    } else {
                                                        false
                                                    }
                                                } else {
                                                    false
                                                }
                                            } else {
                                                false
                                            }
                                        }
                                        "advance_by" => {
                                            if params.len() > s_idx + 1
                                                && let Some(opt_def) = self.world.prelude_def("Option", true)
                                                && let Some(some_v) = self.adt_variant_by_name(opt_def, "Some")
                                                && let Some(res_def) = self.world.prelude_def("Result", true)
                                                && let Some(ok_v) = self.adt_variant_by_name(res_def, "Ok")
                                                && let Some(err_v) = self.adt_variant_by_name(res_def, "Err")
                                            {
                                                let opt_ty = self.world.tys.adt(opt_def, &[item_ty]);
                                                let self_ptr = params[s_idx];
                                                let rem_var = self.b.declare_var(Type::I64);
                                                self.b.def_var(rem_var, params[s_idx + 1]);
                                                let zero64 = self.b.iconst(Type::I64, 0);
                                                let one64 = self.b.iconst(Type::I64, 1);
                                                let hdr = self.b.create_block();
                                                let step_bb = self.b.create_block();
                                                let ok_bb = self.b.create_block();
                                                let err_bb = self.b.create_block();
                                                let done_bb = self.b.create_block();
                                                let out_dest = self.dest(m_ret_ty).ok().flatten();
                                                self.b.jump(hdr, &[]);
                                                self.b.switch_to_block(hdr);
                                                let rem = self.b.use_var(rem_var);
                                                let more = self.b.icmp(IntCC::Ne, rem, zero64);
                                                self.b.brif(more, step_bb, &[], ok_bb, &[]);
                                                self.b.switch_to_block(step_bb);
                                                if let Ok(Some(sv)) = self.emit_iter_next(self_ptr, concrete_ty, opt_ty, node)
                                                    && let Ok(sp) = self.spill(sv, opt_ty)
                                                    && let Ok(Some(is_some)) = self.variant_test(sp, opt_ty, some_v)
                                                {
                                                    let dec_bb = self.b.create_block();
                                                    self.b.brif(is_some, dec_bb, &[], err_bb, &[]);
                                                    self.b.switch_to_block(dec_bb);
                                                    let dec = self.b.binary(BinaryOp::Isub, rem, one64);
                                                    self.b.def_var(rem_var, dec);
                                                    self.b.jump(hdr, &[]);
                                                    self.b.switch_to_block(ok_bb);
                                                    if let Ok(ov) = self.construct(m_ret_ty, ok_v, &[V::Zst])
                                                        && let Some(d) = out_dest
                                                    {
                                                        let _ = self.store(d, ov, m_ret_ty);
                                                    }
                                                    self.b.jump(done_bb, &[]);
                                                    self.b.switch_to_block(err_bb);
                                                    if let Ok(ev) = self.construct(m_ret_ty, err_v, &[V::Scalar(rem)])
                                                        && let Some(d) = out_dest
                                                    {
                                                        let _ = self.store(d, ev, m_ret_ty);
                                                    }
                                                    self.b.jump(done_bb, &[]);
                                                    self.b.switch_to_block(done_bb);
                                                    if let Some(d) = out_dest
                                                        && let Ok(rv) = self.read(d, m_ret_ty)
                                                    {
                                                        if mret_pass == Pass::Indirect {
                                                            let _ = self.store(Place::Mem(params[0], None), rv, m_ret_ty);
                                                            self.b.ret(&[]);
                                                        } else if let Ok(sc) = self.scalar(rv, m_ret_ty) {
                                                            self.b.ret(&[sc]);
                                                        } else {
                                                            self.b.ret(&[]);
                                                        }
                                                    } else {
                                                        self.b.ret(&[]);
                                                    }
                                                    true
                                                } else {
                                                    false
                                                }
                                            } else {
                                                false
                                            }
                                        }
                                        "__iterator_get_unchecked" => {
                                            self.b.trap();
                                            true
                                        }
                                        _ => false,
                                    };
                                    self.chain_cache = saved_chain;
                                    self.scopes = saved_scopes;
                                    self.temps = saved_temps;
                                    self.no_temps = saved_no_temps;

                                    self.async_cx = saved_async;
                                    let finished = std::mem::replace(&mut self.b, saved_b).finish();
                                    if built_ok {
                                        if self.module.funcs[thunk_id.index()].linkage == Linkage::Import {
                                            self.module.funcs[thunk_id.index()].linkage = Linkage::Local;
                                        }
                                        self.module.funcs[thunk_id.index()].body = Some(finished);
                                    }
                                }
                                if self.module.func(thunk_id).body.is_some() {
                                    relocs.push(Reloc {
                                        offset: ((3 + slot) * 8) as u32,
                                        target: SymbolRef::Func(thunk_id),
                                        addend: 0,
                                    });
                                    continue;
                                }
                            }
                        }
                    }
                }
                if self.world.path_small(trait_def) == "core::error::Error" {
                    let need_err_thunk = match self.world.resolve_trait_call(*method_def, &[concrete_ty]) {
                        Some((impl_fn, rlist)) => {
                            let rargs = self.world.tys.tuple(&rlist);
                            self.world.ext.def_src.contains_key(&impl_fn) && self.world.ext_mono(impl_fn, rargs).is_none()
                        }
                        None => true,
                    };
                    if need_err_thunk {
                        let mname = self.world.name(*method_def).to_string();
                        let m_raw_sig = self.world.ext_def_ty(*method_def);
                        if !m_raw_sig.is_none()
                            && m_raw_sig != Tys::ERROR
                            && matches!(mname.as_str(), "source" | "cause" | "description" | "provide" | "type_id")
                        {
                            let m_sub = self.world.subst_ty(m_raw_sig, &margs);
                            let m_norm = self.world.normalize_deep(m_sub);
                            if !self.world.tys.has_param(m_norm)
                                && let Ok((msig, _, mret_pass)) = fn_abi(self.world, m_norm)
                            {
                                let thunk_name = format!("__front_err_{}_{:016x}", mname, self.stable_ty_hash(concrete_ty));
                                let thunk_id = self.ctx.get_or_declare_func(
                                    self.module,
                                    &thunk_name,
                                    msig.clone(),
                                    Linkage::Local,
                                    Visibility::Default,
                                );
                                if self.module.func(thunk_id).body.is_none() {
                                    let saved_b = std::mem::replace(&mut self.b, FunctionBuilder::new(&msig));

                                    let saved_async = self.async_cx.take();
                                    let saved_chain = std::mem::take(&mut self.chain_cache);
                                    let saved_scopes = std::mem::take(&mut self.scopes);
                                    let saved_temps = std::mem::take(&mut self.temps);
                                    let saved_no_temps = self.no_temps;
                                    self.no_temps = 1;
                                    let e = self.b.entry_block();
                                    let params: Vec<Value> = self.b.block_params(e).to_vec();
                                    let m_ret_ty = *self.world.tys.args_of(m_norm).last().unwrap_or(&Tys::UNIT);
                                    let built_ok = match mname.as_str() {
                                        "provide" => {
                                            self.b.ret(&[]);
                                            true
                                        }
                                        "source" | "cause" => {
                                            if let Some(opt_def) = self.world.prelude_def("Option", true)
                                                && let Some(none_v) = self.adt_variant_by_name(opt_def, "None")
                                                && let Ok(nv) = self.construct(m_ret_ty, none_v, &[])
                                            {
                                                if mret_pass == Pass::Indirect {
                                                    let _ = self.store(Place::Mem(params[0], None), nv, m_ret_ty);
                                                    self.b.ret(&[]);
                                                } else if let Ok((a, b)) = self.pair(nv, m_ret_ty) {
                                                    self.b.ret(&[a, b]);
                                                } else if let Ok(sc) = self.scalar(nv, m_ret_ty) {
                                                    self.b.ret(&[sc]);
                                                } else {
                                                    self.b.ret(&[]);
                                                }
                                                true
                                            } else {
                                                false
                                            }
                                        }
                                        "description" => {
                                            let msg = b"description() is deprecated; use Display";
                                            let data = self.data(msg.to_vec());
                                            let ptr = self.b.data_addr(data, 0);
                                            let len = self.b.iconst(Type::I64, msg.len() as u128);
                                            if mret_pass == Pass::Indirect {
                                                let _ = self.store(Place::Mem(params[0], None), V::Pair(ptr, len), m_ret_ty);
                                                self.b.ret(&[]);
                                            } else {
                                                self.b.ret(&[ptr, len]);
                                            }
                                            true
                                        }
                                        "type_id" => {
                                            let (lo, hi) = self.type_id_u128(concrete_ty);
                                            let lop = self.b.iconst(Type::I64, lo as u128);
                                            let hip = self.b.iconst(Type::I64, hi as u128);
                                            if mret_pass == Pass::Indirect {
                                                self.b.store(MemFlags::aligned(8), lop, params[0], 0);
                                                self.b.store(MemFlags::aligned(8), hip, params[0], 8);
                                                self.b.ret(&[]);
                                            } else {
                                                self.b.ret(&[lop, hip]);
                                            }
                                            true
                                        }
                                        _ => false,
                                    };
                                    self.chain_cache = saved_chain;
                                    self.scopes = saved_scopes;
                                    self.temps = saved_temps;
                                    self.no_temps = saved_no_temps;

                                    self.async_cx = saved_async;
                                    let finished = std::mem::replace(&mut self.b, saved_b).finish();
                                    if built_ok {
                                        if self.module.funcs[thunk_id.index()].linkage == Linkage::Import {
                                            self.module.funcs[thunk_id.index()].linkage = Linkage::Local;
                                        }
                                        self.module.funcs[thunk_id.index()].body = Some(finished);
                                    }
                                }
                                if self.module.func(thunk_id).body.is_some() {
                                    relocs.push(Reloc {
                                        offset: ((3 + slot) * 8) as u32,
                                        target: SymbolRef::Func(thunk_id),
                                        addend: 0,
                                    });
                                    continue;
                                }
                            }
                        }
                    }
                }
                let args_tuple = self.world.tys.tuple(&margs);
                let abi = self.abi_for(*method_def, args_tuple, node)?;
                relocs.push(Reloc {
                    offset: ((3 + slot) * 8) as u32,
                    target: SymbolRef::Func(abi.func),
                    addend: 0,
                });
            }
            let sups = self.vtable_supertraits(trait_def, concrete_ty, &trait_args);
            let sup_count = sups.len();
            for (sup_idx, (sup_def, sup_args)) in sups.into_iter().enumerate() {
                let sup_hash = self.world.def_hash.get(&sup_def).copied().unwrap_or(sup_def as u128);
                let sup_dyn_ty = self.world.intern_dyn(vec![(0, sup_hash, sup_args, None)]);
                let sup_dyn_id = self.world.tys.a(sup_dyn_ty);
                if sup_dyn_id != dyn_id
                    && let Ok(sup_vt) = self.ensure_vtable(concrete_ty, sup_dyn_id, node)
                {
                    relocs.push(Reloc {
                        offset: ((3 + methods.len() + sup_idx) * 8) as u32,
                        target: SymbolRef::Data(sup_vt),
                        addend: 0,
                    });
                }
            }
            ((3 + methods.len() + sup_count) * 8, relocs)
        };
        if self.needs_drop(concrete_ty)? {
            let drop_sig = Signature::new(&[Type::Ptr], &[]);
            let drop_name = format!("__front_vtable_drop_{:016x}", self.stable_ty_hash(concrete_ty));
            let drop_id = self
                .ctx
                .get_or_declare_func(self.module, &drop_name, drop_sig.clone(), Linkage::Local, Visibility::Default);
            if self.module.func(drop_id).body.is_none() {
                let saved_b = std::mem::replace(&mut self.b, FunctionBuilder::new(&drop_sig));
                let saved_async = self.async_cx.take();
                let saved_chain = std::mem::take(&mut self.chain_cache);
                let saved_scopes = std::mem::take(&mut self.scopes);
                let saved_temps = std::mem::take(&mut self.temps);
                let saved_no_temps = self.no_temps;
                self.no_temps = 1;
                let entry = self.b.entry_block();
                let ptr = self.b.block_params(entry)[0];
                let res = self.drop_glue(ptr, concrete_ty, None);
                self.chain_cache = saved_chain;
                self.scopes = saved_scopes;
                self.temps = saved_temps;
                self.no_temps = saved_no_temps;
                self.async_cx = saved_async;
                if res.is_ok() {
                    if !self.dead() {
                        self.b.ret(&[]);
                    }
                    let finished = std::mem::replace(&mut self.b, saved_b).finish();
                    if self.module.funcs[drop_id.index()].linkage == Linkage::Import {
                        self.module.funcs[drop_id.index()].linkage = Linkage::Local;
                    }
                    self.module.funcs[drop_id.index()].body = Some(finished);
                } else {
                    self.b = saved_b;
                    res?;
                }
            }
            relocs.insert(
                0,
                Reloc {
                    offset: 0,
                    target: SymbolRef::Func(drop_id),
                    addend: 0,
                },
            );
        }
        let mut bytes = vec![0u8; total_bytes];
        bytes[8..16].copy_from_slice(&lay.size.to_le_bytes());
        bytes[16..24].copy_from_slice(&(lay.align as u64).to_le_bytes());
        let name = format!(
            "__front_vtable_{:016x}_{:016x}",
            self.stable_ty_hash(concrete_ty),
            self.stable_dyn_hash(dyn_id)
        );
        let data_id = self.module.declare_data(Data {
            name,
            linkage: Linkage::Local,
            visibility: Visibility::Default,
            mutable: false,
            tls: false,
            align: 8,
            section: None,
            init: Some(DataInit::Bytes { bytes, relocs }),
        });
        self.ctx.vtables.insert(key, data_id);
        Ok(data_id)
    }

    fn method(&mut self, expr: u32, ty: Ty) -> R<V> {
        let children = self.src.children(expr);
        if let Res::PrimBytes(which) = self.t.res(expr) {
            let recv_ty = self.adjusted_ty(children[0]);
            let value = self.operand(children[0])?;
            if self.dead() {
                return Ok(V::Zst);
            }
            return self.lower_to_bytes(which, value, recv_ty, ty, expr);
        }
        if let Res::AsChunks(n, _) = self.t.res(expr) {
            let val = self.operand(children[0])?;
            if self.dead() {
                return Ok(V::Zst);
            }
            let V::Pair(ptr, len) = val else {
                return unsupported("as_chunks receiver", expr);
            };
            let adj_ty = self.adjusted_ty(children[0]);
            let slice_ty = self.world.tys.inner(adj_ty);
            let elem_ty = self.world.tys.inner(slice_ty);
            let elem_lay = self.lay(elem_ty)?;
            let n_val = self.b.iconst(Type::I64, n as u128);
            let chunks = self.b.binary(BinaryOp::Udiv, len, n_val);
            let rem = self.b.binary(BinaryOp::Urem, len, n_val);
            let stride = self.b.iconst(Type::I64, (n as u64 * elem_lay.size) as u128);
            let off = self.b.binary(BinaryOp::Imul, chunks, stride);
            let off_ptr = self.b.cast(CastOp::Bitcast, Type::Ptr, off);
            let rem_ptr = self.b.binary(BinaryOp::Iadd, ptr, off_ptr);
            let lay = self.lay(ty)?;
            let slot = self.slot(lay.size.max(1), lay.align)?;
            let t0 = self.world.tys.arg(ty, 0);
            let t1 = self.world.tys.arg(ty, 1);
            let at0 = if lay.offsets[0] == 0 {
                slot
            } else {
                let d = self.b.iconst(Type::Ptr, lay.offsets[0] as u128);
                self.b.binary(BinaryOp::Iadd, slot, d)
            };
            self.store(Place::Mem(at0, None), V::Pair(ptr, chunks), t0)?;
            let at1 = if lay.offsets[1] == 0 {
                slot
            } else {
                let d = self.b.iconst(Type::Ptr, lay.offsets[1] as u128);
                self.b.binary(BinaryOp::Iadd, slot, d)
            };
            self.store(Place::Mem(at1, None), V::Pair(rem_ptr, rem), t1)?;
            return self.canonical_owned(slot, ty);
        }
        if let Res::SliceTryInto(n) = self.t.res(expr) {
            let val = self.operand(children[0])?;
            if self.dead() {
                return Ok(V::Zst);
            }
            let V::Pair(ptr, len) = val else {
                return unsupported("slice try_into receiver", expr);
            };
            let ok_ty = self.world.tys.arg(ty, 0);
            let adt_def = self.world.tys.a(ty);
            self.world.load_adt(adt_def);
            let mut ok_var = NONE;
            let mut err_var = NONE;
            for &v in &self.world.def_variants[adt_def as usize] {
                match self.world.name(v) {
                    "Ok" => ok_var = v,
                    "Err" => err_var = v,
                    _ => {}
                }
            }
            if ok_var == NONE || err_var == NONE {
                return unsupported("Result variants", expr);
            }
            let lay = self.lay(ty)?;
            let out_slot = self.slot(lay.size.max(1), lay.align)?;
            let n_val = self.b.iconst(Type::I64, n as u128);
            let eq = self.b.icmp(IntCC::Eq, len, n_val);
            let ok_bb = self.b.create_block();
            let err_bb = self.b.create_block();
            let join_bb = self.b.create_block();
            self.b.brif(eq, ok_bb, &[], err_bb, &[]);
            self.b.switch_to_block(ok_bb);
            let arr_val = self.read(Place::Mem(ptr, None), ok_ty)?;
            let ok_res = self.construct(ty, ok_var, &[arr_val])?;
            self.store(Place::Mem(out_slot, None), ok_res, ty)?;
            self.b.jump(join_bb, &[]);
            self.b.switch_to_block(err_bb);
            let err_res = self.construct(ty, err_var, &[V::Zst])?;
            self.store(Place::Mem(out_slot, None), err_res, ty)?;
            self.b.jump(join_bb, &[]);
            self.b.switch_to_block(join_bb);
            return self.canonical_owned(out_slot, ty);
        }
        if let Res::ArrayMap(n) = self.t.res(expr) {
            let recv_ty = self.adjusted_ty(children[0]);
            let recv_val = self.operand(children[0])?;
            if self.dead() {
                return Ok(V::Zst);
            }
            let elem_ty = self.world.tys.inner(recv_ty);
            let out_elem_ty = self.world.tys.inner(ty);
            let in_lay = self.lay(recv_ty)?;
            let in_slot = match recv_val {
                V::Mem(addr) => addr,
                _ => {
                    let s = self.slot(in_lay.size.max(1), in_lay.align)?;
                    self.store(Place::Mem(s, None), recv_val, recv_ty)?;
                    s
                }
            };
            let out_lay = self.lay(ty)?;
            let out_slot = self.slot(out_lay.size.max(1), out_lay.align)?;
            let in_elem_lay = self.lay(elem_ty)?;
            let out_elem_lay = self.lay(out_elem_ty)?;
            let f_node = children[1];
            let f_ty = self.node_ty(f_node);
            let f_kind = self.world.tys.kind(f_ty);
            let f_val = if f_kind == K::Closure {
                self.expr(f_node)?
            } else {
                self.operand(f_node)?
            };
            if self.dead() {
                return Ok(V::Zst);
            }
            let f_place = if f_kind == K::Closure {
                let flay = self.lay(f_ty)?;
                match f_val {
                    V::Mem(addr) => Place::Mem(addr, None),
                    V::Zst => Place::Zst,
                    _ => {
                        let s = self.slot(flay.size.max(1), flay.align)?;
                        self.store(Place::Mem(s, None), f_val, f_ty)?;
                        Place::Mem(s, None)
                    }
                }
            } else {
                Place::Zst
            };
            let idx_var = self.b.declare_var(Type::I64);
            let zero = self.b.iconst(Type::I64, 0);
            self.b.def_var(idx_var, zero);
            let head_bb = self.b.create_block();
            let body_bb = self.b.create_block();
            let exit_bb = self.b.create_block();
            self.b.jump(head_bb, &[]);
            self.b.switch_to_block(head_bb);
            let cur_i = self.b.use_var(idx_var);
            let lim = self.b.iconst(Type::I64, n as u128);
            let cond = self.b.icmp(IntCC::Ult, cur_i, lim);
            self.b.brif(cond, body_bb, &[], exit_bb, &[]);
            self.b.switch_to_block(body_bb);
            let in_at = if in_elem_lay.size == 0 {
                in_slot
            } else {
                let s = self.b.iconst(Type::I64, in_elem_lay.size as u128);
                let off = self.b.binary(BinaryOp::Imul, cur_i, s);
                let off_p = self.b.cast(CastOp::Bitcast, Type::Ptr, off);
                self.b.binary(BinaryOp::Iadd, in_slot, off_p)
            };
            let elem_val = self.read(Place::Mem(in_at, None), elem_ty)?;
            let mapped = match f_kind {
                K::Closure => self.call_closure_place(f_place, f_ty, &[(elem_val, elem_ty)], expr)?,
                K::FnDef => {
                    let def = self.world.tys.a(f_ty);
                    let fargs = self.world.tys.args_small(f_ty);
                    let args_tuple = self.world.tys.tuple(&fargs);
                    let abi = self.abi_for(def, args_tuple, expr)?;
                    self.call_args(&abi, &[(elem_val, elem_ty)], out_elem_ty)?
                }
                K::FnPtr => self.call_fn_ptr_values(f_val, f_ty, &[(elem_val, elem_ty)], out_elem_ty, expr)?,
                _ => return unsupported("array map callable", expr),
            };
            if !self.dead() {
                let out_at = if out_elem_lay.size == 0 {
                    out_slot
                } else {
                    let s = self.b.iconst(Type::I64, out_elem_lay.size as u128);
                    let off = self.b.binary(BinaryOp::Imul, cur_i, s);
                    let off_p = self.b.cast(CastOp::Bitcast, Type::Ptr, off);
                    self.b.binary(BinaryOp::Iadd, out_slot, off_p)
                };
                self.store(Place::Mem(out_at, None), mapped, out_elem_ty)?;
                let one = self.b.iconst(Type::I64, 1);
                let next_i = self.b.binary(BinaryOp::Iadd, cur_i, one);
                self.b.def_var(idx_var, next_i);
                self.b.jump(head_bb, &[]);
            }
            self.b.switch_to_block(exit_bb);
            return self.canonical_owned(out_slot, ty);
        }
        if let Res::Combinator(tag) = self.t.res(expr) {
            return self.lower_combinator(tag, expr, ty);
        }
        if matches!(self.t.res(expr), Res::Closure(_) | Res::FnTraitCall) {
            let receiver = children[0];
            let tuple_arg = children[1];
            return self.lower_closure_method_call(receiver, tuple_arg, ty, expr);
        }
        let Res::Def(def) = self.t.res(expr) else {
            return unsupported("method resolution", expr);
        };
        let mut values = Vec::new();
        let mut held = Vec::new();
        for arg in &children {
            if self.src.kind(*arg) == N::GenericArgs {
                continue;
            }
            let arg_ty = self.adjusted_ty(*arg);
            let arg_ty = self.coerced_ty(*arg, arg_ty);
            let value = self.operand(*arg)?;
            if self.dead() {
                return Ok(V::Zst);
            }
            let value = self.hold_arg(value, arg_ty, &mut held)?;
            values.push((value, arg_ty));
        }
        self.release_held(&held);
        let args = self.node_args(expr);
        if !values.is_empty() {
            let recv_ty = values[0].1;
            if self.world.tys.kind(recv_ty).is_ref() && self.world.tys.kind(self.world.tys.inner(recv_ty)) == K::Dyn {
                let dyn_id = self.world.tys.a(self.world.tys.inner(recv_ty));
                if self.dyn_vtable_has_method(dyn_id, def) {
                    return self.lower_dyn_method_call(def, args, &values, ty, expr);
                }
            }
            if self.world.tys.kind(recv_ty).is_ref()
                && self.world.tys.kind(self.world.tys.inner(recv_ty)) == K::Adt
                && self.world.prelude_def("Box", true) == Some(self.world.tys.a(self.world.tys.inner(recv_ty)))
                && let Some(&box_inner) = self.world.tys.args_of(self.world.tys.inner(recv_ty)).first()
                && self.world.tys.kind(box_inner) == K::Dyn
            {
                let dyn_id = self.world.tys.a(box_inner);
                let in_vtable = self.dyn_vtable_has_method(dyn_id, def);
                if in_vtable {
                    let box_ptr = self.scalar(values[0].0, recv_ty)?;
                    let dyn_ref_ty = self.world.tys.reference(box_inner, self.world.tys.kind(recv_ty) == K::RefMut);
                    let fat = self.read(Place::Mem(box_ptr, None), dyn_ref_ty)?;
                    let mut dyn_values = values.clone();
                    dyn_values[0] = (fat, dyn_ref_ty);
                    return self.lower_dyn_method_call(def, args, &dyn_values, ty, expr);
                }
            }
            if self.world.tys.kind(recv_ty) == K::Adt
                && self.world.path_small(self.world.tys.a(recv_ty)).ends_with("::Pin")
                && let Some(&pin_inner) = self.world.tys.args_of(recv_ty).first()
            {
                let pin_inner = self.world.normalize_deep(pin_inner);
                let dyn_target =
                    if self.world.tys.kind(pin_inner).is_ref() && self.world.tys.kind(self.world.tys.inner(pin_inner)) == K::Dyn {
                        Some((self.world.tys.inner(pin_inner), self.world.tys.kind(pin_inner) == K::RefMut))
                    } else if self.world.tys.kind(pin_inner) == K::Adt
                        && self.world.lang_def("owned_box") == Some(self.world.tys.a(pin_inner))
                        && let Some(&bi) = self.world.tys.args_of(pin_inner).first()
                        && self.world.tys.kind(bi) == K::Dyn
                    {
                        Some((bi, true))
                    } else {
                        None
                    };
                if let Some((dyn_ty, is_mut)) = dyn_target {
                    let dyn_id = self.world.tys.a(dyn_ty);
                    let in_vtable = self
                        .world
                        .dyn_principal_trait(dyn_id)
                        .is_some_and(|(td, _)| self.world.trait_vtable_methods(td).contains(&def));
                    if in_vtable {
                        let (dp, vp) = self.pair(values[0].0, recv_ty)?;
                        let dyn_ref_ty = self.world.tys.reference(dyn_ty, is_mut);
                        let mut dyn_values = values.clone();
                        dyn_values[0] = (V::Pair(dp, vp), dyn_ref_ty);
                        return self.lower_dyn_method_call(def, args, &dyn_values, ty, expr);
                    }
                }
            }
            if values.len() == 2
                && matches!(self.world.syms.str(self.world.def_name[def as usize]), "with" | "try_with")
                && self.world.tys.kind(recv_ty).is_ref()
            {
                let inner = self.world.tys.inner(recv_ty);
                if self.world.tys.kind(inner) == K::Adt && self.world.path_def("std::thread::LocalKey") == Some(self.world.tys.a(inner)) {
                    let is_try = self.world.syms.str(self.world.def_name[def as usize]) == "try_with";
                    let lk_ptr = self.scalar(values[0].0, recv_ty)?;
                    let val_ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), lk_ptr, 0);
                    let elem_ty = self.world.tys.arg(inner, 0);
                    let ref_ty = self.world.tys.reference(elem_ty, false);
                    if !is_try {
                        return self.call_callable_val(values[1].0, values[1].1, &[(V::Scalar(val_ptr), ref_ty)], ty, expr);
                    }
                    if self.world.tys.kind(ty) == K::Adt
                        && self.world.prelude_def("Result", true) == Some(self.world.tys.a(ty))
                        && let Some(ok_v) = self.adt_variant_by_name(self.world.tys.a(ty), "Ok")
                    {
                        let ok_ty = self.world.tys.arg(ty, 0);
                        let res = self.call_callable_val(values[1].0, values[1].1, &[(V::Scalar(val_ptr), ref_ty)], ok_ty, expr)?;
                        if self.dead() {
                            return Ok(V::Zst);
                        }
                        return self.construct(ty, ok_v, &[res]);
                    }
                }
            }
        }
        if self.is_std_ext_def(def) {
            if let Some(op) = self.slice_or_str_intrinsic(def)
                && values.len() == 1
            {
                return match (op, values[0].0) {
                    (0, V::Pair(_, len)) => Ok(V::Scalar(len)),
                    (1, V::Pair(ptr, _)) => Ok(V::Scalar(ptr)),
                    (2, V::Pair(_, len)) => {
                        let zero = self.b.iconst(Type::I64, 0);
                        Ok(V::Scalar(self.b.icmp(IntCC::Eq, len, zero)))
                    }
                    (3, V::Pair(ptr, len)) => Ok(V::Pair(ptr, len)),
                    _ => unsupported("slice intrinsic receiver", expr),
                };
            }
            if let Some(val) = self.try_num_intrinsic(def, &values, ty)? {
                return Ok(val);
            }
            if let Some(val) = self.try_option_result_intrinsic(def, &values, expr)? {
                return Ok(val);
            }
            if let Some(val) = self.try_vec_or_string_method(def, &values, ty)? {
                return Ok(val);
            }
            if !self.std_method_blocked_by_missing_alloc(def)
                && !self.hashmap_reserve_has_ext_hasher(def, &values)
                && let Some(val) = self.try_lower_std_method(def, &values, ty, expr)?
            {
                return Ok(val);
            }
            if !self.std_method_blocked_by_missing_alloc(def)
                && let Some(val) = self.try_lower_extra_std_method(def, &values, ty, expr)?
            {
                return Ok(val);
            }
            if !self.std_method_blocked_by_missing_alloc(def)
                && let Some(val) = self.try_lower_ext_hasher_map_method(def, &values, ty, expr)?
            {
                return Ok(val);
            }
        }
        if values.len() == 1 && self.is_clone_trait_method(def) && self.world.tys.kind(values[0].1).is_ref() {
            let ptr = self.scalar(values[0].0, values[0].1)?;
            if self.is_bitwise_copy(ty) || matches!(self.world.tys.kind(ty), K::Tuple | K::Array) {
                return self.lower_clone_value(ptr, ty, def, expr);
            }
            if self.world.tys.inner(values[0].1) == ty
                && let Some(val) = self.try_lower_clone_std(ptr, ty, def, expr)?
            {
                return Ok(val);
            }
        }
        let abi = self.abi_for(def, args, expr)?;
        if abi.args.len() == values.len() + 1 {
            let receiver = children[0];
            let token = self.src.hi(receiver) + 1;
            let location = self.location_token(token)?;
            let location_ty = self.world.tys.ptr(Tys::UNIT, false);
            values.push((V::Scalar(location), location_ty));
        }
        self.call_args(&abi, &values, ty)
    }

    fn lower_dyn_method_call(&mut self, method_def: u32, args: Ty, values: &[(V, Ty)], ret_ty: Ty, expr: u32) -> R<V> {
        let recv_ty = values[0].1;
        let dyn_ty = self.world.tys.inner(recv_ty);
        let dyn_id = self.world.tys.a(dyn_ty);
        let Some((trait_def, trait_args)) = self.world.dyn_principal_trait(dyn_id) else {
            return unsupported("dyn call without principal trait", expr);
        };
        let methods = self.world.trait_vtable_methods(trait_def);
        let method_name = self.world.name(method_def).to_string();
        let (data_ptr, vtable_raw) = self.pair(values[0].0, recv_ty)?;
        let vtable_ptr = if self.b.body.value_type(vtable_raw) == Type::Ptr {
            vtable_raw
        } else {
            self.b.cast(CastOp::Bitcast, Type::Ptr, vtable_raw)
        };
        let (eff_vtable, slot) = if let Some(slot) = methods
            .iter()
            .position(|&m| m == method_def)
            .or_else(|| methods.iter().position(|&m| self.world.name(m) == method_name))
        {
            (vtable_ptr, slot)
        } else {
            let sups = self.vtable_supertraits(trait_def, dyn_ty, &trait_args);
            let mut found = None;
            for (sup_idx, (st, _)) in sups.iter().enumerate() {
                let smethods = self.world.trait_vtable_methods(*st);
                if let Some(sslot) = smethods
                    .iter()
                    .position(|&m| m == method_def)
                    .or_else(|| smethods.iter().position(|&m| self.world.name(m) == method_name))
                {
                    let svt = self.b.load(
                        Type::Ptr,
                        MemFlags::aligned(8),
                        vtable_ptr,
                        ((3 + methods.len() + sup_idx) * 8) as i32,
                    );
                    found = Some((svt, sslot));
                    break;
                }
            }
            let Some(pair) = found else {
                return unsupported("dyn method not in vtable", expr);
            };
            pair
        };
        let fn_ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), eff_vtable, ((3 + slot) * 8) as i32);
        let list: Vec<Ty> = if args.is_none() {
            Vec::new()
        } else {
            self.world.tys.args_of(args).to_vec()
        };
        let raw_sig = self.world.ext_def_ty(method_def);
        if raw_sig.is_none() || raw_sig == Tys::ERROR {
            return unsupported("dyn method signature", expr);
        }
        let sig_ty = self.world.subst_ty(raw_sig, &list);
        let sig_ty = self.world.normalize_deep(sig_ty);
        let parts = self.world.tys.args_small(sig_ty);
        let (out_ty, in_tys) = parts.split_last().ok_or(Error::Unsupported("dyn method sig parts", expr))?;
        let mut erased_parts = Vec::with_capacity(parts.len());
        erased_parts.push(self.world.tys.ptr(Tys::UNIT, false));
        for &t in &in_tys[1..] {
            erased_parts.push(t);
        }
        erased_parts.push(*out_ty);
        let erased_fn = self.world.tys.fn_ptr(&erased_parts, 0);
        let (sig, arg_passes, ret_pass) = fn_abi(self.world, erased_fn)?;
        let mut call_values = Vec::with_capacity(values.len());
        call_values.push((V::Scalar(data_ptr), self.world.tys.ptr(Tys::UNIT, false)));
        call_values.extend_from_slice(&values[1..]);
        let mut ir_args = Vec::new();
        let ret_slot = if ret_pass == Pass::Indirect {
            let ret_lay = self.lay(ret_ty)?;
            let slot = self.b.create_slot(ret_lay.size as u32, ret_lay.align);
            let addr = self.b.stack_addr(slot, 0);
            ir_args.push(addr);
            Some(addr)
        } else {
            None
        };
        for ((value, arg_ty), pass) in call_values.iter().zip(arg_passes.iter()) {
            match pass {
                Pass::Ignore => {}
                Pass::Direct => ir_args.push(self.scalar(*value, *arg_ty)?),
                Pass::Pair => {
                    let (a, b) = self.pair(*value, *arg_ty)?;
                    ir_args.push(a);
                    ir_args.push(b);
                }
                Pass::Indirect => {
                    let lay = self.lay(*arg_ty)?;
                    let slot = self.b.create_slot(lay.size as u32, lay.align);
                    let addr = self.b.stack_addr(slot, 0);
                    self.store(Place::Mem(addr, None), *value, *arg_ty)?;
                    ir_args.push(addr);
                }
                Pass::Cast | Pass::IndirectOnStack | Pass::Unsupported => return unsupported("dyn call arg pass", expr),
            }
        }
        let ret_types = sig.return_types();
        let sig_id = self.module.add_sig(sig);
        let results = match self.cleanup_pad()? {
            Some(pad) => {
                let mut all = Vec::with_capacity(ir_args.len() + 1);
                all.push(fn_ptr);
                all.extend_from_slice(&ir_args);
                let next = self.b.create_block();
                let res = self
                    .b
                    .invoke(nanorust_ir::Callee::Indirect(sig_id), &all, &ret_types, (next, &[]), (pad, &[]));
                self.b.switch_to_block(next);
                res
            }
            None => self.b.call_indirect(sig_id, fn_ptr, &ir_args, &ret_types),
        };
        let ret_lay = self.lay(ret_ty)?;
        if self.world.tys.kind(ret_ty) == K::Never || ret_lay.repr == Repr::Uninhabited {
            self.b.unreachable();
            return Ok(V::Zst);
        }
        Ok(match ret_pass {
            Pass::Ignore => V::Zst,
            Pass::Direct => V::Scalar(results[0]),
            Pass::Pair => V::Pair(results[0], results[1]),
            Pass::Indirect => self.canonical_owned(ret_slot.expect("sret"), ret_ty)?,
            Pass::Cast | Pass::IndirectOnStack | Pass::Unsupported => return unsupported("dyn call ret pass", expr),
        })
    }

    fn closure_parts(&self, closure: u32) -> (Vec<u32>, u32) {
        let children = self.src.children(closure);
        let mut pats = Vec::new();
        let mut body = 0u32;
        for &child in &children {
            match self.src.kind(child) {
                N::ClosureParam => {
                    if let Some(pat) = self.src.children(child).into_iter().find(|c| self.src.kind(*c) != N::Attr) {
                        pats.push(pat);
                    }
                }
                N::RetTy => {}
                _ => body = child,
            }
        }
        (pats, body)
    }

    fn eval_closure(&mut self, closure: u32, arg_vals: &[(V, Ty)]) -> R<V> {
        if self.src.kind(closure) == N::ExprClosure {
            let (pats, body) = self.closure_parts(closure);
            if !Self::closure_has_escape(self.src, body, 0) {
                self.scopes.push_empty();
                let saved_temps = std::mem::take(&mut self.temps);
                for (&pat, &(val, ty)) in pats.iter().zip(arg_vals.iter()) {
                    self.bind_irrefutable(pat, val, ty)?;
                }
                let val = self.operand(body);
                if val.is_ok() && !self.dead() {
                    self.flush_temps()?;
                    let depth = self.scopes.len() - 1;
                    self.drop_to(depth)?;
                } else {
                    self.temps.clear();
                }
                self.temps = saved_temps;
                self.scopes.pop_discard();
                return val;
            }
            let closure_ty = self.node_ty(closure);
            let closure_val = self.lower_closure_expr(closure, closure_ty)?;
            if self.dead() {
                return Ok(V::Zst);
            }
            let cplace = self.spill(closure_val, closure_ty)?;
            return self.call_closure_place(cplace, closure_ty, arg_vals, closure);
        }
        let callee_ty = self.adjusted_ty(closure);
        let k = self.world.tys.kind(callee_ty);
        if self.src.kind(closure) == N::ExprPath
            && let Res::Def(def) = self.t.res(closure)
            && matches!(self.world.kind(def), DefKind::Struct | DefKind::Variant)
            && self.world.def_ctor_fn[def as usize]
            && k == K::FnPtr
        {
            let ret_ty = *self.world.tys.args_of(callee_ty).last().expect("ret");
            let vals: Vec<V> = arg_vals.iter().map(|&(v, _)| v).collect();
            return self.construct(ret_ty, def, &vals);
        }
        match k {
            K::Closure => {
                let (place, cty) = self.adjusted_place(closure)?;
                if self.dead() {
                    return Ok(V::Zst);
                }
                self.call_closure_place(place, cty, arg_vals, closure)
            }
            K::FnDef => {
                let def = self.world.tys.a(callee_ty);
                let fargs = self.world.tys.args_small(callee_ty);
                let sig = self.world.ext_def_ty(def);
                let sig = self.world.subst_ty(sig, &fargs);
                let ret_ty = *self.world.tys.args_of(sig).last().expect("ret");
                if matches!(self.world.kind(def), DefKind::Struct | DefKind::Variant) && self.world.def_ctor_fn[def as usize] {
                    let vals: Vec<V> = arg_vals.iter().map(|&(v, _)| v).collect();
                    return self.construct(ret_ty, def, &vals);
                }
                if let Some(v) = self.try_lower_std_call(def, arg_vals, ret_ty, closure)? {
                    return Ok(v);
                }
                let args_tuple = self.world.tys.tuple(&fargs);
                let abi = self.abi_for(def, args_tuple, closure)?;
                self.call_args(&abi, arg_vals, ret_ty)
            }
            K::FnPtr => {
                let ptr_val = self.operand(closure)?;
                if self.dead() {
                    return Ok(V::Zst);
                }
                let ret_ty = *self.world.tys.args_of(callee_ty).last().expect("ret");
                self.call_fn_ptr_values(ptr_val, callee_ty, arg_vals, ret_ty, closure)
            }
            _ => unsupported("callable value kind", closure),
        }
    }

    fn closure_has_escape(src: Src<'_>, node: u32, loop_depth: u32) -> bool {
        match src.kind(node) {
            N::ExprReturn | N::ExprTry => true,
            N::ExprBreak | N::ExprContinue => loop_depth == 0,
            N::ExprClosure => false,
            N::ExprLoop | N::ExprWhile | N::ExprFor => src
                .children(node)
                .into_iter()
                .any(|c| Self::closure_has_escape(src, c, loop_depth + 1)),
            _ => src.children(node).into_iter().any(|c| Self::closure_has_escape(src, c, loop_depth)),
        }
    }

    fn ensure_ctor_fn(&mut self, def: u32, fn_ptr_ty: Ty, expr: u32) -> R<FuncId> {
        if let Some(&func) = self.ctx.ctor_fns.get(&(def, fn_ptr_ty)) {
            return Ok(func);
        }
        let parts = self.world.tys.args_small(fn_ptr_ty);
        let ret_ty = *parts.last().ok_or(Error::Unsupported("ctor ret", expr))?;
        let param_tys = &parts[..parts.len() - 1];
        let (sig, arg_passes, ret_pass) = fn_abi(self.world, fn_ptr_ty)?;
        let ty_hash = self.stable_ty_hash(fn_ptr_ty);
        let symbol = format!("nanorust.front.ctor.{}.{:016x}", self.world.path(def).replace("::", "."), ty_hash);
        let func = self
            .ctx
            .get_or_declare_func(self.module, &symbol, sig.clone(), Linkage::Local, Visibility::Default);
        let abi = std::sync::Arc::new(FnAbi {
            can_unwind: false,
            func,
            args: arg_passes,
            ret: ret_pass,
            sig,
            arg_casts: Vec::new(),
            ret_cast: Vec::new(),
        });
        self.ctx.ctor_fns.insert((def, fn_ptr_ty), func);
        let built = (|| -> R<nanorust_ir::Body> {
            let mut child = Lower::instance(self.world, self.src, self.t, self.module, self.ctx, abi, Vec::new())?;
            child.ret_ty = ret_ty;
            let params: Vec<Value> = child.b.block_params(child.b.entry_block()).to_vec();
            let mut next = 0usize;
            if child.ret_pass == Pass::Indirect {
                child.sret = Some(params[0]);
                next = 1;
            }
            let mut vals = Vec::with_capacity(param_tys.len());
            for (idx, &pt) in param_tys.iter().enumerate() {
                let v = match child.abi.args[idx] {
                    Pass::Ignore => V::Zst,
                    Pass::Direct => {
                        next += 1;
                        V::Scalar(params[next - 1])
                    }
                    Pass::Pair => {
                        next += 2;
                        V::Pair(params[next - 2], params[next - 1])
                    }
                    Pass::Indirect | Pass::IndirectOnStack => {
                        next += 1;
                        child.read(Place::Mem(params[next - 1], None), pt)?
                    }
                    Pass::Unsupported | Pass::Cast => return unsupported("ctor param passing", expr),
                };
                vals.push(v);
            }
            let res = child.construct(ret_ty, def, &vals)?;
            child.emit_return(res)?;
            child.b.seal_all_blocks();
            Ok(child.b.finish())
        })();
        match built {
            Ok(body) => {
                if self.module.funcs[func.index()].linkage == Linkage::Import {
                    self.module.funcs[func.index()].linkage = Linkage::Local;
                }
                self.module.funcs[func.index()].body = Some(body);
                Ok(func)
            }
            Err(err) => {
                self.module.funcs[func.index()].linkage = Linkage::Import;
                Err(err)
            }
        }
    }

    fn ensure_closure_fn(&mut self, id: u32, cargs: &[Ty], _expr: u32) -> R<std::sync::Arc<FnAbi>> {
        let key_ty = self.world.tys.tuple(cargs);
        let info = self.world.closures[id as usize].clone();
        let existing = self.ctx.closure_fns.get(&(id, key_ty)).cloned();
        if let Some(ref abi) = existing
            && (self.t.def != info.parent_def || self.module.funcs[abi.func.index()].body.is_some())
        {
            return Ok(abi.clone());
        }
        let closure_ty = self.world.tys.closure(id, cargs);
        let mut sig_inputs: Vec<Ty> = Vec::new();
        let has_env = !info.captures.is_empty();
        let env_param_ty = if has_env {
            let et = match info.kind {
                ClosureKind::Fn => self.world.tys.reference(closure_ty, false),
                ClosureKind::FnMut | ClosureKind::Async => self.world.tys.reference(closure_ty, true),
                ClosureKind::FnOnce => closure_ty,
            };
            sig_inputs.push(et);
            Some(et)
        } else {
            None
        };
        let mut param_tys = Vec::with_capacity(info.params.len());
        for p in &info.params {
            let pt = self.world.subst_ty(*p, cargs);
            let pt = self.world.normalize_deep(pt);
            sig_inputs.push(pt);
            param_tys.push(pt);
        }
        let raw_ret = self.world.subst_ty(info.ret, cargs);
        let ret_ty = self.world.normalize_deep(raw_ret);
        sig_inputs.push(ret_ty);
        let abi = if let Some(abi) = existing {
            abi
        } else {
            let fn_sig_ty = self.world.tys.fn_ptr(&sig_inputs, 0);
            let (sig, arg_passes, ret_pass) = fn_abi(self.world, fn_sig_ty)?;
            let is_exported_opaque_closure = info.parent_def != NONE
                && !self.world.ext.def_src.contains_key(&info.parent_def)
                && cargs.iter().all(|&t| self.world.tys.kind(t) == K::Region)
                && self.world.opaque_owner.values().any(|&o| o == info.parent_def);
            let (symbol, linkage) = if let Some(ext_sym) = self.world.extern_closure_symbols.get(&id).cloned() {
                (ext_sym, Linkage::Import)
            } else if is_exported_opaque_closure {
                let local_ord = self.world.closures[..id as usize]
                    .iter()
                    .filter(|c| c.parent_def == info.parent_def)
                    .count() as u32;
                let mut rel = String::new();
                self.world.push_nrx_canon_path(info.parent_def, &mut rel);
                let sym = format!("__nr_oc_{}::{rel}::{local_ord}", self.ctx.crate_name);
                let link = if self.t.def == info.parent_def {
                    Linkage::Export
                } else {
                    Linkage::Import
                };
                (sym, link)
            } else {
                let sym = format!(
                    "{}::__closure_{id}",
                    cold_fn_symbol(&self.ctx.crate_name, self.world, info.parent_def, cargs)
                );
                let link = if self.t.def == info.parent_def {
                    Linkage::Local
                } else {
                    Linkage::Import
                };
                (sym, link)
            };
            let func = self
                .ctx
                .get_or_declare_func(self.module, &symbol, sig.clone(), linkage, Visibility::Default);
            let abi = std::sync::Arc::new(FnAbi {
                can_unwind: true,
                func,
                args: arg_passes,
                ret: ret_pass,
                sig,
                arg_casts: Vec::new(),
                ret_cast: Vec::new(),
            });
            self.ctx.closure_fns.insert((id, key_ty), abi.clone());
            abi
        };
        let func = abi.func;
        if self.t.def != info.parent_def {
            return Ok(abi);
        }
        let built = (|| -> R<nanorust_ir::Body> {
            let mut child = Lower::instance(self.world, self.src, self.t, self.module, self.ctx, abi.clone(), cargs.to_vec())?;
            child.ret_ty = ret_ty;
            child.lower_closure_body(id, closure_ty, env_param_ty, &param_tys)
        })();
        let is_exported_opaque_closure = self.world.tys.kind(closure_ty) == K::Closure
            && !self.world.ext.def_src.contains_key(&info.parent_def)
            && cargs.iter().all(|&t| self.world.tys.kind(t) == K::Region)
            && self.world.opaque_owner.values().any(|&o| o == info.parent_def);
        match built {
            Ok(body) => {
                self.module.funcs[func.index()].linkage = if is_exported_opaque_closure {
                    Linkage::Export
                } else {
                    Linkage::Local
                };
                self.module.funcs[func.index()].body = Some(body);
                Ok(abi)
            }
            Err(err) => {
                self.module.funcs[func.index()].linkage = Linkage::Import;
                Err(err)
            }
        }
    }

    fn lower_closure_body(mut self, id: u32, closure_ty: Ty, env_param_ty: Option<Ty>, param_tys: &[Ty]) -> R<nanorust_ir::Body> {
        let info = self.world.closures[id as usize].clone();
        self.scan_addr_taken();
        let params: Vec<Value> = self.b.block_params(self.b.entry_block()).to_vec();
        let mut next = 0usize;
        if self.ret_pass == Pass::Indirect {
            self.sret = Some(params[0]);
            next = 1;
        }
        let mut abi_idx = 0usize;
        if let Some(et) = env_param_ty {
            let env_val = match self.abi.args[abi_idx] {
                Pass::Ignore => V::Zst,
                Pass::Direct => {
                    next += 1;
                    V::Scalar(params[next - 1])
                }
                Pass::Pair => {
                    next += 2;
                    V::Pair(params[next - 2], params[next - 1])
                }
                Pass::Indirect | Pass::IndirectOnStack => {
                    next += 1;
                    V::Mem(params[next - 1])
                }
                Pass::Unsupported | Pass::Cast => return unsupported("closure env passing mode", info.node),
            };
            abi_idx += 1;
            let env_ptr = match info.kind {
                ClosureKind::Fn | ClosureKind::FnMut | ClosureKind::Async => self.scalar(env_val, et)?,
                ClosureKind::FnOnce => {
                    let p = self.spill(env_val, closure_ty)?;
                    self.place_addr(p, closure_ty, info.node)?
                }
            };
            let env_lay = self.lay(closure_ty)?;
            for (idx, cap) in info.captures.iter().enumerate() {
                let off = env_lay.offsets[idx];
                let faddr = if off == 0 {
                    env_ptr
                } else {
                    let o = self.b.iconst(Type::Ptr, off as u128);
                    self.b.binary(BinaryOp::Iadd, env_ptr, o)
                };
                let outer_ty = self.sub(self.t.locals[cap.local as usize].ty);
                let outer_lay = self.lay(outer_ty)?;
                match cap.mode {
                    CaptureMode::ByRef | CaptureMode::ByMutRef => {
                        let ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), faddr, 0);
                        self.locals[cap.local as usize] = if outer_lay.size == 0 { Place::Zst } else { Place::Mem(ptr, None) };
                    }
                    CaptureMode::ByValue => {
                        if outer_lay.size == 0 {
                            self.locals[cap.local as usize] = Place::Zst;
                        } else if info.kind == ClosureKind::FnOnce {
                            self.bind_local(cap.local, V::Mem(faddr), outer_ty, true)?;
                        } else {
                            self.locals[cap.local as usize] = Place::Mem(faddr, None);
                        }
                    }
                }
            }
        }
        for (&pat_node, &pty) in info.param_nodes.iter().zip(param_tys) {
            let value = match self.abi.args[abi_idx] {
                Pass::Ignore => V::Zst,
                Pass::Direct => {
                    next += 1;
                    V::Scalar(params[next - 1])
                }
                Pass::Pair => {
                    next += 2;
                    V::Pair(params[next - 2], params[next - 1])
                }
                Pass::Indirect | Pass::IndirectOnStack => {
                    next += 1;
                    V::Mem(params[next - 1])
                }
                Pass::Unsupported | Pass::Cast => return unsupported("closure parameter passing mode", pat_node),
            };
            abi_idx += 1;
            self.bind_irrefutable(pat_node, value, pty)?;
        }
        let value = self.expr(info.body)?;
        if !self.dead() {
            let body_ty = self.node_ty(info.body);
            let value = self.apply_value_adj(info.body, value, body_ty)?;
            self.emit_return(value)?;
        }
        self.b.seal_all_blocks();
        Ok(self.b.finish())
    }

    fn emit_raw_return(&mut self, value: V, ret_ty: Ty, ret_pass: Pass, ret_cast: &[(u64, Type)]) -> R<()> {
        match ret_pass {
            Pass::Ignore => self.b.ret(&[]),
            Pass::Direct => {
                let scalar = self.scalar(value, ret_ty)?;
                self.b.ret(&[scalar]);
            }
            Pass::Pair => {
                let (a, b) = self.pair(value, ret_ty)?;
                self.b.ret(&[a, b]);
            }
            Pass::Indirect => {
                let sret = self.sret.expect("sret");
                self.store(Place::Mem(sret, None), value, ret_ty)?;
                self.b.ret(&[]);
            }
            Pass::Cast => {
                let values = self.cast_parts(value, ret_ty, ret_cast)?;
                self.b.ret(&values);
            }
            Pass::IndirectOnStack | Pass::Unsupported => return unsupported("return passing mode", NONE),
        }
        Ok(())
    }

    pub(super) fn is_local_async_future(&self, ty: Ty) -> bool {
        match self.world.tys.kind(ty) {
            K::Adt => {
                let def = self.world.tys.a(ty);
                self.world.kind(def) == DefKind::Opaque && self.world.async_meta.contains_key(&def)
            }
            K::Closure => {
                let id = self.world.tys.a(ty) as usize;
                id < self.world.closures.len()
                    && self.world.closures[id].kind == ClosureKind::Async
                    && self.world.async_block_meta.contains_key(&(id as u32))
            }
            _ => false,
        }
    }

    fn async_poll_sig_types(&mut self, fut_ty: Ty, output_ty: Ty, node: u32) -> R<(Ty, Ty, u32, u32, Ty)> {
        let Some(poll_def) = self
            .world
            .path_def("core::task::poll::Poll")
            .or_else(|| self.world.path_def("core::task::Poll"))
        else {
            return unsupported("Poll enum", node);
        };
        let _ = self.world.load_adt(poll_def);
        let ready_v = self
            .adt_variant_by_name(poll_def, "Ready")
            .ok_or(Error::Unsupported("Poll::Ready", node))?;
        let pending_v = self
            .adt_variant_by_name(poll_def, "Pending")
            .ok_or(Error::Unsupported("Poll::Pending", node))?;
        let poll_ty = self.world.tys.adt(poll_def, &[output_ty]);
        let pin_ty = if let Some(pin_def) = self.world.path_def("core::pin::Pin").or_else(|| self.world.lang_def("pin")) {
            let ref_mut = self.world.tys.reference(fut_ty, true);
            self.world.tys.adt(pin_def, &[ref_mut])
        } else {
            self.world.tys.reference(fut_ty, true)
        };
        let cx_ty = if let Some(cx_def) = self
            .world
            .path_def("core::task::wake::Context")
            .or_else(|| self.world.path_def("core::task::Context"))
        {
            let pcount = self.world.def_params[cx_def as usize];
            let cargs: Vec<Ty> = (0..pcount).map(|_| self.world.tys.intern(K::Region, 0, 0, &[])).collect();
            let ct = self.world.tys.adt(cx_def, &cargs);
            self.world.tys.reference(ct, true)
        } else {
            self.world.tys.reference(Tys::UNIT, true)
        };
        let fn_sig_ty = self.world.tys.fn_ptr(&[pin_ty, cx_ty, poll_ty], 0);
        Ok((poll_ty, fn_sig_ty, ready_v, pending_v, cx_ty))
    }

    fn async_poll_symbol_for(&mut self, fut_ty: Ty) -> Option<String> {
        match self.world.tys.kind(fut_ty) {
            K::Adt => {
                let def = self.world.tys.a(fut_ty);
                let owner = self.world.opaque_owner.get(&def).copied()?;
                let args = self.world.tys.args_of(fut_ty).to_vec();
                Some(format!(
                    "{}::__async_poll",
                    cold_fn_symbol(&self.ctx.crate_name, self.world, owner, &args)
                ))
            }
            K::Closure => {
                let id = self.world.tys.a(fut_ty);
                let parent = self.world.closures.get(id as usize)?.parent_def;
                let args = self.world.tys.args_of(fut_ty).to_vec();
                Some(format!(
                    "{}::__async_block_{id}_poll",
                    cold_fn_symbol(&self.ctx.crate_name, self.world, parent, &args)
                ))
            }
            _ => None,
        }
    }

    pub(super) fn ensure_async_poll_abi(&mut self, fut_ty: Ty, node: u32) -> R<std::sync::Arc<FnAbi>> {
        let Some(sym) = self.async_poll_symbol_for(fut_ty) else {
            return unsupported("async poll symbol", node);
        };
        let output_ty = match self.world.tys.kind(fut_ty) {
            K::Adt => {
                let def = self.world.tys.a(fut_ty);
                let args = self.world.tys.args_of(fut_ty).to_vec();
                let meta = self
                    .world
                    .async_meta
                    .get(&def)
                    .cloned()
                    .ok_or(Error::Unsupported("async meta missing", node))?;
                let owner = meta.owner_def;
                if !args.is_empty() && owner != self.t.def {
                    let args_tuple = self.world.tys.tuple(&args);
                    let _ = self.abi_for(owner, args_tuple, node)?;
                }
                let sub = self.world.subst_ty(meta.output_ty, &args);
                self.world.normalize_deep(sub)
            }
            K::Closure => {
                let id = self.world.tys.a(fut_ty) as usize;
                let args = self.world.tys.args_of(fut_ty).to_vec();
                let raw = self.world.closures[id].ret;
                let sub = self.world.subst_ty(raw, &args);
                self.world.normalize_deep(sub)
            }
            _ => return unsupported("async poll target", node),
        };
        let (_, fn_sig_ty, _, _, _) = self.async_poll_sig_types(fut_ty, output_ty, node)?;
        let (sig, arg_passes, ret_pass) = fn_abi(self.world, fn_sig_ty)?;
        let func = self
            .ctx
            .get_or_declare_func(self.module, &sym, sig.clone(), Linkage::Import, Visibility::Default);
        Ok(std::sync::Arc::new(FnAbi {
            can_unwind: true,
            func,
            args: arg_passes,
            ret: ret_pass,
            sig,
            arg_casts: Vec::new(),
            ret_cast: Vec::new(),
        }))
    }

    fn lower_async_fn_ctor_and_poll(&mut self) -> R<()> {
        let def = self.t.def;
        let Some(&opaque_def) = self.world.async_opaque.get(&def) else {
            return unsupported("async fn without opaque", self.world.def_node[def as usize]);
        };
        let Some(meta) = self.world.async_meta.get(&opaque_def).cloned() else {
            return unsupported("async fn without meta", self.world.def_node[def as usize]);
        };
        let fut_ty = self.world.tys.adt(opaque_def, &self.subst);
        let frame = crate::layout::compute_async_frame(self.world, fut_ty, &meta, &self.subst)?;
        let output_ty = frame.output_ty;
        let (poll_ty, fn_sig_ty, ready_v, pending_v, _) = self.async_poll_sig_types(fut_ty, output_ty, self.t.body)?;
        let (poll_sig, poll_args, poll_ret_pass) = fn_abi(self.world, fn_sig_ty)?;
        let poll_sym = self
            .async_poll_symbol_for(fut_ty)
            .ok_or(Error::Unsupported("async poll symbol", self.t.body))?;
        let poll_linkage = if self.subst.is_empty() { Linkage::Export } else { Linkage::Local };
        let poll_func = self
            .ctx
            .get_or_declare_func(self.module, &poll_sym, poll_sig.clone(), poll_linkage, Visibility::Default);
        if self.module.funcs[poll_func.index()].body.is_none() {
            let poll_abi = std::sync::Arc::new(FnAbi {
                can_unwind: true,
                func: poll_func,
                args: poll_args,
                ret: poll_ret_pass,
                sig: poll_sig,
                arg_casts: Vec::new(),
                ret_cast: Vec::new(),
            });
            let subst_clone = self.subst.clone();
            let body = {
                let mut child = Lower::instance(self.world, self.src, self.t, self.module, self.ctx, poll_abi, subst_clone)?;
                child.ret_ty = output_ty;
                child.lower_async_poll_body(self.t.body, frame.clone(), poll_ty, poll_ret_pass, ready_v, pending_v, false)?
            };
            self.module.funcs[poll_func.index()].linkage = poll_linkage;
            self.module.funcs[poll_func.index()].body = Some(body);
            if nanorust_ir::verify_function(self.module, poll_func).is_err() {
                self.module.funcs[poll_func.index()].body = None;
                return unsupported("async value live across await", self.t.body);
            }
        }

        let abi = self.abi.clone();
        self.entry_params.clear();
        self.entry_params.extend_from_slice(self.b.block_params(self.b.entry_block()));
        let mut next = 0usize;
        if self.ret_pass == Pass::Indirect {
            self.sret = Some(self.entry_params[0]);
            next = 1;
        }
        let slot = if self.ret_pass == Pass::Indirect {
            self.sret.expect("sret")
        } else {
            self.slot(frame.size.max(1), frame.align.max(1))?
        };
        let zero32 = self.b.iconst(Type::I32, 0);
        self.b.store(MemFlags::aligned(4), zero32, slot, 0);
        let flags_addr = self.ptr_add(slot, frame.flags_off);
        let zero8 = self.b.iconst(Type::I8, 0);
        let flags_sz = self.b.iconst(Type::I64, frame.flags_len as u128);
        self.b.memset(flags_addr, zero8, flags_sz);
        self.param_nodes.clear();
        self.param_nodes.extend_from_slice(&self.t.params);
        let param_count = self.param_nodes.len();
        let mut next_param_local = 0usize;
        for index in 0..param_count {
            let node = self.param_nodes[index];
            let ty = self.node_ty(node);
            let value = match abi.args[index] {
                Pass::Ignore => V::Zst,
                Pass::Direct => {
                    next += 1;
                    V::Scalar(self.entry_params[next - 1])
                }
                Pass::Pair => {
                    next += 2;
                    V::Pair(self.entry_params[next - 2], self.entry_params[next - 1])
                }
                Pass::Indirect | Pass::IndirectOnStack => {
                    next += 1;
                    V::Mem(self.entry_params[next - 1])
                }
                Pass::Cast => {
                    let parts = abi.arg_casts[index].clone();
                    let values: Vec<Value> = self.entry_params[next..next + parts.len()].to_vec();
                    next += parts.len();
                    let addr = self.cast_slot(ty, &parts)?;
                    for ((offset, _), value) in parts.iter().zip(values) {
                        self.b.store(MemFlags::aligned(1), value, addr, *offset as i32);
                    }
                    V::Mem(addr)
                }
                Pass::Unsupported => return unsupported("parameter passing mode", node),
            };
            if self.src.kind(node) == N::SelfParam {
                let Res::Local(local) = self.t.res(node) else {
                    return unsupported("self parameter", node);
                };
                if let Some(pos) = frame.local_ids.iter().position(|&l| l == local) {
                    let (off, lty) = frame.local_offs[pos];
                    let laddr = self.ptr_add(slot, off);
                    self.store(Place::Mem(laddr, None), value, lty)?;
                }
                next_param_local += 1;
            } else {
                self.store_async_param_pat(node, value, ty, slot, &frame)?;
                next_param_local += 1;
            }
        }
        let _ = next_param_local;
        if self.ret_pass == Pass::Indirect {
            self.b.ret(&[]);
        } else {
            let ret_val = self.canonical_owned(slot, fut_ty)?;
            self.emit_raw_return(ret_val, fut_ty, self.ret_pass, &self.abi.ret_cast.clone())?;
        }
        Ok(())
    }

    fn store_async_param_pat(&mut self, pat: u32, value: V, ty: Ty, slot: Value, frame: &crate::world::AsyncFrameLayout) -> R<()> {
        match self.src.kind(pat) {
            N::PatIdent => {
                if let Res::Local(local) = self.t.res(pat)
                    && let Some(pos) = frame.local_ids.iter().position(|&l| l == local)
                {
                    let (off, lty) = frame.local_offs[pos];
                    let laddr = self.ptr_add(slot, off);
                    self.store(Place::Mem(laddr, None), value, lty)?;
                }
                Ok(())
            }
            N::PatWild => Ok(()),
            N::PatTuple => {
                let place = self.spill(value, ty)?;
                let elems = self.world.tys.args_of(ty).to_vec();
                for (idx, child) in self.src.children(pat).into_iter().enumerate() {
                    if idx < elems.len() {
                        let fp = self.project_field(place, ty, NONE, idx as u32, pat)?;
                        let fv = self.read(fp, elems[idx])?;
                        self.store_async_param_pat(child, fv, elems[idx], slot, frame)?;
                    }
                }
                Ok(())
            }
            _ => {
                let saved_locals = self.locals.clone();
                for (pos, &lid) in frame.local_ids.iter().enumerate() {
                    let (off, _) = frame.local_offs[pos];
                    if (lid as usize) < self.locals.len() {
                        self.locals[lid as usize] = Place::Mem(self.ptr_add(slot, off), None);
                        self.local_init[lid as usize] = true;
                    }
                }
                let res = self.bind_irrefutable(pat, value, ty);
                self.locals = saved_locals;
                res
            }
        }
    }

    fn lower_async_block_expr(&mut self, expr: u32, closure_ty: Ty) -> R<V> {
        let id = self.world.tys.a(closure_ty);
        let cargs = self.world.tys.args_small(closure_ty);
        let info = self.world.closures[id as usize].clone();
        let Some(meta) = self.world.async_block_meta.get(&id).cloned() else {
            return unsupported("async block without meta", expr);
        };
        let frame = crate::layout::compute_async_frame(self.world, closure_ty, &meta, &cargs)?;
        let output_ty = frame.output_ty;
        let (poll_ty, fn_sig_ty, ready_v, pending_v, _) = self.async_poll_sig_types(closure_ty, output_ty, expr)?;
        let (poll_sig, poll_args, poll_ret_pass) = fn_abi(self.world, fn_sig_ty)?;
        let poll_sym = self
            .async_poll_symbol_for(closure_ty)
            .ok_or(Error::Unsupported("async block poll symbol", expr))?;
        let poll_func = self
            .ctx
            .get_or_declare_func(self.module, &poll_sym, poll_sig.clone(), Linkage::Local, Visibility::Default);
        if self.module.funcs[poll_func.index()].body.is_none() {
            let poll_abi = std::sync::Arc::new(FnAbi {
                can_unwind: true,
                func: poll_func,
                args: poll_args,
                ret: poll_ret_pass,
                sig: poll_sig,
                arg_casts: Vec::new(),
                ret_cast: Vec::new(),
            });
            let body = {
                let mut child = Lower::instance(self.world, self.src, self.t, self.module, self.ctx, poll_abi, cargs.to_vec())?;
                child.ret_ty = output_ty;
                child.lower_async_poll_body(info.body, frame.clone(), poll_ty, poll_ret_pass, ready_v, pending_v, true)?
            };
            self.module.funcs[poll_func.index()].linkage = Linkage::Local;
            self.module.funcs[poll_func.index()].body = Some(body);
            if nanorust_ir::verify_function(self.module, poll_func).is_err() {
                self.module.funcs[poll_func.index()].body = None;
                return unsupported("async value live across await", expr);
            }
        }
        let slot = self.slot(frame.size.max(1), frame.align.max(1))?;
        let zero32 = self.b.iconst(Type::I32, 0);
        self.b.store(MemFlags::aligned(4), zero32, slot, 0);
        let flags_addr = self.ptr_add(slot, frame.flags_off);
        let zero8 = self.b.iconst(Type::I8, 0);
        let flags_sz = self.b.iconst(Type::I64, frame.flags_len as u128);
        self.b.memset(flags_addr, zero8, flags_sz);
        for (idx, cap) in info.captures.iter().enumerate() {
            let (off, cap_ty) = frame.local_offs[idx];
            let faddr = self.ptr_add(slot, off);
            let outer_ty = self.sub(self.t.locals[cap.local as usize].ty);
            let place = self.locals[cap.local as usize];
            match cap.mode {
                CaptureMode::ByRef | CaptureMode::ByMutRef => {
                    let ptr = self.place_addr(place, outer_ty, expr)?;
                    let cap_val = match place {
                        Place::Mem(_, Some(meta_v)) => V::Pair(ptr, meta_v),
                        _ => V::Scalar(ptr),
                    };
                    self.store(Place::Mem(faddr, None), cap_val, cap_ty)?;
                }
                CaptureMode::ByValue => {
                    let val = self.read(place, outer_ty)?;
                    if self.needs_drop(outer_ty)? {
                        self.mark_moved_local(cap.local);
                    }
                    self.store(Place::Mem(faddr, None), val, cap_ty)?;
                }
            }
        }
        self.canonical_owned(slot, closure_ty)
    }

    #[allow(clippy::too_many_arguments)]
    fn lower_async_poll_body(
        mut self,
        body_node: u32,
        frame: std::sync::Arc<crate::world::AsyncFrameLayout>,
        poll_ty: Ty,
        poll_pass: Pass,
        ready_v: u32,
        pending_v: u32,
        is_block: bool,
    ) -> R<nanorust_ir::Body> {
        self.scan_addr_taken();
        self.check_drops()?;
        let params: Vec<Value> = self.b.block_params(self.b.entry_block()).to_vec();
        let mut next = 0usize;
        if poll_pass == Pass::Indirect {
            self.sret = Some(params[0]);
            next = 1;
        }
        let self_ptr = params[next];
        let cx_ptr = params[next + 1];
        let body_first = self.src.first(body_node);
        let mut local_addrs = FastMap::default();
        for (pos, &lid) in frame.local_ids.iter().enumerate() {
            let Some(&(off, lty)) = frame.local_offs.get(pos) else {
                break;
            };
            let laddr = self.ptr_add(self_ptr, off);
            local_addrs.insert(lid, laddr);
            if (lid as usize) < self.locals.len() {
                let (sz, _, _) = self.lay_basic(lty)?;
                self.locals[lid as usize] = if sz == 0 { Place::Zst } else { Place::Mem(laddr, None) };
                let is_param = if is_block {
                    pos < frame.param_count
                } else {
                    self.t.locals[lid as usize].node < body_first
                };
                if is_param {
                    self.local_init[lid as usize] = true;
                }
            }
        }
        if is_block {
            let cap_count = frame.param_count.min(frame.local_ids.len()).min(frame.local_offs.len());
            for pos in 0..cap_count {
                let lid = frame.local_ids[pos];
                let (off, cap_ty) = frame.local_offs[pos];
                let outer_ty = self.sub(self.t.locals[lid as usize].ty);
                if cap_ty != outer_ty && self.world.tys.kind(cap_ty).is_ref() {
                    let faddr = self.ptr_add(self_ptr, off);
                    let ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), faddr, 0);
                    let (sz, _, _) = self.lay_basic(outer_ty)?;
                    self.locals[lid as usize] = if sz == 0 { Place::Zst } else { Place::Mem(ptr, None) };
                    local_addrs.insert(lid, ptr);
                }
            }
        }
        let mut await_map = FastMap::default();
        let mut await_meta = Vec::with_capacity(frame.await_offs.len());
        let mut resume_bbs = Vec::with_capacity(frame.await_offs.len());
        for (idx, &(aexpr, ainner, aoff, afut, aout)) in frame.await_offs.iter().enumerate() {
            await_map.insert(aexpr, idx);
            let faddr = self.ptr_add(self_ptr, aoff);
            await_meta.push((aexpr, ainner, faddr, afut, aout));
            resume_bbs.push(self.b.create_block());
        }
        let mut extra_addrs = FastMap::default();
        for (&enode, &(eoff, _)) in &frame.extra_offs {
            extra_addrs.insert(enode, self.ptr_add(self_ptr, eoff));
        }
        let flags_base = self.ptr_add(self_ptr, frame.flags_off);
        let start_bb = self.b.create_block();
        let trap_bb = self.b.create_block();
        let state_val = self.b.load(Type::I32, MemFlags::aligned(4), self_ptr, 0);
        let mut cur_else = trap_bb;
        for (idx, &rbb) in resume_bbs.iter().enumerate().rev() {
            let check_bb = self.b.create_block();
            self.b.switch_to_block(check_bb);
            let target = self.b.iconst(Type::I32, (idx + 1) as u128);
            let eq = self.b.icmp(IntCC::Eq, state_val, target);
            self.b.brif(eq, rbb, &[], cur_else, &[]);
            cur_else = check_bb;
        }
        let entry = self.b.entry_block();
        self.b.switch_to_block(entry);
        let z0 = self.b.iconst(Type::I32, 0);
        let is_start = self.b.icmp(IntCC::Eq, state_val, z0);
        self.b.brif(is_start, start_bb, &[], cur_else, &[]);

        self.b.switch_to_block(trap_bb);
        self.b.trap();

        self.b.switch_to_block(start_bb);
        let poll_ret_cast = self.abi.ret_cast.clone();
        let flags_len = frame.flags_len;
        self.async_cx = Some(Box::new(AsyncLowerCx {
            self_ptr,
            cx_ptr,
            poll_ty,
            poll_pass,
            poll_ret_cast,
            ready_v,
            pending_v,
            local_addrs,
            await_map,
            await_meta,
            resume_bbs,
            extra_addrs,
            flags_base,
            flags_len,
            next_flag: 0,
            flag_offs: FastMap::default(),
        }));
        for (pos, &lid) in frame.local_ids.iter().enumerate() {
            let is_param = if is_block {
                pos < frame.param_count
            } else {
                (lid as usize) < self.t.locals.len() && self.t.locals[lid as usize].node < body_first
            };
            if !is_param {
                continue;
            }
            let Some(&(_, lty)) = frame.local_offs.get(pos) else {
                break;
            };
            let is_by_val = !is_block || lty == self.sub(self.t.locals[lid as usize].ty);
            if is_by_val
                && self.needs_drop(lty)?
                && let Some(&addr) = self.async_cx.as_ref().unwrap().local_addrs.get(&lid)
            {
                let flag = self.alloc_flag(1);
                if (lid as usize) >= self.flags.len() {
                    self.flags.resize(lid as usize + 1, None);
                }
                self.flags[lid as usize] = Some(flag);
                self.scopes.push_item(Owned::Local {
                    addr,
                    flag,
                    ty: lty,
                    local: lid,
                });
            }
        }
        let value = self.lower_block(body_node)?;
        if !self.dead() {
            let ty = self.node_ty(body_node);
            let value = self.apply_value_adj(body_node, value, ty)?;
            self.emit_return(value)?;
        }
        self.b.seal_all_blocks();
        Ok(self.b.finish())
    }

    fn lower_await_expr(&mut self, expr: u32, out_ty: Ty) -> R<V> {
        let Some((
            idx,
            inner,
            fut_addr,
            fut_ty,
            resume_bb,
            self_ptr,
            cx_ptr,
            outer_poll_ty,
            outer_poll_pass,
            outer_ret_cast,
            outer_pending_v,
        )) = self.async_cx.as_ref().and_then(|acx| {
            let &idx = acx.await_map.get(&expr)?;
            let (_, inner, fut_addr, fut_ty, _) = acx.await_meta[idx];
            Some((
                idx,
                inner,
                fut_addr,
                fut_ty,
                acx.resume_bbs[idx],
                acx.self_ptr,
                acx.cx_ptr,
                acx.poll_ty,
                acx.poll_pass,
                acx.poll_ret_cast.clone(),
                acx.pending_v,
            ))
        })
        else {
            return unsupported("await outside async body", expr);
        };
        let fut_val = self.operand(inner)?;
        if self.dead() {
            return Ok(V::Zst);
        }
        self.store(Place::Mem(fut_addr, None), fut_val, fut_ty)?;
        let st_val = self.b.iconst(Type::I32, (idx + 1) as u128);
        self.b.store(MemFlags::aligned(4), st_val, self_ptr, 0);
        self.b.jump(resume_bb, &[]);

        self.b.switch_to_block(resume_bb);
        let (inner_poll_ty, _, inner_ready_v, _, _) = self.async_poll_sig_types(fut_ty, out_ty, expr)?;
        let poll_res = self.emit_poll_future(fut_addr, fut_ty, cx_ptr, inner_poll_ty, out_ty, expr)?;
        if self.dead() {
            return Ok(V::Zst);
        }
        let poll_place = self.spill(poll_res, inner_poll_ty)?;
        let ready_bb = self.b.create_block();
        let pending_bb = self.b.create_block();
        if let Some(is_ready) = self.variant_test(poll_place, inner_poll_ty, inner_ready_v)? {
            self.b.brif(is_ready, ready_bb, &[], pending_bb, &[]);
        } else {
            self.b.jump(ready_bb, &[]);
        }
        self.b.switch_to_block(pending_bb);
        let pend_val = self.construct(outer_poll_ty, outer_pending_v, &[])?;
        self.emit_raw_return(pend_val, outer_poll_ty, outer_poll_pass, &outer_ret_cast)?;

        self.b.switch_to_block(ready_bb);
        let out_place = self.project_field_any(poll_place, inner_poll_ty, inner_ready_v, 0, expr)?;
        let out_val = self.read(out_place, out_ty)?;
        if self.needs_drop(fut_ty)? {
            let held_out = match out_val {
                V::Mem(a) => {
                    let lay = self.lay(out_ty)?;
                    let copy = self.slot(lay.size.max(1), lay.align)?;
                    let len = self.b.iconst(Type::I64, lay.size as u128);
                    self.b.memcpy(copy, a, len);
                    V::Mem(copy)
                }
                other => other,
            };
            self.drop_glue(fut_addr, fut_ty, None)?;
            return Ok(held_out);
        }
        Ok(out_val)
    }

    pub(super) fn emit_poll_future(&mut self, fut_addr: Value, fut_ty: Ty, cx_ptr: Value, poll_ty: Ty, out_ty: Ty, expr: u32) -> R<V> {
        let fut_ty = self.world.normalize_deep(fut_ty);
        if self.is_local_async_future(fut_ty) {
            let abi = self.ensure_async_poll_abi(fut_ty, expr)?;
            let ref_mut = self.world.tys.reference(fut_ty, true);
            let cx_ref = self.world.tys.reference(Tys::UNIT, true);
            return self.call_args(&abi, &[(V::Scalar(fut_addr), ref_mut), (V::Scalar(cx_ptr), cx_ref)], poll_ty);
        }
        let fk = self.world.tys.kind(fut_ty);
        if fk == K::Adt {
            let adt = self.world.tys.a(fut_ty);
            let p = self.world.path_small(adt);
            if p == "core::future::ready::Ready" {
                let Some(opt_def) = self.world.prelude_def("Option", true) else {
                    return unsupported("Option for Ready::poll", expr);
                };
                let _ = self.world.load_adt(opt_def);
                let opt_ty = self.world.tys.adt(opt_def, &[out_ty]);
                let some_v = self
                    .adt_variant_by_name(opt_def, "Some")
                    .ok_or(Error::Unsupported("Option::Some", expr))?;
                let out_place = self.project_field_any(Place::Mem(fut_addr, None), opt_ty, some_v, 0, expr)?;
                let val = self.read(out_place, out_ty)?;
                let (_, _, ready_v, _, _) = self.async_poll_sig_types(fut_ty, out_ty, expr)?;
                return self.construct(poll_ty, ready_v, &[val]);
            }
            if p == "core::future::poll_fn::PollFn" {
                let f_ty = self.world.tys.arg(fut_ty, 0);
                let cx_ref = if let Some(cx_def) = self
                    .world
                    .path_def("core::task::wake::Context")
                    .or_else(|| self.world.path_def("core::task::Context"))
                {
                    let pc = self.world.def_params[cx_def as usize];
                    let ca: Vec<Ty> = (0..pc).map(|_| self.world.tys.intern(K::Region, 0, 0, &[])).collect();
                    let ct = self.world.tys.adt(cx_def, &ca);
                    self.world.tys.reference(ct, true)
                } else {
                    self.world.tys.reference(Tys::UNIT, true)
                };
                return self.call_callable_val_with_pad(V::Mem(fut_addr), f_ty, &[(V::Scalar(cx_ptr), cx_ref)], poll_ty, None, expr);
            }
            if p.ends_with("::Pin") && self.world.tys.args_of(fut_ty).len() == 1 {
                let inner_ptr_ty = self.world.normalize_deep(self.world.tys.arg(fut_ty, 0));
                let ipk = self.world.tys.kind(inner_ptr_ty);
                let target_ty = if ipk.is_ref() {
                    Some(self.world.normalize_deep(self.world.tys.inner(inner_ptr_ty)))
                } else if ipk == K::Adt
                    && self.world.lang_def("owned_box") == Some(self.world.tys.a(inner_ptr_ty))
                    && !self.world.tys.args_of(inner_ptr_ty).is_empty()
                {
                    Some(self.world.normalize_deep(self.world.tys.arg(inner_ptr_ty, 0)))
                } else {
                    None
                };
                if let Some(target_ty) = target_ty {
                    if self.world.tys.kind(target_ty) == K::Dyn {
                        let data_ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), fut_addr, 0);
                        let vtable_ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), fut_addr, 8);
                        return self.emit_dyn_future_poll(data_ptr, vtable_ptr, cx_ptr, poll_ty, expr);
                    }
                    let target_ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), fut_addr, 0);
                    return self.emit_poll_future(target_ptr, target_ty, cx_ptr, poll_ty, out_ty, expr);
                }
            }
        }
        if fk.is_ref() {
            let target_ty = self.world.normalize_deep(self.world.tys.inner(fut_ty));
            if self.world.tys.kind(target_ty) == K::Dyn {
                let data_ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), fut_addr, 0);
                let vtable_ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), fut_addr, 8);
                return self.emit_dyn_future_poll(data_ptr, vtable_ptr, cx_ptr, poll_ty, expr);
            }
            let target_ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), fut_addr, 0);
            return self.emit_poll_future(target_ptr, target_ty, cx_ptr, poll_ty, out_ty, expr);
        }
        if fk == K::Adt {
            let adt_def = self.world.tys.a(fut_ty);
            if self.world.ext.def_src.contains_key(&adt_def) {
                let cargs = self.world.tys.args_of(fut_ty).to_vec();
                let ctuple = self.world.tys.tuple(&cargs);
                if self.world.ext_mono(adt_def, ctuple).is_some() {
                    let abi = self.abi_for(adt_def, ctuple, expr)?;
                    let ref_mut = self.world.tys.reference(fut_ty, true);
                    let cx_ref = self.world.tys.reference(Tys::UNIT, true);
                    return self.call_args(&abi, &[(V::Scalar(fut_addr), ref_mut), (V::Scalar(cx_ptr), cx_ref)], poll_ty);
                }
            }
        }
        let Some(fut_trait) = self
            .world
            .lang_def("future_trait")
            .or_else(|| self.world.path_def("core::future::future::Future"))
            .or_else(|| self.world.path_def("core::future::Future"))
        else {
            return unsupported("Future trait", expr);
        };
        let Some(poll_method) = self.world.trait_method(fut_trait, "poll") else {
            return unsupported("Future::poll method", expr);
        };
        let args = self.world.tys.tuple(&[fut_ty]);
        let abi = self.abi_for(poll_method, args, expr)?;
        let ref_mut = self.world.tys.reference(fut_ty, true);
        let cx_ref = self.world.tys.reference(Tys::UNIT, true);
        self.call_args(&abi, &[(V::Scalar(fut_addr), ref_mut), (V::Scalar(cx_ptr), cx_ref)], poll_ty)
    }

    fn emit_dyn_future_poll(&mut self, data_ptr: Value, vtable_ptr: Value, cx_ptr: Value, poll_ty: Ty, expr: u32) -> R<V> {
        let fn_ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), vtable_ptr, 24);
        let ref_unit = self.world.tys.reference(Tys::UNIT, true);
        let fn_sig_ty = self.world.tys.fn_ptr(&[ref_unit, ref_unit, poll_ty], 0);
        let (sig, _, ret_pass) = fn_abi(self.world, fn_sig_ty)?;
        let sig_id = self.module.add_sig(sig.clone());
        let ret_types = sig.return_types();
        let res = match ret_pass {
            Pass::Indirect => {
                let lay = self.lay(poll_ty)?;
                let sret = self.slot(lay.size.max(1), lay.align)?;
                self.b.call_indirect(sig_id, fn_ptr, &[sret, data_ptr, cx_ptr], &[]);
                V::Mem(sret)
            }
            Pass::Direct => {
                let out = self.b.call_indirect(sig_id, fn_ptr, &[data_ptr, cx_ptr], &ret_types)[0];
                V::Scalar(out)
            }
            Pass::Pair => {
                let out = self.b.call_indirect(sig_id, fn_ptr, &[data_ptr, cx_ptr], &ret_types);
                V::Pair(out[0], out[1])
            }
            Pass::Ignore => {
                self.b.call_indirect(sig_id, fn_ptr, &[data_ptr, cx_ptr], &[]);
                V::Zst
            }
            _ => return unsupported("dyn Future::poll return pass", expr),
        };
        Ok(res)
    }

    fn emit_async_drop_glue(&mut self, addr: Value, ty: Ty, state: &mut stdlib::DropState) -> R<()> {
        let frame = match self.world.tys.kind(ty) {
            K::Adt => {
                let def = self.world.tys.a(ty);
                let args = self.world.tys.args_of(ty).to_vec();
                let Some(meta) = self.world.async_meta.get(&def).cloned() else {
                    return Ok(());
                };
                crate::layout::compute_async_frame(self.world, ty, &meta, &args)?
            }
            K::Closure => {
                let id = self.world.tys.a(ty);
                let args = self.world.tys.args_of(ty).to_vec();
                let Some(meta) = self.world.async_block_meta.get(&id).cloned() else {
                    return Ok(());
                };
                crate::layout::compute_async_frame(self.world, ty, &meta, &args)?
            }
            _ => return Ok(()),
        };
        let st = self.b.load(Type::I32, MemFlags::aligned(4), addr, 0);
        let done_val = self.b.iconst(Type::I32, u32::MAX as u128);
        let is_done = self.b.icmp(IntCC::Eq, st, done_val);
        let drop_bb = self.b.create_block();
        let end_bb = self.b.create_block();
        self.b.brif(is_done, end_bb, &[], drop_bb, &[]);

        self.b.switch_to_block(drop_bb);
        self.b.store(MemFlags::aligned(4), done_val, addr, 0);
        state.depth += 1;
        for (idx, &(_, _, aoff, afut, _)) in frame.await_offs.iter().enumerate() {
            if self.needs_drop(afut)? {
                let target = self.b.iconst(Type::I32, (idx + 1) as u128);
                let eq = self.b.icmp(IntCC::Eq, st, target);
                let df_bb = self.b.create_block();
                let next_bb = self.b.create_block();
                self.b.brif(eq, df_bb, &[], next_bb, &[]);
                self.b.switch_to_block(df_bb);
                let faddr = self.ptr_add(addr, aoff);
                self.drop_glue_depth(faddr, afut, state)?;
                if !self.dead() {
                    self.b.jump(next_bb, &[]);
                }
                self.b.switch_to_block(next_bb);
            }
        }
        let z0 = self.b.iconst(Type::I32, 0);
        let is_init_state = self.b.icmp(IntCC::Eq, st, z0);
        let drop_params_bb = self.b.create_block();
        self.b.brif(is_init_state, drop_params_bb, &[], end_bb, &[]);
        self.b.switch_to_block(drop_params_bb);
        for &(off, lty) in frame.local_offs.iter().take(frame.param_count) {
            if self.needs_drop(lty)? {
                let laddr = self.ptr_add(addr, off);
                self.drop_glue_depth(laddr, lty, state)?;
            }
        }
        state.depth -= 1;
        if !self.dead() {
            self.b.jump(end_bb, &[]);
        }
        self.b.switch_to_block(end_bb);
        Ok(())
    }

    fn try_eval_generic_assoc_const(&mut self, cdef: u32, nargs: Ty, depth: u32) -> Option<ConstVal> {
        if depth > 16 || self.world.kind(cdef) != DefKind::AssocConst {
            return None;
        }
        if let Some(v) = self.world.const_values.get(&cdef) {
            return Some(v.clone());
        }
        let cnode = self.world.def_node[cdef as usize];
        if cnode == NONE || (cnode as usize) >= self.src.ast.kind.len() || self.src.kind(cnode) != N::ItemConst {
            return None;
        }
        let rhs = self
            .src
            .children(cnode)
            .into_iter()
            .find(|&c| self.src.kind(c).category() == nanorust_syntax::Category::Expr)?;
        let parent = self.world.def_parent[cdef as usize];
        let subst_args: Vec<Ty> = if !nargs.is_none() && !self.world.tys.args_of(nargs).is_empty() {
            self.world.tys.args_of(nargs).to_vec()
        } else {
            self.subst.clone()
        };
        self.eval_generic_const_node(rhs, parent, &subst_args, depth + 1)
    }

    fn eval_generic_const_node(&mut self, node: u32, impl_def: u32, subst_args: &[Ty], depth: u32) -> Option<ConstVal> {
        if depth > 24 {
            return None;
        }
        match self.src.kind(node) {
            N::ExprParen => {
                let inner = *self.src.children(node).first()?;
                self.eval_generic_const_node(inner, impl_def, subst_args, depth + 1)
            }
            N::ExprLit => {
                let tok = self.src.lo(node);
                match self.src.tok(tok) {
                    T::Int => Some(ConstVal::Int(crate::check::parse_int(self.src.text(tok))?)),
                    T::KwTrue => Some(ConstVal::Bool(true)),
                    T::KwFalse => Some(ConstVal::Bool(false)),
                    _ => None,
                }
            }
            N::ExprUnary => {
                let inner = *self.src.children(node).first()?;
                let v = self.eval_generic_const_node(inner, impl_def, subst_args, depth + 1)?;
                match (self.src.tok(self.src.lo(node)), v) {
                    (T::Minus, ConstVal::Int(n)) => Some(ConstVal::Int(n.wrapping_neg())),
                    (T::Bang, ConstVal::Int(n)) => Some(ConstVal::Int(!n)),
                    (T::Bang, ConstVal::Bool(b)) => Some(ConstVal::Bool(!b)),
                    _ => None,
                }
            }
            N::ExprCast => {
                let kids = self.src.children(node);
                if kids.len() < 2 {
                    return None;
                }
                let ConstVal::Int(raw) = self.eval_generic_const_node(kids[0], impl_def, subst_args, depth + 1)? else {
                    return None;
                };
                let ty_node = kids[1];
                if self.src.kind(ty_node) == N::TyPath
                    && let Some(&p) = self.src.children(ty_node).first()
                {
                    let segs = crate::collect::segments(&self.src, p);
                    if segs.len() == 1
                        && let Some(k) = K::from_prim_name(crate::collect::seg_name(&self.src, segs[0]))
                        && k.is_int()
                    {
                        let bits = k.int_bytes() * 8;
                        let masked = if k.is_signed() {
                            match bits {
                                8 => (raw as i8) as i128 as u128,
                                16 => (raw as i16) as i128 as u128,
                                32 => (raw as i32) as i128 as u128,
                                64 => (raw as i64) as i128 as u128,
                                _ => raw,
                            }
                        } else if bits == 128 {
                            raw
                        } else {
                            raw & ((1u128 << bits) - 1)
                        };
                        return Some(ConstVal::Int(masked));
                    }
                }
                Some(ConstVal::Int(raw))
            }
            N::ExprBinary => {
                let kids = self.src.children(node);
                if kids.len() < 2 {
                    return None;
                }
                let ConstVal::Int(a) = self.eval_generic_const_node(kids[0], impl_def, subst_args, depth + 1)? else {
                    return None;
                };
                let ConstVal::Int(b) = self.eval_generic_const_node(kids[1], impl_def, subst_args, depth + 1)? else {
                    return None;
                };
                let mut op = String::new();
                for t in self.src.hi(kids[0])..self.src.lo(kids[1]) {
                    op.push_str(self.src.text(t));
                }
                let out = match op.as_str() {
                    "+" => a.wrapping_add(b),
                    "-" => a.wrapping_sub(b),
                    "*" => a.wrapping_mul(b),
                    "/" if b != 0 => a / b,
                    "%" if b != 0 => a % b,
                    "<<" => a.wrapping_shl(b as u32),
                    ">>" => a.wrapping_shr(b as u32),
                    "&" => a & b,
                    "|" => a | b,
                    "^" => a ^ b,
                    _ => return None,
                };
                Some(ConstVal::Int(out))
            }
            N::ExprPath => {
                let path = *self.src.children(node).first()?;
                let segs = crate::collect::segments(&self.src, path);
                if segs.len() == 2 {
                    let p0 = crate::collect::seg_name(&self.src, segs[0]);
                    let p1 = crate::collect::seg_name(&self.src, segs[1]);
                    let sym1 = self.world.syms.intern(p1);
                    if p0 == "Self" {
                        if let Some(&item) = self.world.impl_items.get(&(impl_def, sym1))
                            && self.world.kind(item) == DefKind::AssocConst
                        {
                            let nargs = self.world.tys.tuple(subst_args);
                            return self.try_eval_generic_assoc_const(item, nargs, depth + 1);
                        }
                    } else if let Some(pk) = K::from_prim_name(p0)
                        && let Some((_, val)) = crate::collect::prim_assoc_const(pk, p1)
                    {
                        return Some(val);
                    } else {
                        let impl_node = self.world.def_node[impl_def as usize];
                        let mut p_idx: Option<usize> = None;
                        if impl_node != NONE && (impl_node as usize) < self.src.ast.kind.len() {
                            for c in self.src.children(impl_node) {
                                if self.src.kind(c) == N::Generics {
                                    let mut idx = 0usize;
                                    for gp in self.src.children(c) {
                                        match self.src.kind(gp) {
                                            N::LifetimeParam => idx += 1,
                                            N::TypeParam | N::ConstParam => {
                                                if let Some(tok) = self.src.first_ident(gp)
                                                    && self.src.ident(tok) == p0
                                                {
                                                    p_idx = Some(idx);
                                                    break;
                                                }
                                                idx += 1;
                                            }
                                            _ => {}
                                        }
                                    }
                                }
                            }
                        }
                        if let Some(idx) = p_idx
                            && let Some(&concrete_ty) = subst_args.get(idx)
                        {
                            if let Some((_, val)) = crate::collect::prim_assoc_const(self.world.tys.kind(concrete_ty), p1) {
                                return Some(val);
                            }
                            let mut picked: Option<(u32, u32)> = None;
                            for (&imp, &imp_self) in self.world.impl_self.iter() {
                                if imp_self == concrete_ty
                                    && let Some(&item) = self.world.impl_items.get(&(imp, sym1))
                                    && self.world.kind(item) == DefKind::AssocConst
                                    && self.world.const_values.contains_key(&item)
                                    && picked.is_none_or(|(bimp, _)| imp < bimp)
                                {
                                    picked = Some((imp, item));
                                }
                            }
                            if let Some((_, item)) = picked {
                                return self.world.const_values.get(&item).cloned();
                            }
                        }
                    }
                }
                None
            }
            _ => None,
        }
    }

    fn try_lower_promoted_fn_const(&mut self, cdef: u32, nargs: Ty, ty: Ty, expr: u32) -> R<Option<V>> {
        if self.world.tys.kind(ty) != K::Ref {
            return Ok(None);
        }
        let inner = self.world.tys.inner(ty);
        if self.world.tys.kind(inner) != K::Adt {
            return Ok(None);
        }
        let adt = self.world.tys.a(inner);
        let _ = self.world.load_adt(adt);
        let fields = &self.world.def_fields[adt as usize];
        if fields.len() != 1 || self.world.tys.kind(fields[0].ty) != K::FnPtr {
            return Ok(None);
        }
        let mut cnode = self.world.def_node[cdef as usize];
        if cnode == NONE || (cnode as usize) >= self.src.ast.kind.len() || self.src.kind(cnode) != N::ItemConst {
            let want_name = self.world.name(cdef).to_string();
            cnode = NONE;
            for n in 0..self.src.ast.kind.len() as u32 {
                if self.src.kind(n) == N::ItemConst
                    && let Some(tok) = self.src.keyword_ident(n, T::KwConst)
                    && self.src.ident(tok) == want_name
                {
                    cnode = n;
                    break;
                }
            }
            if cnode == NONE {
                return Ok(None);
            }
        }
        let Some(rhs) = self
            .src
            .children(cnode)
            .into_iter()
            .find(|&c| self.src.kind(c).category() == nanorust_syntax::Category::Expr)
        else {
            return Ok(None);
        };
        if self.src.kind(rhs) != N::ExprRef {
            return Ok(None);
        }
        let Some(&ref_inner) = self.src.children(rhs).first() else {
            return Ok(None);
        };
        if self.src.kind(ref_inner) != N::ExprCall {
            return Ok(None);
        }
        let call_ch = self.src.children(ref_inner);
        if call_ch.len() != 2 || self.src.kind(call_ch[1]) != N::ExprPath {
            return Ok(None);
        }
        let path_node = self.src.children(call_ch[1])[0];
        let segs = crate::collect::segments(&self.src, path_node);
        let Some(&last_seg) = segs.last() else {
            return Ok(None);
        };
        let fn_name = crate::collect::seg_name(&self.src, last_seg);
        let Some(fn_sym) = self.world.syms.get(fn_name) else {
            return Ok(None);
        };
        let mut found_fn = None;
        for start_scope in [self.world.def_parent[cdef as usize], self.world.def_parent[self.t.def as usize]] {
            let mut scope = start_scope;
            while scope != NONE && found_fn.is_none() {
                if let Some(&d) = self.world.values_ns.get(&(scope, fn_sym))
                    && matches!(self.world.kind(d), DefKind::Fn | DefKind::AssocFn)
                {
                    found_fn = Some(d);
                    break;
                }
                let p = self.world.def_parent[scope as usize];
                if p == scope {
                    break;
                }
                scope = p;
            }
        }
        let Some(fn_def) = found_fn else {
            return Ok(None);
        };
        let fn_pcount = self.world.def_params[fn_def as usize] as usize;
        let fn_args = if fn_pcount == 0 {
            Tys::UNIT
        } else if !nargs.is_none() && self.world.tys.args_of(nargs).len() == fn_pcount {
            nargs
        } else if self.subst.len() >= fn_pcount {
            self.world.tys.tuple(&self.subst[..fn_pcount])
        } else {
            return Ok(None);
        };
        let abi = self.abi_for(fn_def, fn_args, expr)?;
        let gname = format!("__front_const_{cdef}_{:016x}", self.stable_ty_hash(fn_args));
        let did = self.module.declare_data(Data {
            name: gname,
            linkage: Linkage::Local,
            visibility: Visibility::Default,
            mutable: false,
            tls: false,
            align: 8,
            section: None,
            init: Some(DataInit::Bytes {
                bytes: vec![0u8; 8],
                relocs: vec![Reloc {
                    offset: 0,
                    target: SymbolRef::Func(abi.func),
                    addend: 0,
                }],
            }),
        });
        Ok(Some(V::Scalar(self.b.data_addr(did, 0))))
    }

    fn lower_closure_expr(&mut self, expr: u32, closure_ty: Ty) -> R<V> {
        let id = self.world.tys.a(closure_ty);
        if (id as usize) < self.world.closures.len() && self.world.closures[id as usize].kind == crate::world::ClosureKind::Async {
            return self.lower_async_block_expr(expr, closure_ty);
        }
        let cargs = self.world.tys.args_small(closure_ty);
        let _ = self.ensure_closure_fn(id, &cargs, expr)?;
        let captures = self.world.closures[id as usize].captures.clone();
        if captures.is_empty() {
            return Ok(V::Zst);
        }
        let lay = self.lay(closure_ty)?;
        if lay.size == 0 {
            return Ok(V::Zst);
        }
        let addr = self.slot(lay.size, lay.align)?;
        for (idx, cap) in captures.iter().enumerate() {
            let off = lay.offsets[idx];
            let faddr = if off == 0 {
                addr
            } else {
                let o = self.b.iconst(Type::Ptr, off as u128);
                self.b.binary(BinaryOp::Iadd, addr, o)
            };
            let outer_ty = self.sub(self.t.locals[cap.local as usize].ty);
            let sub_cap = self.world.subst_ty(cap.ty, &cargs);
            let cap_ty = self.world.normalize_deep(sub_cap);
            let place = self.locals[cap.local as usize];
            match cap.mode {
                CaptureMode::ByRef | CaptureMode::ByMutRef => {
                    let ptr = self.place_addr(place, outer_ty, expr)?;
                    let cap_val = match place {
                        Place::Mem(_, Some(meta)) => V::Pair(ptr, meta),
                        _ => V::Scalar(ptr),
                    };
                    self.store(Place::Mem(faddr, None), cap_val, cap_ty)?;
                }
                CaptureMode::ByValue => {
                    let val = self.read(place, outer_ty)?;
                    if self.needs_drop(outer_ty)? {
                        self.mark_moved_local(cap.local);
                    }
                    self.store(Place::Mem(faddr, None), val, cap_ty)?;
                }
            }
        }
        self.canonical_owned(addr, closure_ty)
    }

    fn call_callable_val(&mut self, callee_val: V, callee_ty: Ty, arg_vals: &[(V, Ty)], ret_ty: Ty, expr: u32) -> R<V> {
        self.call_callable_val_with_pad(callee_val, callee_ty, arg_vals, ret_ty, None, expr)
    }

    pub(super) fn call_callable_val_with_pad(
        &mut self,
        callee_val: V,
        callee_ty: Ty,
        arg_vals: &[(V, Ty)],
        ret_ty: Ty,
        pad_override: Option<Block>,
        expr: u32,
    ) -> R<V> {
        match self.world.tys.kind(callee_ty) {
            K::Closure => {
                let lay = self.lay(callee_ty)?;
                let place = if lay.size == 0 {
                    let slot = self.slot(1, 1)?;
                    Place::Mem(slot, None)
                } else if let V::Mem(addr) = callee_val {
                    Place::Mem(addr, None)
                } else {
                    let slot = self.slot(lay.size, lay.align)?;
                    self.store(Place::Mem(slot, None), callee_val, callee_ty)?;
                    Place::Mem(slot, None)
                };
                self.call_closure_place_with_pad(place, callee_ty, arg_vals, pad_override, expr)
            }
            K::FnPtr => self.call_fn_ptr_values_with_pad(callee_val, callee_ty, arg_vals, ret_ty, pad_override, expr),
            K::FnDef => {
                let def = self.world.tys.a(callee_ty);
                if pad_override.is_none()
                    && let Some(v) = self.try_lower_std_call(def, arg_vals, ret_ty, expr)?
                {
                    return Ok(v);
                }
                let fargs = self.world.tys.args_small(callee_ty);
                let args_tuple = self.world.tys.tuple(&fargs);
                let abi = self.abi_for(def, args_tuple, expr)?;
                match pad_override {
                    Some(pad) => self.call_args_with_pad(&abi, arg_vals, ret_ty, Some(pad)),
                    None => self.call_args(&abi, arg_vals, ret_ty),
                }
            }
            _ => unsupported("callable value target", expr),
        }
    }

    fn call_closure_place(&mut self, place: Place, closure_ty: Ty, arg_vals: &[(V, Ty)], expr: u32) -> R<V> {
        self.call_closure_place_with_pad(place, closure_ty, arg_vals, None, expr)
    }

    pub(super) fn call_closure_place_with_pad(
        &mut self,
        place: Place,
        closure_ty: Ty,
        arg_vals: &[(V, Ty)],
        pad_override: Option<Block>,
        expr: u32,
    ) -> R<V> {
        let id = self.world.tys.a(closure_ty);
        let cargs = self.world.tys.args_small(closure_ty);
        let key_ty = self.world.tys.tuple(&cargs);
        let abi = match self.ctx.closure_fns.get(&(id, key_ty)).cloned() {
            Some(abi) => abi,
            None => self.ensure_closure_fn(id, &cargs, expr)?,
        };
        let info_kind = self.world.closures[id as usize].kind;
        let has_env = !self.world.closures[id as usize].captures.is_empty();
        let raw_ret = self.world.subst_ty(self.world.closures[id as usize].ret, &cargs);
        let ret_ty = self.world.normalize_deep(raw_ret);
        let mut call_values: Vec<(V, Ty)> = Vec::with_capacity(arg_vals.len() + 1);
        if has_env {
            match info_kind {
                ClosureKind::Fn => {
                    let ptr = self.place_addr(place, closure_ty, expr)?;
                    let rty = self.world.tys.reference(closure_ty, false);
                    call_values.push((V::Scalar(ptr), rty));
                }
                ClosureKind::FnMut => {
                    let ptr = self.place_addr(place, closure_ty, expr)?;
                    let rty = self.world.tys.reference(closure_ty, true);
                    call_values.push((V::Scalar(ptr), rty));
                }
                ClosureKind::FnOnce | ClosureKind::Async => {
                    let val = self.read(place, closure_ty)?;
                    call_values.push((val, closure_ty));
                }
            }
        }
        call_values.extend_from_slice(arg_vals);
        match pad_override {
            Some(pad) => self.call_args_with_pad(&abi, &call_values, ret_ty, Some(pad)),
            None => self.call_args(&abi, &call_values, ret_ty),
        }
    }

    fn call_fn_ptr_values(&mut self, callee_val: V, callee_ty: Ty, values: &[(V, Ty)], ret_ty: Ty, expr: u32) -> R<V> {
        self.call_fn_ptr_values_with_pad(callee_val, callee_ty, values, ret_ty, None, expr)
    }

    fn call_fn_ptr_values_with_pad(
        &mut self,
        callee_val: V,
        callee_ty: Ty,
        values: &[(V, Ty)],
        ret_ty: Ty,
        pad_override: Option<Block>,
        expr: u32,
    ) -> R<V> {
        let callee_ptr = self.scalar(callee_val, callee_ty)?;
        let ret_lay = self.lay(ret_ty)?;
        let mut params = Vec::new();
        let mut returns = Vec::new();
        let mut ir_args = Vec::new();
        let mut sret_addr = None;
        let ret_pass = if ret_lay.size == 0 || ret_lay.repr == Repr::Uninhabited {
            Pass::Ignore
        } else {
            match ret_lay.repr {
                Repr::Scalar(sc) => {
                    returns.push(Self::abi_param_for_scalar(sc));
                    Pass::Direct
                }
                Repr::Pair(a, b) if a.prim != Prim::I128 && b.prim != Prim::I128 => {
                    returns.push(Self::abi_param_for_scalar(a));
                    returns.push(Self::abi_param_for_scalar(b));
                    Pass::Pair
                }
                _ => {
                    let slot = self.b.create_slot(ret_lay.size as u32, ret_lay.align);
                    let addr = self.b.stack_addr(slot, 0);
                    params.push(AbiParam {
                        ty: Type::Ptr,
                        kind: ParamKind::Sret,
                    });
                    ir_args.push(addr);
                    sret_addr = Some(addr);
                    Pass::Indirect
                }
            }
        };
        for (value, arg_ty) in values {
            let lay = self.lay(*arg_ty)?;
            if lay.size == 0 || lay.repr == Repr::Uninhabited {
                continue;
            }
            match lay.repr {
                Repr::Scalar(sc) => {
                    params.push(Self::abi_param_for_scalar(sc));
                    ir_args.push(self.scalar(*value, *arg_ty)?);
                }
                Repr::Pair(a, b) if a.prim != Prim::I128 && b.prim != Prim::I128 => {
                    params.push(Self::abi_param_for_scalar(a));
                    params.push(Self::abi_param_for_scalar(b));
                    let (va, vb) = self.pair(*value, *arg_ty)?;
                    ir_args.push(va);
                    ir_args.push(vb);
                }
                _ => {
                    let place = self.spill(*value, *arg_ty)?;
                    let addr = self.place_addr(place, *arg_ty, expr)?;
                    params.push(AbiParam::new(Type::Ptr));
                    ir_args.push(addr);
                }
            }
        }
        let sig = Signature {
            call_conv: nanorust_ir::CallConv::C,
            params,
            returns,
            variadic: None,
        };
        let ret_types = sig.return_types();
        let sig_id = self.module.add_sig(sig);
        let pad = match pad_override {
            Some(pad) => Some(pad),
            None => self.cleanup_pad()?,
        };
        let results = match pad {
            Some(pad) => {
                let mut all = Vec::with_capacity(ir_args.len() + 1);
                all.push(callee_ptr);
                all.extend_from_slice(&ir_args);
                let next = self.b.create_block();
                let res = self
                    .b
                    .invoke(nanorust_ir::Callee::Indirect(sig_id), &all, &ret_types, (next, &[]), (pad, &[]));
                self.b.switch_to_block(next);
                res
            }
            None => self.b.call_indirect(sig_id, callee_ptr, &ir_args, &ret_types),
        };
        match ret_pass {
            Pass::Ignore => Ok(V::Zst),
            Pass::Direct => Ok(V::Scalar(results[0])),
            Pass::Pair => Ok(V::Pair(results[0], results[1])),
            Pass::Indirect => Ok(V::Mem(sret_addr.expect("sret"))),
            _ => unsupported("indirect call return mode", expr),
        }
    }

    fn lower_closure_direct_call(&mut self, callee: u32, arg_nodes: &[u32], ret_ty: Ty, expr: u32) -> R<V> {
        let mut values = Vec::new();
        let mut held = Vec::new();
        let (place, cty) = self.adjusted_place(callee)?;
        if self.dead() {
            return Ok(V::Zst);
        }
        for &arg in arg_nodes {
            let arg_ty = self.adjusted_ty(arg);
            let arg_ty = self.coerced_ty(arg, arg_ty);
            let value = self.operand(arg)?;
            if self.dead() {
                return Ok(V::Zst);
            }
            let value = self.hold_arg(value, arg_ty, &mut held)?;
            values.push((value, arg_ty));
        }
        self.release_held(&held);
        let mut call_place = place;
        let mut call_ty = cty;
        loop {
            let inner = if self.world.tys.kind(call_ty).is_ref() {
                self.world.tys.inner(call_ty)
            } else if self.world.tys.kind(call_ty) == K::Adt
                && !self.world.tys.args_of(call_ty).is_empty()
                && ((self.world.def_hash.contains_key(&self.world.tys.a(call_ty))
                    && self.world.def_hash.get(&self.world.tys.a(call_ty)).copied() == self.world.ext.lang.get("owned_box").copied())
                    || self.world.name(self.world.tys.a(call_ty)) == "Box")
            {
                self.world.tys.arg(call_ty, 0)
            } else {
                break;
            };
            if self.world.tys.kind(inner) == K::Dyn {
                let recv_val = self.read(call_place, call_ty)?;
                let (data_ptr, vtable_raw) = self.pair(recv_val, call_ty)?;
                return self.call_dyn_fn_values(inner, data_ptr, vtable_raw, &values, ret_ty, expr);
            }
            let ref_val = self.read(call_place, call_ty)?;
            let ptr = self.scalar(ref_val, call_ty)?;
            call_place = Place::Mem(ptr, None);
            call_ty = inner;
        }
        match self.world.tys.kind(call_ty) {
            K::Dyn => {
                if let Place::Mem(data_ptr, Some(vtable_raw)) = call_place {
                    self.call_dyn_fn_values(call_ty, data_ptr, vtable_raw, &values, ret_ty, expr)
                } else {
                    unsupported("closure call target", expr)
                }
            }
            K::Closure => self.call_closure_place(call_place, call_ty, &values, expr),
            K::FnPtr => {
                let ptr_val = self.read(call_place, call_ty)?;
                self.call_fn_ptr_values(ptr_val, call_ty, &values, ret_ty, expr)
            }
            K::FnDef => {
                let def = self.world.tys.a(call_ty);
                if matches!(self.world.kind(def), DefKind::Struct | DefKind::Variant) && self.world.def_ctor_fn[def as usize] {
                    let vals: Vec<V> = values.iter().map(|&(v, _)| v).collect();
                    return self.construct(ret_ty, def, &vals);
                }
                if let Some(v) = self.try_lower_std_call(def, &values, ret_ty, expr)? {
                    return Ok(v);
                }
                let fargs = self.world.tys.args_small(call_ty);
                let args_tuple = self.world.tys.tuple(&fargs);
                let abi = self.abi_for(def, args_tuple, expr)?;
                self.call_args(&abi, &values, ret_ty)
            }
            _ => unsupported("closure call target", expr),
        }
    }

    fn call_dyn_fn_values(&mut self, dyn_ty: Ty, data_ptr: Value, vtable_raw: Value, values: &[(V, Ty)], ret_ty: Ty, expr: u32) -> R<V> {
        let dyn_id = self.world.tys.a(dyn_ty);
        let (ck, inputs, output) = if let Some((ck, raw_inputs, raw_output)) = self.world.dyn_fn_sig(dyn_id) {
            let sub_inputs: Vec<Ty> = raw_inputs.into_iter().map(|t| self.sub(t)).collect();
            let sub_output = self.sub(raw_output);
            (ck, sub_inputs, sub_output)
        } else if let Some((trait_def, _)) = self.world.dyn_principal_trait(dyn_id) {
            let ck = match self.world.name(trait_def) {
                "Fn" => crate::world::ClosureKind::Fn,
                "FnMut" => crate::world::ClosureKind::FnMut,
                "FnOnce" => crate::world::ClosureKind::FnOnce,
                _ => return unsupported("closure call target", expr),
            };
            let inputs: Vec<Ty> = values.iter().map(|&(_, t)| t).collect();
            (ck, inputs, ret_ty)
        } else {
            return unsupported("closure call target", expr);
        };
        let vtable_ptr = if self.b.body.value_type(vtable_raw) == Type::Ptr {
            vtable_raw
        } else {
            self.b.cast(CastOp::Bitcast, Type::Ptr, vtable_raw)
        };
        let slot = match ck {
            crate::world::ClosureKind::FnOnce | crate::world::ClosureKind::Async => 0usize,
            crate::world::ClosureKind::FnMut => 1usize,
            crate::world::ClosureKind::Fn => 2usize,
        };
        let fn_ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), vtable_ptr, ((3 + slot) * 8) as i32);
        let mut erased_parts = vec![self.world.tys.ptr(Tys::UNIT, false)];
        erased_parts.extend_from_slice(&inputs);
        erased_parts.push(output);
        let erased_fn = self.world.tys.fn_ptr(&erased_parts, 0);
        let (sig, arg_passes, ret_pass) = fn_abi(self.world, erased_fn)?;
        let mut call_values = Vec::with_capacity(values.len() + 1);
        call_values.push((V::Scalar(data_ptr), self.world.tys.ptr(Tys::UNIT, false)));
        call_values.extend_from_slice(values);
        let mut ir_args = Vec::new();
        let ret_slot = if ret_pass == Pass::Indirect {
            let ret_lay = self.lay(ret_ty)?;
            let sl = self.b.create_slot(ret_lay.size as u32, ret_lay.align);
            let addr = self.b.stack_addr(sl, 0);
            ir_args.push(addr);
            Some(addr)
        } else {
            None
        };
        for ((val, aty), pass) in call_values.iter().zip(arg_passes.iter()) {
            match pass {
                Pass::Ignore => {}
                Pass::Direct => ir_args.push(self.scalar(*val, *aty)?),
                Pass::Pair => {
                    let (a, b) = self.pair(*val, *aty)?;
                    ir_args.push(a);
                    ir_args.push(b);
                }
                Pass::Indirect => {
                    let lay = self.lay(*aty)?;
                    let sl = self.b.create_slot(lay.size as u32, lay.align);
                    let addr = self.b.stack_addr(sl, 0);
                    self.store(Place::Mem(addr, None), *val, *aty)?;
                    ir_args.push(addr);
                }
                Pass::Cast | Pass::IndirectOnStack | Pass::Unsupported => return unsupported("dyn fn call arg pass", expr),
            }
        }
        let ret_types = sig.return_types();
        let sig_id = self.module.add_sig(sig);
        let results = match self.cleanup_pad()? {
            Some(pad) => {
                let mut all = Vec::with_capacity(ir_args.len() + 1);
                all.push(fn_ptr);
                all.extend_from_slice(&ir_args);
                let next = self.b.create_block();
                let res = self
                    .b
                    .invoke(nanorust_ir::Callee::Indirect(sig_id), &all, &ret_types, (next, &[]), (pad, &[]));
                self.b.switch_to_block(next);
                res
            }
            None => self.b.call_indirect(sig_id, fn_ptr, &ir_args, &ret_types),
        };
        match ret_pass {
            Pass::Ignore => Ok(V::Zst),
            Pass::Direct => Ok(V::Scalar(results[0])),
            Pass::Pair => Ok(V::Pair(results[0], results[1])),
            Pass::Indirect => Ok(V::Mem(ret_slot.expect("ret slot"))),
            Pass::Cast | Pass::IndirectOnStack | Pass::Unsupported => unsupported("dyn fn call ret pass", expr),
        }
    }

    fn lower_closure_method_call(&mut self, receiver: u32, tuple_arg: u32, ret_ty: Ty, expr: u32) -> R<V> {
        let (place, cty) = self.adjusted_place(receiver)?;
        if self.dead() {
            return Ok(V::Zst);
        }
        let tuple_ty = self.adjusted_ty(tuple_arg);
        let tuple_ty = self.coerced_ty(tuple_arg, tuple_ty);
        let tuple_val = self.operand(tuple_arg)?;
        if self.dead() {
            return Ok(V::Zst);
        }
        let tuple_place = self.spill(tuple_val, tuple_ty)?;
        let elem_tys: Vec<Ty> = if self.world.tys.kind(tuple_ty) == K::Tuple {
            self.world.tys.args_of(tuple_ty).to_vec()
        } else {
            vec![tuple_ty]
        };
        let mut values = Vec::with_capacity(elem_tys.len());
        for (idx, &ety) in elem_tys.iter().enumerate() {
            let ep = self.project_field(tuple_place, tuple_ty, NONE, idx as u32, expr)?;
            let ev = self.read(ep, ety)?;
            values.push((ev, ety));
        }
        match self.world.tys.kind(cty) {
            K::Closure => self.call_closure_place(place, cty, &values, expr),
            K::FnPtr => {
                let ptr_val = self.read(place, cty)?;
                self.call_fn_ptr_values(ptr_val, cty, &values, ret_ty, expr)
            }
            K::FnDef => {
                let def = self.world.tys.a(cty);
                if matches!(self.world.kind(def), DefKind::Struct | DefKind::Variant) && self.world.def_ctor_fn[def as usize] {
                    let vals: Vec<V> = values.iter().map(|&(v, _)| v).collect();
                    return self.construct(ret_ty, def, &vals);
                }
                if let Some(v) = self.try_lower_std_call(def, &values, ret_ty, expr)? {
                    return Ok(v);
                }
                let fargs = self.world.tys.args_small(cty);
                let args_tuple = self.world.tys.tuple(&fargs);
                let abi = self.abi_for(def, args_tuple, expr)?;
                self.call_args(&abi, &values, ret_ty)
            }
            _ => unsupported("closure method call target", expr),
        }
    }

    fn mark_moved_local(&mut self, local: u32) {
        if let Some(flag) = self.flags.get(local as usize).copied().flatten() {
            self.set_flag(flag, 0);
            self.moves.insert(local, 1);
        }
        if let Some(list) = self.local_field_flags.get(&local).cloned() {
            for (flag, key) in list {
                self.set_flag(flag, 0);
                self.moves.insert(key, 1);
            }
        }
    }

    fn adt_variant_by_name(&mut self, adt: u32, name: &str) -> Option<u32> {
        if self.world.def_variants[adt as usize].is_empty() && self.world.ext.def_src.contains_key(&adt) {
            self.world.load_adt(adt);
        }
        self.world.def_variants[adt as usize]
            .iter()
            .copied()
            .find(|&v| self.world.name(v) == name)
    }

    fn lower_combinator(&mut self, tag: u8, expr: u32, ret_ty: Ty) -> R<V> {
        let children = self.src.children(expr);
        let receiver = children[0];
        let args: Vec<u32> = children[1..]
            .iter()
            .copied()
            .filter(|c| self.src.kind(*c) != N::GenericArgs)
            .collect();
        match tag {
            0..=9 | 18 | 19 => {
                let recv_ty = self.adjusted_ty(receiver);
                let recv_val = self.operand(receiver)?;
                if self.dead() {
                    return Ok(V::Zst);
                }
                let place = self.spill(recv_val, recv_ty)?;
                let eager_default = if tag == 7 {
                    let default_val = self.operand(args[0])?;
                    if self.dead() {
                        if self.needs_drop(recv_ty)? {
                            let addr = self.place_addr(place, recv_ty, expr)?;
                            let pad = self.cleanup_pad()?;
                            self.drop_glue(addr, recv_ty, pad)?;
                        }
                        return Ok(V::Zst);
                    }
                    if self.needs_drop(ret_ty)? {
                        let dp = self.spill(default_val, ret_ty)?;
                        let da = self.place_addr(dp, ret_ty, expr)?;
                        Some((default_val, Some((dp, da))))
                    } else {
                        Some((default_val, None))
                    }
                } else {
                    None
                };
                let opt_def = self.world.tys.a(recv_ty);
                let t_ty = self.world.tys.arg(recv_ty, 0);
                let some_v = self
                    .adt_variant_by_name(opt_def, "Some")
                    .ok_or(Error::Unsupported("Option::Some", expr))?;
                let none_v = self
                    .adt_variant_by_name(opt_def, "None")
                    .ok_or(Error::Unsupported("Option::None", expr))?;
                let dest = self.dest(ret_ty)?;
                let some_bb = self.b.create_block();
                let none_bb = self.b.create_block();
                let join = self.b.create_block();
                let is_some = self.variant_test(place, recv_ty, some_v)?;
                if let Some(cond) = is_some {
                    self.b.brif(cond, some_bb, &[], none_bb, &[]);
                } else {
                    self.b.jump(some_bb, &[]);
                }
                let start_moves = self.moves.clone();
                let mut reached = Vec::new();
                self.b.switch_to_block(some_bb);
                let payload_place = self.project_field_any(place, recv_ty, some_v, 0, expr)?;
                let payload = self.read(payload_place, t_ty)?;
                let some_res = match tag {
                    0 => {
                        let out_v = self.eval_closure(args[0], &[(payload, t_ty)])?;
                        if !self.dead() {
                            let out_opt = self.world.tys.a(ret_ty);
                            let out_some = self.adt_variant_by_name(out_opt, "Some").unwrap();
                            Some(self.construct(ret_ty, out_some, &[out_v])?)
                        } else {
                            None
                        }
                    }
                    1 => {
                        let out_v = self.eval_closure(args[0], &[(payload, t_ty)])?;
                        (!self.dead()).then_some(out_v)
                    }
                    2 => Some(payload),
                    3 => {
                        let res_def = self.world.tys.a(ret_ty);
                        let ok_v = self.adt_variant_by_name(res_def, "Ok").unwrap();
                        Some(self.construct(ret_ty, ok_v, &[payload])?)
                    }
                    4 => {
                        let p_spill = self.spill(payload, t_ty)?;
                        let addr = self.place_addr(p_spill, t_ty, expr)?;
                        let tref = self.world.tys.reference(t_ty, false);
                        let keep = self.eval_closure(args[0], &[(V::Scalar(addr), tref)])?;
                        if !self.dead() {
                            let keep_b = self.scalar(keep, Tys::BOOL)?;
                            let keep_bb = self.b.create_block();
                            let drop_bb = self.b.create_block();
                            self.b.brif(keep_b, keep_bb, &[], drop_bb, &[]);
                            self.b.switch_to_block(drop_bb);
                            if self.needs_drop(t_ty)? {
                                let pad = self.cleanup_pad()?;
                                self.drop_glue(addr, t_ty, pad)?;
                            }
                            let nval = self.construct(ret_ty, none_v, &[])?;
                            if let Some(d) = dest {
                                self.store(d, nval, ret_ty)?;
                            }
                            self.b.jump(join, &[]);
                            reached.push(self.moves.clone());
                            self.b.switch_to_block(keep_bb);
                            let reloaded = self.read(p_spill, t_ty)?;
                            Some(self.construct(ret_ty, some_v, &[reloaded])?)
                        } else {
                            None
                        }
                    }
                    5 => {
                        let out_v = self.eval_closure(args[1], &[(payload, t_ty)])?;
                        (!self.dead()).then_some(out_v)
                    }
                    7 => {
                        let drop_default = eager_default
                            .and_then(|(_, d)| d)
                            .map(|(_, da)| Owned::Temp { addr: da, ty: ret_ty });
                        if let Some(owned) = drop_default {
                            self.scopes.push_empty();
                            self.scopes.push_item(owned);
                        }
                        let out_v = self.eval_closure(args[1], &[(payload, t_ty)])?;
                        if let Some(owned) = drop_default {
                            self.scopes.pop_discard();
                            if !self.dead() {
                                self.drop_list(&[owned], false)?;
                            }
                        }
                        (!self.dead()).then_some(out_v)
                    }
                    6 | 9 => {
                        let out_v = self.eval_closure(args[0], &[(payload, t_ty)])?;
                        (!self.dead()).then_some(out_v)
                    }
                    18 => Some(self.construct(ret_ty, some_v, &[payload])?),
                    19 => {
                        let p_spill = self.spill(payload, t_ty)?;
                        let addr = self.place_addr(p_spill, t_ty, expr)?;
                        let tref = self.world.tys.reference(t_ty, false);
                        let _ = self.eval_closure(args[0], &[(V::Scalar(addr), tref)])?;
                        if !self.dead() {
                            let reloaded = self.read(p_spill, t_ty)?;
                            Some(self.construct(ret_ty, some_v, &[reloaded])?)
                        } else {
                            None
                        }
                    }
                    8 => {
                        let Res::Def(ctor) = self.t.res(args[0]) else {
                            return unsupported("Option::map ctor", expr);
                        };
                        let inner_ty = self.node_ty(args[0]);
                        let wrapped = self.construct(inner_ty, ctor, &[payload])?;
                        let out_opt = self.world.tys.a(ret_ty);
                        let out_some = self.adt_variant_by_name(out_opt, "Some").unwrap();
                        Some(self.construct(ret_ty, out_some, &[wrapped])?)
                    }
                    _ => unreachable!(),
                };
                if let Some(v) = some_res
                    && !self.dead()
                {
                    if let Some(d) = dest {
                        self.store(d, v, ret_ty)?;
                    }
                    self.b.jump(join, &[]);
                    reached.push(self.moves.clone());
                }
                self.moves = start_moves.clone();
                self.b.switch_to_block(none_bb);
                let none_res = match tag {
                    0 | 1 | 4 | 8 | 19 => {
                        let out_opt = self.world.tys.a(ret_ty);
                        let out_none = self.adt_variant_by_name(out_opt, "None").unwrap();
                        Some(self.construct(ret_ty, out_none, &[])?)
                    }
                    2 | 5 | 18 => {
                        let out_v = self.eval_closure(args[0], &[])?;
                        (!self.dead()).then_some(out_v)
                    }
                    3 => {
                        let err_v = self.eval_closure(args[0], &[])?;
                        if !self.dead() {
                            let res_def = self.world.tys.a(ret_ty);
                            let err_var = self.adt_variant_by_name(res_def, "Err").unwrap();
                            Some(self.construct(ret_ty, err_var, &[err_v])?)
                        } else {
                            None
                        }
                    }
                    6 => Some(V::Scalar(self.b.iconst(Type::I8, 0))),
                    9 => Some(V::Scalar(self.b.iconst(Type::I8, 1))),
                    7 => {
                        let (val, dropped) = eager_default.expect("eager default");
                        if let Some((dp, _)) = dropped {
                            Some(self.read(dp, ret_ty)?)
                        } else {
                            Some(val)
                        }
                    }
                    _ => unreachable!(),
                };
                if let Some(v) = none_res
                    && !self.dead()
                {
                    if let Some(d) = dest {
                        self.store(d, v, ret_ty)?;
                    }
                    self.b.jump(join, &[]);
                    reached.push(self.moves.clone());
                }
                self.moves = if reached.is_empty() {
                    start_moves
                } else {
                    self.merge_moves(&reached)
                };
                self.b.switch_to_block(join);
                if self.world.tys.kind(ret_ty) == K::Never {
                    self.b.unreachable();
                    return Ok(V::Zst);
                }
                match dest {
                    Some(d) => self.read(d, ret_ty),
                    None => Ok(V::Zst),
                }
            }
            10..=17 | 27..=29 => {
                let recv_ty = self.adjusted_ty(receiver);
                let recv_val = self.operand(receiver)?;
                if self.dead() {
                    return Ok(V::Zst);
                }
                let place = self.spill(recv_val, recv_ty)?;
                let eager_default = if tag == 27 {
                    let default_val = self.operand(args[0])?;
                    if self.dead() {
                        if self.needs_drop(recv_ty)? {
                            let addr = self.place_addr(place, recv_ty, expr)?;
                            let pad = self.cleanup_pad()?;
                            self.drop_glue(addr, recv_ty, pad)?;
                        }
                        return Ok(V::Zst);
                    }
                    if self.needs_drop(ret_ty)? {
                        let dp = self.spill(default_val, ret_ty)?;
                        let da = self.place_addr(dp, ret_ty, expr)?;
                        Some((default_val, Some((dp, da))))
                    } else {
                        Some((default_val, None))
                    }
                } else {
                    None
                };
                let res_def = self.world.tys.a(recv_ty);
                let t_ty = self.world.tys.arg(recv_ty, 0);
                let e_ty = self.world.tys.arg(recv_ty, 1);
                let ok_v = self
                    .adt_variant_by_name(res_def, "Ok")
                    .ok_or(Error::Unsupported("Result::Ok", expr))?;
                let err_v = self
                    .adt_variant_by_name(res_def, "Err")
                    .ok_or(Error::Unsupported("Result::Err", expr))?;
                let dest = self.dest(ret_ty)?;
                let ok_bb = self.b.create_block();
                let err_bb = self.b.create_block();
                let join = self.b.create_block();
                let is_ok = self.variant_test(place, recv_ty, ok_v)?;
                if let Some(cond) = is_ok {
                    self.b.brif(cond, ok_bb, &[], err_bb, &[]);
                } else {
                    self.b.jump(ok_bb, &[]);
                }
                let start_moves = self.moves.clone();
                let mut reached = Vec::new();
                self.b.switch_to_block(ok_bb);
                let ok_place = self.project_field_any(place, recv_ty, ok_v, 0, expr)?;
                let ok_val = self.read(ok_place, t_ty)?;
                let ok_res = match tag {
                    10 => {
                        let u = self.eval_closure(args[0], &[(ok_val, t_ty)])?;
                        if !self.dead() {
                            let out_res = self.world.tys.a(ret_ty);
                            let out_ok = self.adt_variant_by_name(out_res, "Ok").unwrap();
                            Some(self.construct(ret_ty, out_ok, &[u])?)
                        } else {
                            None
                        }
                    }
                    11 | 13 => {
                        let out_res = self.world.tys.a(ret_ty);
                        let out_ok = self.adt_variant_by_name(out_res, "Ok").unwrap();
                        Some(self.construct(ret_ty, out_ok, &[ok_val])?)
                    }
                    12 | 15 => {
                        let u = self.eval_closure(args[0], &[(ok_val, t_ty)])?;
                        (!self.dead()).then_some(u)
                    }
                    14 => Some(ok_val),
                    16 => {
                        if self.needs_drop(t_ty)? {
                            let s = self.spill(ok_val, t_ty)?;
                            let addr = self.place_addr(s, t_ty, expr)?;
                            let pad = self.cleanup_pad()?;
                            self.drop_glue(addr, t_ty, pad)?;
                        }
                        Some(V::Scalar(self.b.iconst(Type::I8, 0)))
                    }
                    17 => {
                        let u = self.eval_closure(args[1], &[(ok_val, t_ty)])?;
                        (!self.dead()).then_some(u)
                    }
                    27 => {
                        let drop_default = eager_default
                            .and_then(|(_, d)| d)
                            .map(|(_, da)| Owned::Temp { addr: da, ty: ret_ty });
                        if let Some(owned) = drop_default {
                            self.scopes.push_empty();
                            self.scopes.push_item(owned);
                        }
                        let u = self.eval_closure(args[1], &[(ok_val, t_ty)])?;
                        if let Some(owned) = drop_default {
                            self.scopes.pop_discard();
                            if !self.dead() {
                                self.drop_list(&[owned], false)?;
                            }
                        }
                        (!self.dead()).then_some(u)
                    }
                    28 => {
                        let p_spill = self.spill(ok_val, t_ty)?;
                        let addr = self.place_addr(p_spill, t_ty, expr)?;
                        let tref = self.world.tys.reference(t_ty, false);
                        let _ = self.eval_closure(args[0], &[(V::Scalar(addr), tref)])?;
                        if !self.dead() {
                            let reloaded = self.read(p_spill, t_ty)?;
                            Some(self.construct(ret_ty, ok_v, &[reloaded])?)
                        } else {
                            None
                        }
                    }
                    29 => Some(self.construct(ret_ty, ok_v, &[ok_val])?),
                    _ => unreachable!(),
                };
                if let Some(v) = ok_res
                    && !self.dead()
                {
                    if let Some(d) = dest {
                        self.store(d, v, ret_ty)?;
                    }
                    self.b.jump(join, &[]);
                    reached.push(self.moves.clone());
                }
                self.moves = start_moves.clone();
                self.b.switch_to_block(err_bb);
                let err_place = self.project_field_any(place, recv_ty, err_v, 0, expr)?;
                let err_val = self.read(err_place, e_ty)?;
                let err_res = match tag {
                    10 | 12 | 28 => {
                        let out_res = self.world.tys.a(ret_ty);
                        let out_err = self.adt_variant_by_name(out_res, "Err").unwrap();
                        Some(self.construct(ret_ty, out_err, &[err_val])?)
                    }
                    11 => {
                        let f = self.eval_closure(args[0], &[(err_val, e_ty)])?;
                        if !self.dead() {
                            let out_res = self.world.tys.a(ret_ty);
                            let out_err = self.adt_variant_by_name(out_res, "Err").unwrap();
                            Some(self.construct(ret_ty, out_err, &[f])?)
                        } else {
                            None
                        }
                    }
                    13 | 14 | 16 | 17 => {
                        let out = self.eval_closure(args[0], &[(err_val, e_ty)])?;
                        (!self.dead()).then_some(out)
                    }
                    27 => {
                        if self.needs_drop(e_ty)? {
                            let s = self.spill(err_val, e_ty)?;
                            let addr = self.place_addr(s, e_ty, expr)?;
                            let pad = self.cleanup_pad()?;
                            self.drop_glue(addr, e_ty, pad)?;
                        }
                        let (val, dropped) = eager_default.expect("eager default");
                        if let Some((dp, _)) = dropped {
                            Some(self.read(dp, ret_ty)?)
                        } else {
                            Some(val)
                        }
                    }
                    29 => {
                        let p_spill = self.spill(err_val, e_ty)?;
                        let addr = self.place_addr(p_spill, e_ty, expr)?;
                        let eref = self.world.tys.reference(e_ty, false);
                        let _ = self.eval_closure(args[0], &[(V::Scalar(addr), eref)])?;
                        if !self.dead() {
                            let reloaded = self.read(p_spill, e_ty)?;
                            Some(self.construct(ret_ty, err_v, &[reloaded])?)
                        } else {
                            None
                        }
                    }
                    15 => {
                        if self.needs_drop(e_ty)? {
                            let s = self.spill(err_val, e_ty)?;
                            let addr = self.place_addr(s, e_ty, expr)?;
                            let pad = self.cleanup_pad()?;
                            self.drop_glue(addr, e_ty, pad)?;
                        }
                        Some(V::Scalar(self.b.iconst(Type::I8, 0)))
                    }
                    _ => unreachable!(),
                };
                if let Some(v) = err_res
                    && !self.dead()
                {
                    if let Some(d) = dest {
                        self.store(d, v, ret_ty)?;
                    }
                    self.b.jump(join, &[]);
                    reached.push(self.moves.clone());
                }
                self.moves = if reached.is_empty() {
                    start_moves
                } else {
                    self.merge_moves(&reached)
                };
                self.b.switch_to_block(join);
                if self.world.tys.kind(ret_ty) == K::Never {
                    self.b.unreachable();
                    return Ok(V::Zst);
                }
                match dest {
                    Some(d) => self.read(d, ret_ty),
                    None => Ok(V::Zst),
                }
            }
            20..=26 => self.lower_iter_combinator(tag, receiver, &args, ret_ty, expr),
            30 => self.lower_partition_point(receiver, args[0], expr),
            31..=34 => self.lower_slice_sort(tag, receiver, args[0], expr),
            35 | 36 => self.lower_binary_search(tag, receiver, &args, ret_ty, expr),
            37 => self.lower_vec_retain(receiver, args[0], expr),
            40..=64 | 68 | 69 | 71 => self.lower_iter_pipeline(tag, expr, &args, ret_ty, NONE, NONE),
            70 => {
                let rch = self.src.children(receiver);
                let s_node = rch[0];
                let s_ty = self.node_ty(s_node);
                let s_val = self.operand(s_node)?;
                if self.dead() {
                    return Ok(V::Zst);
                }
                let Some((ptr, len, _)) = self.extract_as_bytes_arg((s_val, s_ty), expr)? else {
                    return unsupported("encode_utf16 count receiver", expr);
                };
                let idx_v = self.b.declare_var(Type::I64);
                let cnt_v = self.b.declare_var(Type::I64);
                let zero = self.b.iconst(Type::I64, 0);
                let one = self.b.iconst(Type::I64, 1);
                self.b.def_var(idx_v, zero);
                self.b.def_var(cnt_v, zero);
                let hdr = self.b.create_block();
                let body = self.b.create_block();
                let lead_bb = self.b.create_block();
                let surr_bb = self.b.create_block();
                let step_bb = self.b.create_block();
                let exit = self.b.create_block();
                self.b.jump(hdr, &[]);
                self.b.switch_to_block(hdr);
                let i = self.b.use_var(idx_v);
                let more = self.b.icmp(IntCC::Ult, i, len);
                self.b.brif(more, body, &[], exit, &[]);
                self.b.switch_to_block(body);
                let ip = self.b.cast(CastOp::Bitcast, Type::Ptr, i);
                let bp = self.b.binary(BinaryOp::Iadd, ptr, ip);
                let byte = self.b.load(Type::I8, MemFlags::aligned(1), bp, 0);
                let mask = self.b.iconst(Type::I8, 0xC0);
                let cont = self.b.iconst(Type::I8, 0x80);
                let masked = self.b.binary(BinaryOp::Band, byte, mask);
                let is_lead = self.b.icmp(IntCC::Ne, masked, cont);
                self.b.brif(is_lead, lead_bb, &[], step_bb, &[]);
                self.b.switch_to_block(lead_bb);
                let cur_c1 = self.b.use_var(cnt_v);
                let c1 = self.b.binary(BinaryOp::Iadd, cur_c1, one);
                self.b.def_var(cnt_v, c1);
                let f0 = self.b.iconst(Type::I8, 0xF0);
                let is_4byte = self.b.icmp(IntCC::Uge, byte, f0);
                self.b.brif(is_4byte, surr_bb, &[], step_bb, &[]);
                self.b.switch_to_block(surr_bb);
                let cur_c2 = self.b.use_var(cnt_v);
                let c2 = self.b.binary(BinaryOp::Iadd, cur_c2, one);
                self.b.def_var(cnt_v, c2);
                self.b.jump(step_bb, &[]);
                self.b.switch_to_block(step_bb);
                let cur_i = self.b.use_var(idx_v);
                let ni = self.b.binary(BinaryOp::Iadd, cur_i, one);
                self.b.def_var(idx_v, ni);
                self.b.jump(hdr, &[]);
                self.b.switch_to_block(exit);
                Ok(V::Scalar(self.b.use_var(cnt_v)))
            }
            65 => {
                let recv_ty = self.adjusted_ty(receiver);
                let tuple_ty = self.world.tys.inner(recv_ty);
                let a_val = self.operand(receiver)?;
                if self.dead() {
                    return Ok(V::Zst);
                }
                let b_val = self.operand(args[0])?;
                if self.dead() {
                    return Ok(V::Zst);
                }
                let a_ptr = self.scalar(a_val, recv_ty)?;
                let b_ptr = self.scalar(b_val, recv_ty)?;
                let elem_tys = self.world.tys.args_small(tuple_ty);
                let ord_slot = self.b.create_slot(1, 1);
                let ord_addr = self.b.stack_addr(ord_slot, 0);
                let zero = self.b.iconst(Type::I8, 0);
                self.b.store(MemFlags::aligned(1), zero, ord_addr, 0);
                let done = self.b.create_block();
                let ord_def = self.world.path_def("core::cmp::Ord");
                let cmp_def = ord_def.and_then(|d| self.world.trait_method(d, "cmp"));
                for (i, &ety) in elem_tys.iter().enumerate() {
                    let ea_place = self.project_field_any(Place::Mem(a_ptr, None), tuple_ty, NONE, i as u32, expr)?;
                    let eb_place = self.project_field_any(Place::Mem(b_ptr, None), tuple_ty, NONE, i as u32, expr)?;
                    let ea_ptr = self.place_addr(ea_place, ety, expr)?;
                    let eb_ptr = self.place_addr(eb_place, ety, expr)?;
                    let ref_e = self.world.tys.reference(ety, false);
                    let ord_v =
                        if let Some(v) = self.try_inline_cmp((V::Scalar(ea_ptr), ref_e), (V::Scalar(eb_ptr), ref_e), ret_ty, expr)? {
                            self.scalar(v, ret_ty)?
                        } else if let Some(cdef) = cmp_def {
                            let cargs = self.world.tys.tuple(&[ety]);
                            if let Ok(abi) = self.abi_for(cdef, cargs, expr) {
                                let v = self.call_args(&abi, &[(V::Scalar(ea_ptr), ref_e), (V::Scalar(eb_ptr), ref_e)], ret_ty)?;
                                self.scalar(v, ret_ty)?
                            } else {
                                let va = self.read(Place::Mem(ea_ptr, None), ety)?;
                                let vb = self.read(Place::Mem(eb_ptr, None), ety)?;
                                let lt = self.compare_ord_values(vb, va, ety, expr)?;
                                let gt = self.compare_ord_values(va, vb, ety, expr)?;
                                self.b.binary(BinaryOp::Isub, gt, lt)
                            }
                        } else {
                            let va = self.read(Place::Mem(ea_ptr, None), ety)?;
                            let vb = self.read(Place::Mem(eb_ptr, None), ety)?;
                            let lt = self.compare_ord_values(vb, va, ety, expr)?;
                            let gt = self.compare_ord_values(va, vb, ety, expr)?;
                            self.b.binary(BinaryOp::Isub, gt, lt)
                        };
                    if self.dead() {
                        break;
                    }
                    self.b.store(MemFlags::aligned(1), ord_v, ord_addr, 0);
                    let eq_zero = self.b.iconst(Type::I8, 0);
                    let is_ne = self.b.icmp(IntCC::Ne, ord_v, eq_zero);
                    let next = self.b.create_block();
                    self.b.brif(is_ne, done, &[], next, &[]);
                    self.b.switch_to_block(next);
                }
                if !self.dead() {
                    self.b.jump(done, &[]);
                }
                self.b.switch_to_block(done);
                let final_ord = self.b.load(Type::I8, MemFlags::aligned(1), ord_addr, 0);
                Ok(V::Scalar(final_ord))
            }
            _ => unsupported("combinator", expr),
        }
    }

    fn compare_ord_values(&mut self, a: V, b: V, ty: Ty, expr: u32) -> R<Value> {
        let ord_def = self
            .world
            .path_def("core::cmp::Ordering")
            .ok_or(Error::Unsupported("Ordering", expr))?;
        let ord_ty = self.world.tys.adt(ord_def, &[]);
        let greater_v = self
            .adt_variant_by_name(ord_def, "Greater")
            .ok_or(Error::Unsupported("Ordering::Greater", expr))?;
        let k = self.world.tys.kind(ty);
        if k.is_int() || k == K::Bool || k == K::Char {
            let va = self.scalar(a, ty)?;
            let vb = self.scalar(b, ty)?;
            let cc = if k.is_signed() { IntCC::Sgt } else { IntCC::Ugt };
            return Ok(self.b.icmp(cc, va, vb));
        }
        if k.is_float() {
            let va = self.scalar(a, ty)?;
            let vb = self.scalar(b, ty)?;
            return Ok(self.b.fcmp(FloatCC::Ogt, va, vb));
        }
        let ord_trait = self.world.path_def("core::cmp::Ord").ok_or(Error::Unsupported("Ord trait", expr))?;
        let cmp_fn = self
            .world
            .trait_method(ord_trait, "cmp")
            .ok_or(Error::Unsupported("Ord::cmp", expr))?;
        let pa = self.spill(a, ty)?;
        let pb = self.spill(b, ty)?;
        let aa = self.place_addr(pa, ty, expr)?;
        let ab = self.place_addr(pb, ty, expr)?;
        let rty = self.world.tys.reference(ty, false);
        let ord_val = if let Some(inlined) = self.try_inline_cmp((V::Scalar(aa), rty), (V::Scalar(ab), rty), ord_ty, expr)? {
            inlined
        } else {
            let args_t = self.world.tys.tuple(&[ty]);
            let abi = self.abi_for(cmp_fn, args_t, expr)?;
            self.call_args(&abi, &[(V::Scalar(aa), rty), (V::Scalar(ab), rty)], ord_ty)?
        };
        let op = self.spill(ord_val, ord_ty)?;
        Ok(self
            .variant_test(op, ord_ty, greater_v)?
            .unwrap_or_else(|| self.b.iconst(Type::I8, 0)))
    }

    fn lower_slice_sort(&mut self, tag: u8, receiver: u32, callable: u32, expr: u32) -> R<V> {
        let (place, base_ty) = self.adjusted_place_mut(receiver, true)?;
        if self.dead() {
            return Ok(V::Zst);
        }
        let (ptr, len, elem_ty) = match self.world.tys.kind(base_ty) {
            K::Slice => match place {
                Place::Mem(ptr, Some(len)) => (ptr, len, self.world.tys.inner(base_ty)),
                _ => return unsupported("sort slice", expr),
            },
            K::Array => {
                let ptr = self.place_addr(place, base_ty, expr)?;
                let len = self.b.iconst(Type::I64, self.world.tys.b(base_ty) as u128);
                (ptr, len, self.world.tys.inner(base_ty))
            }
            _ => return unsupported("sort base", expr),
        };
        let elem_lay = self.lay(elem_ty)?;
        if elem_lay.size == 0 {
            return Ok(V::Zst);
        }
        let ord_def = self
            .world
            .path_def("core::cmp::Ordering")
            .ok_or(Error::Unsupported("Ordering", expr))?;
        let ord_ty = self.world.tys.adt(ord_def, &[]);
        let greater_v = self
            .adt_variant_by_name(ord_def, "Greater")
            .ok_or(Error::Unsupported("Ordering::Greater", expr))?;
        let by_key = matches!(tag, 32 | 34);
        let elem_ref = self.world.tys.reference(elem_ty, false);
        let key_ty = if by_key {
            if self.src.kind(callable) == N::ExprClosure {
                let cty = self.node_ty(callable);
                let cid = self.world.tys.a(cty) as usize;
                let cargs = self.world.tys.args_small(cty);
                let raw = self.world.subst_ty(self.world.closures[cid].ret, &cargs);
                self.world.normalize_deep(raw)
            } else {
                let cty = self.adjusted_ty(callable);
                match self.world.tys.kind(cty) {
                    K::Closure => {
                        let cid = self.world.tys.a(cty) as usize;
                        let cargs = self.world.tys.args_small(cty);
                        let raw = self.world.subst_ty(self.world.closures[cid].ret, &cargs);
                        self.world.normalize_deep(raw)
                    }
                    K::FnPtr => *self.world.tys.args_of(cty).last().expect("ret"),
                    K::FnDef => {
                        let def = self.world.tys.a(cty);
                        let fargs = self.world.tys.args_small(cty);
                        let ext_sig = self.world.ext_def_ty(def);
                        let sig = self.world.subst_ty(ext_sig, &fargs);
                        *self.world.tys.args_of(sig).last().expect("ret")
                    }
                    _ => return unsupported("sort_by_key callable", expr),
                }
            }
        } else {
            ord_ty
        };
        let tmp = self.slot(elem_lay.size, elem_lay.align)?;
        let elem_sz = self.b.iconst(Type::I64, elem_lay.size as u128);
        let one = self.b.iconst(Type::I64, 1);
        let zero = self.b.iconst(Type::I64, 0);
        let i_var = self.b.declare_var(Type::I64);
        let j_var = self.b.declare_var(Type::I64);
        self.b.def_var(i_var, one);
        let outer_hdr = self.b.create_block();
        let outer_body = self.b.create_block();
        let inner_hdr = self.b.create_block();
        let inner_cmp = self.b.create_block();
        let do_swap = self.b.create_block();
        let outer_next = self.b.create_block();
        let exit = self.b.create_block();
        self.b.jump(outer_hdr, &[]);
        self.b.switch_to_block(outer_hdr);
        let iv = self.b.use_var(i_var);
        let more_outer = self.b.icmp(IntCC::Ult, iv, len);
        self.b.brif(more_outer, outer_body, &[], exit, &[]);
        self.b.switch_to_block(outer_body);
        self.b.def_var(j_var, iv);
        self.b.jump(inner_hdr, &[]);
        self.b.switch_to_block(inner_hdr);
        let jv = self.b.use_var(j_var);
        let more_inner = self.b.icmp(IntCC::Ugt, jv, zero);
        self.b.brif(more_inner, inner_cmp, &[], outer_next, &[]);
        self.b.switch_to_block(inner_cmp);
        let jprev = self.b.binary(BinaryOp::Isub, jv, one);
        let mul_a = self.b.binary(BinaryOp::Imul, jprev, elem_sz);
        let off_a = self.b.cast(CastOp::Bitcast, Type::Ptr, mul_a);
        let ptr_a = self.b.binary(BinaryOp::Iadd, ptr, off_a);
        let mul_b = self.b.binary(BinaryOp::Imul, jv, elem_sz);
        let off_b = self.b.cast(CastOp::Bitcast, Type::Ptr, mul_b);
        let ptr_b = self.b.binary(BinaryOp::Iadd, ptr, off_b);
        let is_gt = if by_key {
            let ka = self.eval_closure(callable, &[(V::Scalar(ptr_a), elem_ref)])?;
            if self.dead() {
                return Ok(V::Zst);
            }
            let kb = self.eval_closure(callable, &[(V::Scalar(ptr_b), elem_ref)])?;
            if self.dead() {
                return Ok(V::Zst);
            }
            let gt = self.compare_ord_values(ka, kb, key_ty, expr)?;
            if self.needs_drop(key_ty)? {
                let pa = self.spill(ka, key_ty)?;
                let pb = self.spill(kb, key_ty)?;
                let pad = self.cleanup_pad()?;
                let aa = self.place_addr(pa, key_ty, expr)?;
                let ab = self.place_addr(pb, key_ty, expr)?;
                self.drop_glue(aa, key_ty, pad)?;
                self.drop_glue(ab, key_ty, pad)?;
            }
            gt
        } else {
            let ord = self.eval_closure(callable, &[(V::Scalar(ptr_a), elem_ref), (V::Scalar(ptr_b), elem_ref)])?;
            if self.dead() {
                return Ok(V::Zst);
            }
            let op = self.spill(ord, ord_ty)?;
            self.variant_test(op, ord_ty, greater_v)?
                .unwrap_or_else(|| self.b.iconst(Type::I8, 0))
        };
        self.b.brif(is_gt, do_swap, &[], outer_next, &[]);
        self.b.switch_to_block(do_swap);
        self.b.memcpy(tmp, ptr_a, elem_sz);
        self.b.memcpy(ptr_a, ptr_b, elem_sz);
        self.b.memcpy(ptr_b, tmp, elem_sz);
        self.b.def_var(j_var, jprev);
        self.b.jump(inner_hdr, &[]);
        self.b.switch_to_block(outer_next);
        let iv2 = self.b.use_var(i_var);
        let inext = self.b.binary(BinaryOp::Iadd, iv2, one);
        self.b.def_var(i_var, inext);
        self.b.jump(outer_hdr, &[]);
        self.b.switch_to_block(exit);
        Ok(V::Zst)
    }

    fn lower_binary_search(&mut self, tag: u8, receiver: u32, args: &[u32], ret_ty: Ty, expr: u32) -> R<V> {
        let (place, base_ty) = self.adjusted_place(receiver)?;
        if self.dead() {
            return Ok(V::Zst);
        }
        let (ptr, len, elem_ty) = match self.world.tys.kind(base_ty) {
            K::Slice => match place {
                Place::Mem(ptr, Some(len)) => (ptr, len, self.world.tys.inner(base_ty)),
                _ => return unsupported("binary_search slice", expr),
            },
            K::Array => {
                let ptr = self.place_addr(place, base_ty, expr)?;
                let len = self.b.iconst(Type::I64, self.world.tys.b(base_ty) as u128);
                (ptr, len, self.world.tys.inner(base_ty))
            }
            _ => return unsupported("binary_search base", expr),
        };
        let ord_def = self
            .world
            .path_def("core::cmp::Ordering")
            .ok_or(Error::Unsupported("Ordering", expr))?;
        let ord_ty = self.world.tys.adt(ord_def, &[]);
        let equal_v = self.adt_variant_by_name(ord_def, "Equal").unwrap();
        let less_v = self.adt_variant_by_name(ord_def, "Less").unwrap();
        let res_def = self.world.tys.a(ret_ty);
        let ok_v = self.adt_variant_by_name(res_def, "Ok").unwrap();
        let err_v = self.adt_variant_by_name(res_def, "Err").unwrap();
        let target_key = if tag == 36 {
            let tv = self.operand(args[0])?;
            if self.dead() {
                return Ok(V::Zst);
            }
            let tr = self.adjusted_ty(args[0]);
            Some((tv, tr, self.world.tys.inner(tr)))
        } else {
            None
        };
        let callable = if tag == 36 { args[1] } else { args[0] };
        let elem_lay = self.lay(elem_ty)?;
        let elem_ref = self.world.tys.reference(elem_ty, false);
        let dest = self.dest(ret_ty)?;
        let lo_var = self.b.declare_var(Type::I64);
        let hi_var = self.b.declare_var(Type::I64);
        let zero = self.b.iconst(Type::I64, 0);
        let one = self.b.iconst(Type::I64, 1);
        self.b.def_var(lo_var, zero);
        self.b.def_var(hi_var, len);
        let header = self.b.create_block();
        let body = self.b.create_block();
        let not_eq = self.b.create_block();
        let found_bb = self.b.create_block();
        let go_right = self.b.create_block();
        let go_left = self.b.create_block();
        let not_found = self.b.create_block();
        let exit = self.b.create_block();
        self.b.jump(header, &[]);
        self.b.switch_to_block(header);
        let lo = self.b.use_var(lo_var);
        let hi = self.b.use_var(hi_var);
        let more = self.b.icmp(IntCC::Ult, lo, hi);
        self.b.brif(more, body, &[], not_found, &[]);
        self.b.switch_to_block(body);
        let diff = self.b.binary(BinaryOp::Isub, hi, lo);
        let half = self.b.binary(BinaryOp::Ushr, diff, one);
        let mid = self.b.binary(BinaryOp::Iadd, lo, half);
        let elem_ptr = if elem_lay.size == 0 {
            ptr
        } else {
            let sz = self.b.iconst(Type::I64, elem_lay.size as u128);
            let mul = self.b.binary(BinaryOp::Imul, mid, sz);
            let off = self.b.cast(CastOp::Bitcast, Type::Ptr, mul);
            self.b.binary(BinaryOp::Iadd, ptr, off)
        };
        let ord_val = if let Some((tref_val, tref_ty, kty)) = target_key {
            let kv = self.eval_closure(callable, &[(V::Scalar(elem_ptr), elem_ref)])?;
            if self.dead() {
                return Ok(V::Zst);
            }
            let kp = self.spill(kv, kty)?;
            let kaddr = self.place_addr(kp, kty, expr)?;
            let kref = self.world.tys.reference(kty, false);
            let o = if let Some(inlined) = self.try_inline_cmp((V::Scalar(kaddr), kref), (tref_val, tref_ty), ord_ty, expr)? {
                inlined
            } else {
                let ord_trait = self.world.path_def("core::cmp::Ord").ok_or(Error::Unsupported("Ord", expr))?;
                let cmp_fn = self
                    .world
                    .trait_method(ord_trait, "cmp")
                    .ok_or(Error::Unsupported("Ord::cmp", expr))?;
                let args_t = self.world.tys.tuple(&[kty]);
                let abi = self.abi_for(cmp_fn, args_t, expr)?;
                self.call_args(&abi, &[(V::Scalar(kaddr), kref), (tref_val, tref_ty)], ord_ty)?
            };
            if self.needs_drop(kty)? {
                let pad = self.cleanup_pad()?;
                self.drop_glue(kaddr, kty, pad)?;
            }
            o
        } else {
            let o = self.eval_closure(callable, &[(V::Scalar(elem_ptr), elem_ref)])?;
            if self.dead() {
                return Ok(V::Zst);
            }
            o
        };
        let op = self.spill(ord_val, ord_ty)?;
        let is_eq = self
            .variant_test(op, ord_ty, equal_v)?
            .unwrap_or_else(|| self.b.iconst(Type::I8, 0));
        self.b.brif(is_eq, found_bb, &[], not_eq, &[]);
        self.b.switch_to_block(found_bb);
        let ok_val = self.construct(ret_ty, ok_v, &[V::Scalar(mid)])?;
        if let Some(d) = dest {
            self.store(d, ok_val, ret_ty)?;
        }
        self.b.jump(exit, &[]);
        self.b.switch_to_block(not_eq);
        let is_lt = self.variant_test(op, ord_ty, less_v)?.unwrap_or_else(|| self.b.iconst(Type::I8, 0));
        self.b.brif(is_lt, go_right, &[], go_left, &[]);
        self.b.switch_to_block(go_right);
        let mid1 = self.b.binary(BinaryOp::Iadd, mid, one);
        self.b.def_var(lo_var, mid1);
        self.b.jump(header, &[]);
        self.b.switch_to_block(go_left);
        self.b.def_var(hi_var, mid);
        self.b.jump(header, &[]);
        self.b.switch_to_block(not_found);
        let lo_end = self.b.use_var(lo_var);
        let err_val = self.construct(ret_ty, err_v, &[V::Scalar(lo_end)])?;
        if let Some(d) = dest {
            self.store(d, err_val, ret_ty)?;
        }
        self.b.jump(exit, &[]);
        self.b.switch_to_block(exit);
        match dest {
            Some(d) => self.read(d, ret_ty),
            None => Ok(V::Zst),
        }
    }

    fn lower_vec_retain(&mut self, receiver: u32, callable: u32, expr: u32) -> R<V> {
        let (vec_place, vec_ty) = self.adjusted_place_mut(receiver, true)?;
        if self.dead() {
            return Ok(V::Zst);
        }
        let elem_ty = self.world.tys.arg(vec_ty, 0);
        let vec_args = self.world.tys.args_small(vec_ty);
        let vec_addr = self.place_addr(vec_place, vec_ty, expr)?;
        let vec_ref_mut = self.world.tys.reference(vec_ty, true);
        let slice_ty = self.world.tys.slice(elem_ty);
        let slice_ref_mut = self.world.tys.reference(slice_ty, true);
        let slice_val = if let Some(inlined) = self.try_inline_deref(vec_addr, vec_ty, slice_ty)? {
            inlined
        } else {
            let deref_mut_trait = self.world.lang_def("deref_mut").ok_or(Error::Unsupported("DerefMut", expr))?;
            let deref_mut_fn = self.world.trait_method(deref_mut_trait, "deref_mut").unwrap_or(deref_mut_trait);
            let dm_args = self.world.tys.tuple(&[vec_ty]);
            let dm_abi = self.abi_for(deref_mut_fn, dm_args, expr)?;
            self.call_args(&dm_abi, &[(V::Scalar(vec_addr), vec_ref_mut)], slice_ref_mut)?
        };
        let V::Pair(ptr, len) = slice_val else {
            return unsupported("Vec::retain slice", expr);
        };
        let trunc_def = self
            .world
            .ext_methods(vec_ty, "truncate", true)
            .first()
            .map(|&(d, _)| d)
            .ok_or(Error::Unsupported("Vec::truncate", expr))?;
        let trunc_args = self.world.tys.tuple(&vec_args);
        let elem_lay = self.lay(elem_ty)?;
        let elem_ref = self.world.tys.reference(elem_ty, false);
        let tmp = if elem_lay.size > 0 {
            Some(self.slot(elem_lay.size, elem_lay.align)?)
        } else {
            None
        };
        let zero = self.b.iconst(Type::I64, 0);
        let one = self.b.iconst(Type::I64, 1);
        let read_var = self.b.declare_var(Type::I64);
        let write_var = self.b.declare_var(Type::I64);
        self.b.def_var(read_var, zero);
        self.b.def_var(write_var, zero);
        let hdr = self.b.create_block();
        let body = self.b.create_block();
        let keep_bb = self.b.create_block();
        let swap_bb = self.b.create_block();
        let inc_write = self.b.create_block();
        let next_bb = self.b.create_block();
        let exit = self.b.create_block();
        self.b.jump(hdr, &[]);
        self.b.switch_to_block(hdr);
        let ri = self.b.use_var(read_var);
        let more = self.b.icmp(IntCC::Ult, ri, len);
        self.b.brif(more, body, &[], exit, &[]);
        self.b.switch_to_block(body);
        let rptr = if elem_lay.size == 0 {
            ptr
        } else {
            let sz = self.b.iconst(Type::I64, elem_lay.size as u128);
            let mul = self.b.binary(BinaryOp::Imul, ri, sz);
            let off = self.b.cast(CastOp::Bitcast, Type::Ptr, mul);
            self.b.binary(BinaryOp::Iadd, ptr, off)
        };
        let keep = self.eval_closure(callable, &[(V::Scalar(rptr), elem_ref)])?;
        if !self.dead() {
            let kb = self.scalar(keep, Tys::BOOL)?;
            self.b.brif(kb, keep_bb, &[], next_bb, &[]);
        }
        self.b.switch_to_block(keep_bb);
        let wi = self.b.use_var(write_var);
        let need_swap = self.b.icmp(IntCC::Ne, wi, ri);
        self.b.brif(need_swap, swap_bb, &[], inc_write, &[]);
        self.b.switch_to_block(swap_bb);
        if let Some(tmp_slot) = tmp {
            let sz = self.b.iconst(Type::I64, elem_lay.size as u128);
            let wmul = self.b.binary(BinaryOp::Imul, wi, sz);
            let woff = self.b.cast(CastOp::Bitcast, Type::Ptr, wmul);
            let wptr = self.b.binary(BinaryOp::Iadd, ptr, woff);
            self.b.memcpy(tmp_slot, wptr, sz);
            self.b.memcpy(wptr, rptr, sz);
            self.b.memcpy(rptr, tmp_slot, sz);
        }
        self.b.jump(inc_write, &[]);
        self.b.switch_to_block(inc_write);
        let wi2 = self.b.use_var(write_var);
        let wnext = self.b.binary(BinaryOp::Iadd, wi2, one);
        self.b.def_var(write_var, wnext);
        self.b.jump(next_bb, &[]);
        self.b.switch_to_block(next_bb);
        let ri2 = self.b.use_var(read_var);
        let rnext = self.b.binary(BinaryOp::Iadd, ri2, one);
        self.b.def_var(read_var, rnext);
        self.b.jump(hdr, &[]);
        self.b.switch_to_block(exit);
        let final_len = self.b.use_var(write_var);
        let trunc_vals = [(V::Scalar(vec_addr), vec_ref_mut), (V::Scalar(final_len), Tys::USIZE)];
        if let Some(inlined) = self.try_lower_std_method(trunc_def, &trunc_vals, Tys::UNIT, expr)? {
            return Ok(inlined);
        }
        let trunc_abi = self.abi_for(trunc_def, trunc_args, expr)?;
        self.call_args(&trunc_abi, &trunc_vals, Tys::UNIT)
    }

    fn lower_partition_point(&mut self, receiver: u32, closure: u32, expr: u32) -> R<V> {
        let (place, base_ty) = self.adjusted_place(receiver)?;
        let (ptr, len, elem_ty) = match self.world.tys.kind(base_ty) {
            K::Slice => match place {
                Place::Mem(ptr, Some(len)) => (ptr, len, self.world.tys.inner(base_ty)),
                _ => return unsupported("partition_point slice", expr),
            },
            K::Array => {
                let ptr = self.place_addr(place, base_ty, expr)?;
                let len = self.b.iconst(Type::I64, self.world.tys.b(base_ty) as u128);
                (ptr, len, self.world.tys.inner(base_ty))
            }
            _ => return unsupported("partition_point base", expr),
        };
        let elem_lay = self.lay(elem_ty)?;
        let elem_ref = self.world.tys.reference(elem_ty, false);
        let lo_var = self.b.declare_var(Type::I64);
        let hi_var = self.b.declare_var(Type::I64);
        let zero = self.b.iconst(Type::I64, 0);
        self.b.def_var(lo_var, zero);
        self.b.def_var(hi_var, len);
        let header = self.b.create_block();
        let body = self.b.create_block();
        let exit = self.b.create_block();
        self.b.jump(header, &[]);
        self.b.switch_to_block(header);
        let lo = self.b.use_var(lo_var);
        let hi = self.b.use_var(hi_var);
        let more = self.b.icmp(IntCC::Ult, lo, hi);
        self.b.brif(more, body, &[], exit, &[]);
        self.b.switch_to_block(body);
        let diff = self.b.binary(BinaryOp::Isub, hi, lo);
        let one = self.b.iconst(Type::I64, 1);
        let half = self.b.binary(BinaryOp::Ushr, diff, one);
        let mid = self.b.binary(BinaryOp::Iadd, lo, half);
        let elem_ptr = if elem_lay.size == 0 {
            ptr
        } else {
            let sz = self.b.iconst(Type::I64, elem_lay.size as u128);
            let off = self.b.binary(BinaryOp::Imul, mid, sz);
            let off = self.b.cast(CastOp::Bitcast, Type::Ptr, off);
            self.b.binary(BinaryOp::Iadd, ptr, off)
        };
        let pred = self.eval_closure(closure, &[(V::Scalar(elem_ptr), elem_ref)])?;
        if !self.dead() {
            let pred_b = self.scalar(pred, Tys::BOOL)?;
            let go_right = self.b.create_block();
            let go_left = self.b.create_block();
            self.b.brif(pred_b, go_right, &[], go_left, &[]);
            self.b.switch_to_block(go_right);
            let mid1 = self.b.binary(BinaryOp::Iadd, mid, one);
            self.b.def_var(lo_var, mid1);
            self.b.jump(header, &[]);
            self.b.switch_to_block(go_left);
            self.b.def_var(hi_var, mid);
            self.b.jump(header, &[]);
        }
        self.b.switch_to_block(exit);
        Ok(V::Scalar(self.b.use_var(lo_var)))
    }

    fn lower_iter_combinator(&mut self, tag: u8, receiver: u32, args: &[u32], ret_ty: Ty, expr: u32) -> R<V> {
        let iter_ty = self.adjusted_ty(receiver);
        let iter_val = self.operand(receiver)?;
        if self.dead() {
            return Ok(V::Zst);
        }
        let iterator_hash = *self
            .world
            .ext
            .lang
            .get("iterator")
            .ok_or(Error::Unsupported("Iterator lang item", expr))?;
        let item_ty = self
            .world
            .normalize(iterator_hash, iter_ty, "Item")
            .map(|t| self.world.normalize_deep(t))
            .ok_or(Error::Unsupported("Iterator::Item", expr))?;
        let opt_def = self.world.prelude_def("Option", true).ok_or(Error::Unsupported("Option", expr))?;
        let opt_ty = self.world.tys.adt(opt_def, &[item_ty]);
        let some_v = self.adt_variant_by_name(opt_def, "Some").unwrap();
        let none_v = self.adt_variant_by_name(opt_def, "None").unwrap();
        let next_method = self
            .world
            .lang_def("iterator")
            .and_then(|d| self.world.trait_method(d, "next"))
            .ok_or(Error::Unsupported("Iterator::next", expr))?;
        let next_args = self.world.tys.tuple(&[iter_ty]);
        let iter_ref = self.world.tys.reference(iter_ty, true);
        let iter_place = self.spill(iter_val, iter_ty)?;
        let iter_addr = self.place_addr(iter_place, iter_ty, expr)?;
        let iter_drop = self.needs_drop(iter_ty)?;

        let dest = self.dest(ret_ty)?;
        let idx_var = (tag == 23).then(|| {
            let v = self.b.declare_var(Type::I64);
            let z = self.b.iconst(Type::I64, 0);
            self.b.def_var(v, z);
            v
        });
        let acc_place = if tag == 25 {
            let init_val = self.operand(args[0])?;
            if self.dead() {
                return Ok(V::Zst);
            }
            let p = self.spill(init_val, ret_ty)?;
            Some(p)
        } else {
            None
        };
        match tag {
            20 => {
                if let Some(d) = dest {
                    let z = self.b.iconst(Type::I8, 0);
                    self.store(d, V::Scalar(z), ret_ty)?;
                }
            }
            21 => {
                if let Some(d) = dest {
                    let o = self.b.iconst(Type::I8, 1);
                    self.store(d, V::Scalar(o), ret_ty)?;
                }
            }
            22..=24 => {
                if let Some(d) = dest {
                    let out_opt = self.world.tys.a(ret_ty);
                    let out_none = self.adt_variant_by_name(out_opt, "None").unwrap();
                    let nv = self.construct(ret_ty, out_none, &[])?;
                    self.store(d, nv, ret_ty)?;
                }
            }
            _ => {}
        }

        let header = self.b.create_block();
        let body = self.b.create_block();
        let exit = self.b.create_block();
        self.b.jump(header, &[]);
        self.b.switch_to_block(header);
        let next_val = if let Some(v) = self.try_lower_std_method(next_method, &[(V::Scalar(iter_addr), iter_ref)], opt_ty, expr)? {
            v
        } else {
            let next_abi = self.abi_for(next_method, next_args, expr)?;
            self.call_args(&next_abi, &[(V::Scalar(iter_addr), iter_ref)], opt_ty)?
        };
        let next_place = self.spill(next_val, opt_ty)?;
        if let Some(cond) = self.variant_test(next_place, opt_ty, some_v)? {
            self.b.brif(cond, body, &[], exit, &[]);
        } else {
            self.b.jump(body, &[]);
        }
        self.b.switch_to_block(body);
        let elem_place = self.project_field_any(next_place, opt_ty, some_v, 0, expr)?;
        let elem = self.read(elem_place, item_ty)?;
        match tag {
            20 => {
                let res = self.eval_closure(args[0], &[(elem, item_ty)])?;
                if !self.dead() {
                    let b = self.scalar(res, Tys::BOOL)?;
                    let hit = self.b.create_block();
                    self.b.brif(b, hit, &[], header, &[]);
                    self.b.switch_to_block(hit);
                    if let Some(d) = dest {
                        let o = self.b.iconst(Type::I8, 1);
                        self.store(d, V::Scalar(o), ret_ty)?;
                    }
                    self.b.jump(exit, &[]);
                }
            }
            21 => {
                let res = self.eval_closure(args[0], &[(elem, item_ty)])?;
                if !self.dead() {
                    let b = self.scalar(res, Tys::BOOL)?;
                    let miss = self.b.create_block();
                    self.b.brif(b, header, &[], miss, &[]);
                    self.b.switch_to_block(miss);
                    if let Some(d) = dest {
                        let z = self.b.iconst(Type::I8, 0);
                        self.store(d, V::Scalar(z), ret_ty)?;
                    }
                    self.b.jump(exit, &[]);
                }
            }
            22 => {
                let espill = self.spill(elem, item_ty)?;
                let eaddr = self.place_addr(espill, item_ty, expr)?;
                let iref = self.world.tys.reference(item_ty, false);
                let res = self.eval_closure(args[0], &[(V::Scalar(eaddr), iref)])?;
                if !self.dead() {
                    let b = self.scalar(res, Tys::BOOL)?;
                    let hit = self.b.create_block();
                    let cont = self.b.create_block();
                    self.b.brif(b, hit, &[], cont, &[]);
                    self.b.switch_to_block(hit);
                    let reloaded = self.read(espill, item_ty)?;
                    let sv = self.construct(ret_ty, some_v, &[reloaded])?;
                    if let Some(d) = dest {
                        self.store(d, sv, ret_ty)?;
                    }
                    self.b.jump(exit, &[]);
                    self.b.switch_to_block(cont);
                    if self.needs_drop(item_ty)? {
                        let pad = self.cleanup_pad()?;
                        self.drop_glue(eaddr, item_ty, pad)?;
                    }
                    self.b.jump(header, &[]);
                }
            }
            23 => {
                let res = self.eval_closure(args[0], &[(elem, item_ty)])?;
                if !self.dead() {
                    let b = self.scalar(res, Tys::BOOL)?;
                    let hit = self.b.create_block();
                    let cont = self.b.create_block();
                    self.b.brif(b, hit, &[], cont, &[]);
                    self.b.switch_to_block(hit);
                    let cur = self.b.use_var(idx_var.unwrap());
                    let sv = self.construct(ret_ty, some_v, &[V::Scalar(cur)])?;
                    if let Some(d) = dest {
                        self.store(d, sv, ret_ty)?;
                    }
                    self.b.jump(exit, &[]);
                    self.b.switch_to_block(cont);
                    let cur = self.b.use_var(idx_var.unwrap());
                    let one = self.b.iconst(Type::I64, 1);
                    let nxt = self.b.binary(BinaryOp::Iadd, cur, one);
                    self.b.def_var(idx_var.unwrap(), nxt);
                    self.b.jump(header, &[]);
                }
            }
            24 => {
                let res = self.eval_closure(args[0], &[(elem, item_ty)])?;
                if !self.dead() {
                    let rplace = self.spill(res, ret_ty)?;
                    let out_opt = self.world.tys.a(ret_ty);
                    let out_some = self.adt_variant_by_name(out_opt, "Some").unwrap();
                    let hit = self.b.create_block();
                    if let Some(cond) = self.variant_test(rplace, ret_ty, out_some)? {
                        self.b.brif(cond, hit, &[], header, &[]);
                    } else {
                        self.b.jump(hit, &[]);
                    }
                    self.b.switch_to_block(hit);
                    let rval = self.read(rplace, ret_ty)?;
                    if let Some(d) = dest {
                        self.store(d, rval, ret_ty)?;
                    }
                    self.b.jump(exit, &[]);
                }
            }
            25 => {
                let acc_p = acc_place.unwrap();
                let acc_val = self.read(acc_p, ret_ty)?;
                let new_acc = self.eval_closure(args[1], &[(acc_val, ret_ty), (elem, item_ty)])?;
                if !self.dead() {
                    self.store(acc_p, new_acc, ret_ty)?;
                    self.b.jump(header, &[]);
                }
            }
            26 => {
                let _ = self.eval_closure(args[0], &[(elem, item_ty)])?;
                if !self.dead() {
                    self.b.jump(header, &[]);
                }
            }
            _ => unreachable!(),
        }
        let _ = none_v;
        self.b.switch_to_block(exit);
        if iter_drop {
            let pad = self.cleanup_pad()?;
            self.drop_glue(iter_addr, iter_ty, pad)?;
        }
        if tag == 25 {
            return self.read(acc_place.unwrap(), ret_ty);
        }
        match dest {
            Some(d) => self.read(d, ret_ty),
            None => Ok(V::Zst),
        }
    }

    fn lower_iter_pipeline(&mut self, tag: u8, expr: u32, args: &[u32], ret_ty: Ty, for_pat: u32, for_body: u32) -> R<V> {
        let chain: IterChain = self
            .t
            .iter_chains
            .get(&expr)
            .cloned()
            .ok_or(Error::Unsupported("iterator pipeline metadata", expr))?;
        let base_iter_ty = self.sub(chain.base_iter_ty);
        let base_item_ty = self.sub(chain.base_item_ty);
        let out_item_ty = self.sub(chain.out_item_ty);
        let opt_def = self.world.prelude_def("Option", true).ok_or(Error::Unsupported("Option", expr))?;
        let some_v = self.adt_variant_by_name(opt_def, "Some").unwrap();
        let none_v = self.adt_variant_by_name(opt_def, "None").unwrap();

        let base_val = self.operand(chain.base)?;
        if self.dead() {
            return Ok(V::Zst);
        }
        let raw_base_ty = self.adjusted_ty(chain.base);
        let iter_val = if chain.into_iter_def != NONE {
            let held = self.hold_temp(base_val, raw_base_ty)?;
            let released: Vec<Value> = match held {
                V::Mem(addr) => vec![addr],
                _ => Vec::new(),
            };
            let v = if let Some(inlined) = self.try_lower_std_method(chain.into_iter_def, &[(held, raw_base_ty)], base_iter_ty, expr)? {
                self.release_held(&released);
                inlined
            } else {
                let into_args = self.world.tys.tuple(&[raw_base_ty]);
                let into_abi = self.abi_for(chain.into_iter_def, into_args, expr)?;
                self.release_held(&released);
                self.call_args(&into_abi, &[(held, raw_base_ty)], base_iter_ty)?
            };
            if self.dead() {
                return Ok(V::Zst);
            }
            v
        } else {
            base_val
        };

        let (builtin_slice, next_info) = if chain.builtin_base {
            let (ptr, len, elem_ty, by_ref) = match self.world.tys.kind(base_iter_ty) {
                K::Array => {
                    let p = self.spill(iter_val, base_iter_ty)?;
                    let ptr = self.place_addr(p, base_iter_ty, expr)?;
                    let len = self.b.iconst(Type::I64, self.world.tys.b(base_iter_ty) as u128);
                    (ptr, len, self.world.tys.inner(base_iter_ty), false)
                }
                K::Ref | K::RefMut => {
                    let pointee = self.world.tys.inner(base_iter_ty);
                    match self.world.tys.kind(pointee) {
                        K::Slice => match iter_val {
                            V::Pair(ptr, len) => (ptr, len, self.world.tys.inner(pointee), true),
                            _ => return unsupported("pipeline slice base", expr),
                        },
                        K::Array => {
                            let ptr = self.scalar(iter_val, base_iter_ty)?;
                            let len = self.b.iconst(Type::I64, self.world.tys.b(pointee) as u128);
                            (ptr, len, self.world.tys.inner(pointee), true)
                        }
                        _ => return unsupported("pipeline ref base", expr),
                    }
                }
                _ => return unsupported("pipeline builtin base", expr),
            };
            let idx_v = self.b.declare_var(Type::I64);
            let z = self.b.iconst(Type::I64, 0);
            self.b.def_var(idx_v, z);
            (Some((ptr, len, elem_ty, by_ref, idx_v)), None)
        } else if let Some((ptr_off, end_off, elem_ty, _)) = self.slice_iter_offsets(base_iter_ty)? {
            let iter_place = self.spill(iter_val, base_iter_ty)?;
            let base_addr = self.place_addr(iter_place, base_iter_ty, expr)?;
            let ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), base_addr, ptr_off as i32);
            let end_or_len = self.b.load(Type::Ptr, MemFlags::aligned(8), base_addr, end_off as i32);
            let elem_lay = self.lay(elem_ty)?;
            let len = if elem_lay.size == 0 {
                self.b.cast(CastOp::Bitcast, Type::I64, end_or_len)
            } else {
                let end_i = self.b.cast(CastOp::Bitcast, Type::I64, end_or_len);
                let ptr_i = self.b.cast(CastOp::Bitcast, Type::I64, ptr);
                let diff = self.b.binary(BinaryOp::Isub, end_i, ptr_i);
                let es = self.b.iconst(Type::I64, elem_lay.size as u128);
                self.b.binary(BinaryOp::Udiv, diff, es)
            };
            let idx_v = self.b.declare_var(Type::I64);
            let z = self.b.iconst(Type::I64, 0);
            self.b.def_var(idx_v, z);
            (Some((ptr, len, elem_ty, true, idx_v)), None)
        } else {
            let base_opt_ty = self.world.tys.adt(opt_def, &[base_item_ty]);
            let next_method = self
                .world
                .lang_def("iterator")
                .and_then(|d| self.world.trait_method(d, "next"))
                .ok_or(Error::Unsupported("Iterator::next", expr))?;
            let next_args = self.world.tys.tuple(&[base_iter_ty]);
            let iter_ref = self.world.tys.reference(base_iter_ty, true);
            let iter_place = self.spill(iter_val, base_iter_ty)?;
            let iter_addr = self.place_addr(iter_place, base_iter_ty, expr)?;
            let iter_drop = self.needs_drop(base_iter_ty)?;
            (None, Some((next_method, next_args, iter_addr, iter_ref, base_opt_ty, iter_drop)))
        };

        let mut stage_vars: Vec<Option<(Variable, Option<Value>)>> = Vec::with_capacity(chain.stages.len());
        for stage in &chain.stages {
            match stage {
                IterStage::Enumerate => {
                    let v = self.b.declare_var(Type::I64);
                    let z = self.b.iconst(Type::I64, 0);
                    self.b.def_var(v, z);
                    stage_vars.push(Some((v, None)));
                }
                IterStage::Take(n_node) | IterStage::Skip(n_node) => {
                    let n_val = self.operand(*n_node)?;
                    if self.dead() {
                        return Ok(V::Zst);
                    }
                    let limit = self.scalar(n_val, Tys::USIZE)?;
                    let v = self.b.declare_var(Type::I64);
                    let z = self.b.iconst(Type::I64, 0);
                    self.b.def_var(v, z);
                    stage_vars.push(Some((v, Some(limit))));
                }
                IterStage::SkipWhile(_) => {
                    let v = self.b.declare_var(Type::I8);
                    let o = self.b.iconst(Type::I8, 1);
                    self.b.def_var(v, o);
                    stage_vars.push(Some((v, None)));
                }
                _ => stage_vars.push(None),
            }
        }

        let count_var = (tag == 40 || tag == 50).then(|| {
            let v = self.b.declare_var(Type::I64);
            let z = self.b.iconst(Type::I64, 0);
            self.b.def_var(v, z);
            v
        });
        let vec_state = if matches!(tag, 41 | 63 | 64 | 68 | 71) {
            let col_vec_ty = if tag == 41 {
                ret_ty
            } else if tag == 71 {
                let vec_def = self.world.prelude_def("Vec", true).ok_or(Error::Unsupported("Vec", expr))?;
                let mut vargs = vec![out_item_ty];
                if let Some(kinds) = self.world.param_kinds(vec_def) {
                    for idx in 1..kinds.len() {
                        if let Some(default) = self.world.param_default(vec_def, idx) {
                            let resolved = self.world.tys.subst(default, &vargs);
                            vargs.push(resolved);
                        }
                    }
                }
                self.world.tys.adt(vec_def, &vargs)
            } else {
                self.world.tys.arg(ret_ty, 0)
            };
            let col_elem_ty = if matches!(tag, 41 | 68 | 71) {
                out_item_ty
            } else {
                self.world.tys.arg(col_vec_ty, 0)
            };
            let vec_args = self.world.tys.args_small(col_vec_ty);
            let is_set = self.world.tys.kind(col_vec_ty) == K::Adt
                && matches!(self.world.name(self.world.tys.a(col_vec_ty)), "BTreeSet" | "HashSet");
            let new_def = self
                .world
                .ext_methods(col_vec_ty, "new", false)
                .first()
                .map(|&(d, _)| d)
                .ok_or(Error::Unsupported("Vec::new", expr))?;
            let push_name = if is_set { "insert" } else { "push" };
            let push_def = self
                .world
                .ext_methods(col_vec_ty, push_name, true)
                .first()
                .map(|&(d, _)| d)
                .ok_or(Error::Unsupported("Vec::push", expr))?;
            let push_args = self.world.tys.tuple(&vec_args);
            let vec_val = if let Some(inlined) = self.try_vec_or_string_ctor(new_def, &[], col_vec_ty, expr)? {
                inlined
            } else if let Some(inlined) = self.try_lower_std_call(new_def, &[], col_vec_ty, expr)? {
                inlined
            } else {
                let new_args = if is_set {
                    self.world.tys.tuple(&vec_args)
                } else {
                    self.world.tys.tuple(&[col_elem_ty])
                };
                let new_abi = self.abi_for(new_def, new_args, expr)?;
                self.call_args(&new_abi, &[], col_vec_ty)?
            };
            let vec_place = self.spill(vec_val, col_vec_ty)?;
            let vec_addr = self.place_addr(vec_place, col_vec_ty, expr)?;
            let vec_ref = self.world.tys.reference(col_vec_ty, true);
            let push_ret_ty = if is_set { Tys::BOOL } else { Tys::UNIT };
            Some((
                vec_place,
                vec_addr,
                vec_ref,
                push_def,
                push_args,
                col_vec_ty,
                col_elem_ty,
                push_ret_ty,
            ))
        } else {
            None
        };
        let part_right_state = if tag == 68 {
            let (_, _, vec_ref, _, _, col_vec_ty, col_elem_ty, _) = *vec_state.as_ref().unwrap();
            let new_def = self
                .world
                .ext_methods(col_vec_ty, "new", false)
                .first()
                .map(|&(d, _)| d)
                .ok_or(Error::Unsupported("Vec::new", expr))?;
            let vec_val = if let Some(inlined) = self.try_vec_or_string_ctor(new_def, &[], col_vec_ty, expr)? {
                inlined
            } else if let Some(inlined) = self.try_lower_std_call(new_def, &[], col_vec_ty, expr)? {
                inlined
            } else {
                let new_args = self.world.tys.tuple(&[col_elem_ty]);
                let new_abi = self.abi_for(new_def, new_args, expr)?;
                self.call_args(&new_abi, &[], col_vec_ty)?
            };
            let right_place = self.spill(vec_val, col_vec_ty)?;
            let right_addr = self.place_addr(right_place, col_vec_ty, expr)?;
            Some((right_place, right_addr, vec_ref))
        } else {
            None
        };
        let collect_failed = matches!(tag, 63 | 64).then(|| {
            let v = self.b.declare_var(Type::I8);
            let z = self.b.iconst(Type::I8, 0);
            self.b.def_var(v, z);
            v
        });
        let str_state = if tag == 42 {
            let new_def = self
                .world
                .ext_methods(ret_ty, "new", false)
                .first()
                .map(|&(d, _)| d)
                .ok_or(Error::Unsupported("String::new", expr))?;
            let is_char = self.world.tys.kind(out_item_ty) == K::Char;
            let push_name = if is_char { "push" } else { "push_str" };
            let push_def = self
                .world
                .ext_methods(ret_ty, push_name, true)
                .first()
                .map(|&(d, _)| d)
                .ok_or(Error::Unsupported("String::push", expr))?;
            let sval = if let Some(inlined) = self.try_vec_or_string_ctor(new_def, &[], ret_ty, expr)? {
                inlined
            } else {
                let new_abi = self.abi_for(new_def, Tys::UNIT, expr)?;
                self.call_args(&new_abi, &[], ret_ty)?
            };
            let splace = self.spill(sval, ret_ty)?;
            let saddr = self.place_addr(splace, ret_ty, expr)?;
            let sref = self.world.tys.reference(ret_ty, true);
            Some((splace, saddr, sref, push_def, is_char))
        } else {
            None
        };
        let map_state = if tag == 43 || tag == 62 {
            let margs = self.world.tys.args_small(ret_ty);
            let new_def = self
                .world
                .ext_methods(ret_ty, "new", false)
                .first()
                .map(|&(d, _)| d)
                .ok_or(Error::Unsupported("Map/Set::new", expr))?;
            let ins_def = self
                .world
                .ext_methods(ret_ty, "insert", true)
                .first()
                .map(|&(d, _)| d)
                .ok_or(Error::Unsupported("Map/Set::insert", expr))?;
            let mtup = self.world.tys.tuple(&margs);
            let mval = if let Some(inlined) = self.try_lower_std_call(new_def, &[], ret_ty, expr)? {
                inlined
            } else {
                let new_abi = self.abi_for(new_def, mtup, expr)?;
                self.call_args(&new_abi, &[], ret_ty)?
            };
            let mplace = self.spill(mval, ret_ty)?;
            let maddr = self.place_addr(mplace, ret_ty, expr)?;
            let mref = self.world.tys.reference(ret_ty, true);
            let ext_sig = self.world.ext_def_ty(ins_def);
            let ins_sig = self.world.subst_ty(ext_sig, &margs);
            let ins_ret = *self.world.tys.args_of(ins_sig).last().expect("ret");
            Some((mplace, maddr, mref, ins_def, mtup, ins_ret))
        } else {
            None
        };
        let num_acc = if tag == 44 || tag == 45 {
            let k = self.world.tys.kind(ret_ty);
            let ir = if k.is_float() {
                if k == K::F32 { Type::F32 } else { Type::F64 }
            } else {
                int_ir(k)
            };
            let init = if tag == 44 {
                if k == K::F32 {
                    self.b.f32const(0.0)
                } else if k == K::F64 {
                    self.b.f64const(0.0)
                } else {
                    self.b.iconst(ir, 0)
                }
            } else if k == K::F32 {
                self.b.f32const(1.0)
            } else if k == K::F64 {
                self.b.f64const(1.0)
            } else {
                self.b.iconst(ir, 1)
            };
            let v = self.b.declare_var(ir);
            self.b.def_var(v, init);
            Some(v)
        } else {
            None
        };
        let fold_place = if tag == 51 {
            let init_val = self.operand(args[0])?;
            if self.dead() {
                return Ok(V::Zst);
            }
            Some(self.spill(init_val, ret_ty)?)
        } else {
            None
        };
        let dest = if matches!(tag, 46..=50 | 53..=59 | 61 | 63 | 64 | 69) {
            let d = self.dest(ret_ty)?;
            match tag {
                46 => {
                    if let Some(dp) = d {
                        let z = self.b.iconst(Type::I8, 0);
                        self.store(dp, V::Scalar(z), ret_ty)?;
                    }
                }
                47 => {
                    if let Some(dp) = d {
                        let o = self.b.iconst(Type::I8, 1);
                        self.store(dp, V::Scalar(o), ret_ty)?;
                    }
                }
                48..=50 | 53..=59 | 61 => {
                    if let Some(dp) = d {
                        let out_opt = self.world.tys.a(ret_ty);
                        let out_none = self.adt_variant_by_name(out_opt, "None").unwrap();
                        let nv = self.construct(ret_ty, out_none, &[])?;
                        self.store(dp, nv, ret_ty)?;
                    }
                }
                69 => {
                    if let Some(dp) = d {
                        let out_adt = self.world.tys.a(ret_ty);
                        let ok_name = if self.world.name(out_adt) == "Result" { "Ok" } else { "Some" };
                        if let Some(ok_v) = self.adt_variant_by_name(out_adt, ok_name) {
                            let ov = self.construct(ret_ty, ok_v, &[V::Zst])?;
                            self.store(dp, ov, ret_ty)?;
                        }
                    }
                }
                _ => {}
            }
            d
        } else {
            None
        };
        let has_best_var = matches!(tag, 53..=59).then(|| {
            let v = self.b.declare_var(Type::I8);
            let z = self.b.iconst(Type::I8, 0);
            self.b.def_var(v, z);
            v
        });
        let best_place = if matches!(tag, 53..=59) {
            let lay = self.lay(out_item_ty)?;
            if lay.size == 0 {
                Some(Place::Zst)
            } else {
                let s = self.slot(lay.size, lay.align)?;
                Some(Place::Mem(s, None))
            }
        } else {
            None
        };
        let best_key_ty = if matches!(tag, 55 | 56) {
            let callable = args[0];
            if self.src.kind(callable) == N::ExprClosure {
                let cty = self.node_ty(callable);
                let cid = self.world.tys.a(cty) as usize;
                let cargs = self.world.tys.args_small(cty);
                let raw = self.world.subst_ty(self.world.closures[cid].ret, &cargs);
                Some(self.world.normalize_deep(raw))
            } else {
                let cty = self.adjusted_ty(callable);
                match self.world.tys.kind(cty) {
                    K::Closure => {
                        let cid = self.world.tys.a(cty) as usize;
                        let cargs = self.world.tys.args_small(cty);
                        let raw = self.world.subst_ty(self.world.closures[cid].ret, &cargs);
                        Some(self.world.normalize_deep(raw))
                    }
                    K::FnPtr => Some(*self.world.tys.args_of(cty).last().expect("ret")),
                    K::FnDef => {
                        let def = self.world.tys.a(cty);
                        let fargs = self.world.tys.args_small(cty);
                        let ext_sig = self.world.ext_def_ty(def);
                        let sig = self.world.subst_ty(ext_sig, &fargs);
                        Some(*self.world.tys.args_of(sig).last().expect("ret"))
                    }
                    _ => None,
                }
            }
        } else {
            None
        };
        let best_key_place = if let Some(kty) = best_key_ty {
            let lay = self.lay(kty)?;
            if lay.size == 0 {
                Some(Place::Zst)
            } else {
                let s = self.slot(lay.size, lay.align)?;
                Some(Place::Mem(s, None))
            }
        } else {
            None
        };

        let header = self.b.create_block();
        let body = self.b.create_block();
        let exit = self.b.create_block();
        self.b.jump(header, &[]);
        self.b.switch_to_block(header);

        let mut cur_val = if let Some((ptr, len, elem_ty, by_ref, idx_v)) = builtin_slice {
            let idx = self.b.use_var(idx_v);
            let more = self.b.icmp(IntCC::Ult, idx, len);
            self.b.brif(more, body, &[], exit, &[]);
            self.b.switch_to_block(body);
            let one = self.b.iconst(Type::I64, 1);
            let nxt = self.b.binary(BinaryOp::Iadd, idx, one);
            self.b.def_var(idx_v, nxt);
            let elem_lay = self.lay(elem_ty)?;
            let eptr = if elem_lay.size == 0 {
                ptr
            } else {
                let sz = self.b.iconst(Type::I64, elem_lay.size as u128);
                let mul = self.b.binary(BinaryOp::Imul, idx, sz);
                let off = self.b.cast(CastOp::Bitcast, Type::Ptr, mul);
                self.b.binary(BinaryOp::Iadd, ptr, off)
            };
            if by_ref {
                V::Scalar(eptr)
            } else if elem_lay.size == 0 {
                V::Zst
            } else {
                self.read(Place::Mem(eptr, None), elem_ty)?
            }
        } else {
            let &(next_method, next_args, iter_addr, iter_ref, base_opt_ty, _) = next_info.as_ref().unwrap();
            let next_val =
                if let Some(v) = self.try_lower_std_method(next_method, &[(V::Scalar(iter_addr), iter_ref)], base_opt_ty, expr)? {
                    v
                } else {
                    let next_abi = self.abi_for(next_method, next_args, expr)?;
                    self.call_args(&next_abi, &[(V::Scalar(iter_addr), iter_ref)], base_opt_ty)?
                };
            let next_place = self.spill(next_val, base_opt_ty)?;
            if let Some(cond) = self.variant_test(next_place, base_opt_ty, some_v)? {
                self.b.brif(cond, body, &[], exit, &[]);
            } else {
                self.b.jump(body, &[]);
            }
            self.b.switch_to_block(body);
            let ep = self.project_field_any(next_place, base_opt_ty, some_v, 0, expr)?;
            self.read(ep, base_item_ty)?
        };

        let mut cur_ty = base_item_ty;
        for (si, stage) in chain.stages.iter().enumerate() {
            if self.dead() {
                break;
            }
            match stage {
                IterStage::Filter(pred) => {
                    let espill = self.spill(cur_val, cur_ty)?;
                    let eaddr = self.place_addr(espill, cur_ty, expr)?;
                    let iref = self.world.tys.reference(cur_ty, false);
                    let keep = self.eval_closure(*pred, &[(V::Scalar(eaddr), iref)])?;
                    if !self.dead() {
                        let kb = self.scalar(keep, Tys::BOOL)?;
                        let keep_bb = self.b.create_block();
                        let drop_bb = self.b.create_block();
                        self.b.brif(kb, keep_bb, &[], drop_bb, &[]);
                        self.b.switch_to_block(drop_bb);
                        if self.needs_drop(cur_ty)? {
                            let pad = self.cleanup_pad()?;
                            self.drop_glue(eaddr, cur_ty, pad)?;
                        }
                        self.b.jump(header, &[]);
                        self.b.switch_to_block(keep_bb);
                        cur_val = self.read(espill, cur_ty)?;
                    }
                }
                IterStage::Map(f, mapped_ty) => {
                    let next_ty = self.sub(*mapped_ty);
                    cur_val = self.eval_closure(*f, &[(cur_val, cur_ty)])?;
                    cur_ty = next_ty;
                }
                IterStage::FilterMap(f, fm_opt_ty, fm_out_ty) => {
                    let fm_opt = self.sub(*fm_opt_ty);
                    let fm_out = self.sub(*fm_out_ty);
                    let mapped = self.eval_closure(*f, &[(cur_val, cur_ty)])?;
                    if !self.dead() {
                        let mplace = self.spill(mapped, fm_opt)?;
                        let some_bb = self.b.create_block();
                        if let Some(cond) = self.variant_test(mplace, fm_opt, some_v)? {
                            self.b.brif(cond, some_bb, &[], header, &[]);
                        } else {
                            self.b.jump(some_bb, &[]);
                        }
                        self.b.switch_to_block(some_bb);
                        let ep = self.project_field_any(mplace, fm_opt, some_v, 0, expr)?;
                        cur_val = self.read(ep, fm_out)?;
                        cur_ty = fm_out;
                    }
                }
                IterStage::TakeWhile(pred) => {
                    let espill = self.spill(cur_val, cur_ty)?;
                    let eaddr = self.place_addr(espill, cur_ty, expr)?;
                    let iref = self.world.tys.reference(cur_ty, false);
                    let keep = self.eval_closure(*pred, &[(V::Scalar(eaddr), iref)])?;
                    if !self.dead() {
                        let kb = self.scalar(keep, Tys::BOOL)?;
                        let keep_bb = self.b.create_block();
                        let stop_bb = self.b.create_block();
                        self.b.brif(kb, keep_bb, &[], stop_bb, &[]);
                        self.b.switch_to_block(stop_bb);
                        if self.needs_drop(cur_ty)? {
                            let pad = self.cleanup_pad()?;
                            self.drop_glue(eaddr, cur_ty, pad)?;
                        }
                        self.b.jump(exit, &[]);
                        self.b.switch_to_block(keep_bb);
                        cur_val = self.read(espill, cur_ty)?;
                    }
                }
                IterStage::SkipWhile(pred) => {
                    let (flag_var, _) = stage_vars[si].unwrap();
                    let espill = self.spill(cur_val, cur_ty)?;
                    let eaddr = self.place_addr(espill, cur_ty, expr)?;
                    let iref = self.world.tys.reference(cur_ty, false);
                    let skipping = self.b.use_var(flag_var);
                    let check_bb = self.b.create_block();
                    let pass_bb = self.b.create_block();
                    let skip_bb = self.b.create_block();
                    let stop_skip_bb = self.b.create_block();
                    self.b.brif(skipping, check_bb, &[], pass_bb, &[]);
                    self.b.switch_to_block(check_bb);
                    let do_skip = self.eval_closure(*pred, &[(V::Scalar(eaddr), iref)])?;
                    if !self.dead() {
                        let sb = self.scalar(do_skip, Tys::BOOL)?;
                        self.b.brif(sb, skip_bb, &[], stop_skip_bb, &[]);
                    }
                    self.b.switch_to_block(skip_bb);
                    if self.needs_drop(cur_ty)? {
                        let pad = self.cleanup_pad()?;
                        self.drop_glue(eaddr, cur_ty, pad)?;
                    }
                    self.b.jump(header, &[]);
                    self.b.switch_to_block(stop_skip_bb);
                    let zero8 = self.b.iconst(Type::I8, 0);
                    self.b.def_var(flag_var, zero8);
                    self.b.jump(pass_bb, &[]);
                    self.b.switch_to_block(pass_bb);
                    cur_val = self.read(espill, cur_ty)?;
                }
                IterStage::Inspect(f) => {
                    let espill = self.spill(cur_val, cur_ty)?;
                    let eaddr = self.place_addr(espill, cur_ty, expr)?;
                    let iref = self.world.tys.reference(cur_ty, false);
                    let _ = self.eval_closure(*f, &[(V::Scalar(eaddr), iref)])?;
                    if !self.dead() {
                        cur_val = self.read(espill, cur_ty)?;
                    }
                }
                IterStage::Enumerate => {
                    let (idx_var, _) = stage_vars[si].unwrap();
                    let idx = self.b.use_var(idx_var);
                    let one = self.b.iconst(Type::I64, 1);
                    let nxt = self.b.binary(BinaryOp::Iadd, idx, one);
                    self.b.def_var(idx_var, nxt);
                    let tup_ty = self.world.tys.tuple(&[Tys::USIZE, cur_ty]);
                    cur_val = self.construct(tup_ty, NONE, &[V::Scalar(idx), cur_val])?;
                    cur_ty = tup_ty;
                }
                IterStage::Take(_) => {
                    let (cnt_var, limit_opt) = stage_vars[si].unwrap();
                    let limit = limit_opt.unwrap();
                    let cnt = self.b.use_var(cnt_var);
                    let under = self.b.icmp(IntCC::Ult, cnt, limit);
                    let ok_bb = self.b.create_block();
                    let stop_bb = self.b.create_block();
                    self.b.brif(under, ok_bb, &[], stop_bb, &[]);
                    self.b.switch_to_block(stop_bb);
                    if self.needs_drop(cur_ty)? {
                        let espill = self.spill(cur_val, cur_ty)?;
                        let eaddr = self.place_addr(espill, cur_ty, expr)?;
                        let pad = self.cleanup_pad()?;
                        self.drop_glue(eaddr, cur_ty, pad)?;
                    }
                    self.b.jump(exit, &[]);
                    self.b.switch_to_block(ok_bb);
                    let one = self.b.iconst(Type::I64, 1);
                    let nxt = self.b.binary(BinaryOp::Iadd, cnt, one);
                    self.b.def_var(cnt_var, nxt);
                }
                IterStage::Skip(_) => {
                    let (cnt_var, limit_opt) = stage_vars[si].unwrap();
                    let limit = limit_opt.unwrap();
                    let cnt = self.b.use_var(cnt_var);
                    let skipping = self.b.icmp(IntCC::Ult, cnt, limit);
                    let skip_bb = self.b.create_block();
                    let ok_bb = self.b.create_block();
                    self.b.brif(skipping, skip_bb, &[], ok_bb, &[]);
                    self.b.switch_to_block(skip_bb);
                    let one = self.b.iconst(Type::I64, 1);
                    let nxt = self.b.binary(BinaryOp::Iadd, cnt, one);
                    self.b.def_var(cnt_var, nxt);
                    if self.needs_drop(cur_ty)? {
                        let espill = self.spill(cur_val, cur_ty)?;
                        let eaddr = self.place_addr(espill, cur_ty, expr)?;
                        let pad = self.cleanup_pad()?;
                        self.drop_glue(eaddr, cur_ty, pad)?;
                    }
                    self.b.jump(header, &[]);
                    self.b.switch_to_block(ok_bb);
                }
                IterStage::Copied(inner_ty) => {
                    let t = self.sub(*inner_ty);
                    let ptr = self.scalar(cur_val, cur_ty)?;
                    let tlay = self.lay(t)?;
                    cur_val = if tlay.size == 0 {
                        V::Zst
                    } else {
                        self.read(Place::Mem(ptr, None), t)?
                    };
                    cur_ty = t;
                }
                IterStage::Cloned(inner_ty, clone_fn) => {
                    let t = self.sub(*inner_ty);
                    let ptr = self.scalar(cur_val, cur_ty)?;
                    cur_val = self.lower_clone_value(ptr, t, *clone_fn, expr)?;
                    cur_ty = t;
                }
            }
        }

        if !self.dead() {
            match tag {
                40 => {
                    let cv = count_var.unwrap();
                    let cur = self.b.use_var(cv);
                    let one = self.b.iconst(Type::I64, 1);
                    let nxt = self.b.binary(BinaryOp::Iadd, cur, one);
                    self.b.def_var(cv, nxt);
                    if self.needs_drop(cur_ty)? {
                        let espill = self.spill(cur_val, cur_ty)?;
                        let eaddr = self.place_addr(espill, cur_ty, expr)?;
                        let pad = self.cleanup_pad()?;
                        self.drop_glue(eaddr, cur_ty, pad)?;
                    }
                    self.b.jump(header, &[]);
                }
                41 | 71 => {
                    let (_, vec_addr, vec_ref, push_def, push_args, _, _, push_ret_ty) = *vec_state.as_ref().unwrap();
                    let call_vals = [(V::Scalar(vec_addr), vec_ref), (cur_val, out_item_ty)];
                    if self.try_lower_std_method(push_def, &call_vals, push_ret_ty, expr)?.is_none() {
                        let push_abi = self.abi_for(push_def, push_args, expr)?;
                        let _ = self.call_args(&push_abi, &call_vals, push_ret_ty)?;
                    }
                    if !self.dead() {
                        self.b.jump(header, &[]);
                    }
                }
                63 => {
                    let (_, vec_addr, vec_ref, push_def, push_args, col_vec_ty, col_elem_ty, push_ret_ty) = *vec_state.as_ref().unwrap();
                    let item_adt = self.world.tys.a(cur_ty);
                    let ok_v = self
                        .adt_variant_by_name(item_adt, "Ok")
                        .ok_or(Error::Unsupported("Result::Ok", expr))?;
                    let err_v = self
                        .adt_variant_by_name(item_adt, "Err")
                        .ok_or(Error::Unsupported("Result::Err", expr))?;
                    let err_ty = self.world.tys.arg(ret_ty, 1);
                    let ip = self.spill(cur_val, cur_ty)?;
                    let is_ok = self.variant_test(ip, cur_ty, ok_v)?;
                    let ok_bb = self.b.create_block();
                    let err_bb = self.b.create_block();
                    if let Some(cond) = is_ok {
                        self.b.brif(cond, ok_bb, &[], err_bb, &[]);
                    } else {
                        self.b.jump(ok_bb, &[]);
                    }
                    self.b.switch_to_block(ok_bb);
                    let ok_f = self.project_field(ip, cur_ty, ok_v, 0, expr)?;
                    let ok_val = self.read(ok_f, col_elem_ty)?;
                    let call_vals = [(V::Scalar(vec_addr), vec_ref), (ok_val, col_elem_ty)];
                    if self.try_lower_std_method(push_def, &call_vals, push_ret_ty, expr)?.is_none() {
                        let push_abi = self.abi_for(push_def, push_args, expr)?;
                        let _ = self.call_args(&push_abi, &call_vals, push_ret_ty)?;
                    }
                    if !self.dead() {
                        self.b.jump(header, &[]);
                    }
                    self.b.switch_to_block(err_bb);
                    let err_f = self.project_field(ip, cur_ty, err_v, 0, expr)?;
                    let err_val = self.read(err_f, err_ty)?;
                    let ret_adt = self.world.tys.a(ret_ty);
                    let ret_err_v = self
                        .adt_variant_by_name(ret_adt, "Err")
                        .ok_or(Error::Unsupported("Result::Err", expr))?;
                    let ev = self.construct(ret_ty, ret_err_v, &[err_val])?;
                    if let Some(d) = dest {
                        self.store(d, ev, ret_ty)?;
                    }
                    if self.needs_drop(col_vec_ty)? {
                        let pad = self.cleanup_pad()?;
                        self.drop_glue(vec_addr, col_vec_ty, pad)?;
                    }
                    let one = self.b.iconst(Type::I8, 1);
                    self.b.def_var(collect_failed.unwrap(), one);
                    self.b.jump(exit, &[]);
                }
                64 => {
                    let (_, vec_addr, vec_ref, push_def, push_args, col_vec_ty, col_elem_ty, push_ret_ty) = *vec_state.as_ref().unwrap();
                    let item_adt = self.world.tys.a(cur_ty);
                    let some_v_in = self
                        .adt_variant_by_name(item_adt, "Some")
                        .ok_or(Error::Unsupported("Option::Some", expr))?;
                    let ip = self.spill(cur_val, cur_ty)?;
                    let is_some = self.variant_test(ip, cur_ty, some_v_in)?;
                    let some_bb = self.b.create_block();
                    let none_bb = self.b.create_block();
                    if let Some(cond) = is_some {
                        self.b.brif(cond, some_bb, &[], none_bb, &[]);
                    } else {
                        self.b.jump(some_bb, &[]);
                    }
                    self.b.switch_to_block(some_bb);
                    let sf = self.project_field(ip, cur_ty, some_v_in, 0, expr)?;
                    let sval = self.read(sf, col_elem_ty)?;
                    let call_vals = [(V::Scalar(vec_addr), vec_ref), (sval, col_elem_ty)];
                    if self.try_lower_std_method(push_def, &call_vals, push_ret_ty, expr)?.is_none() {
                        let push_abi = self.abi_for(push_def, push_args, expr)?;
                        let _ = self.call_args(&push_abi, &call_vals, push_ret_ty)?;
                    }
                    if !self.dead() {
                        self.b.jump(header, &[]);
                    }
                    self.b.switch_to_block(none_bb);
                    let ret_adt = self.world.tys.a(ret_ty);
                    let ret_none_v = self
                        .adt_variant_by_name(ret_adt, "None")
                        .ok_or(Error::Unsupported("Option::None", expr))?;
                    let nv = self.construct(ret_ty, ret_none_v, &[])?;
                    if let Some(d) = dest {
                        self.store(d, nv, ret_ty)?;
                    }
                    if self.needs_drop(col_vec_ty)? {
                        let pad = self.cleanup_pad()?;
                        self.drop_glue(vec_addr, col_vec_ty, pad)?;
                    }
                    let one = self.b.iconst(Type::I8, 1);
                    self.b.def_var(collect_failed.unwrap(), one);
                    self.b.jump(exit, &[]);
                }
                42 => {
                    let (_, saddr, sref, push_def, is_char) = *str_state.as_ref().unwrap();
                    if is_char {
                        let call_vals = [(V::Scalar(saddr), sref), (cur_val, Tys::CHAR)];
                        if self.try_lower_std_method(push_def, &call_vals, Tys::UNIT, expr)?.is_none() {
                            let push_abi = self.abi_for(push_def, Tys::UNIT, expr)?;
                            let _ = self.call_args(&push_abi, &call_vals, Tys::UNIT)?;
                        }
                        if !self.dead() {
                            self.b.jump(header, &[]);
                        }
                    } else if self.world.tys.kind(cur_ty) == K::Ref && self.world.tys.inner(cur_ty) == Tys::STR {
                        let call_vals = [(V::Scalar(saddr), sref), (cur_val, cur_ty)];
                        if self.try_lower_std_method(push_def, &call_vals, Tys::UNIT, expr)?.is_none() {
                            let push_abi = self.abi_for(push_def, Tys::UNIT, expr)?;
                            let _ = self.call_args(&push_abi, &call_vals, Tys::UNIT)?;
                        }
                        if !self.dead() {
                            self.b.jump(header, &[]);
                        }
                    } else if self.world.tys.kind(cur_ty) == K::Adt {
                        let sp = self.spill(cur_val, cur_ty)?;
                        let sa = self.place_addr(sp, cur_ty, expr)?;
                        let str_ref = self.world.tys.reference(Tys::STR, false);
                        let sv = if let Some(inlined) = self.try_inline_deref(sa, cur_ty, Tys::STR)? {
                            inlined
                        } else {
                            let deref_fn = self
                                .world
                                .lang_def("deref")
                                .and_then(|d| self.world.trait_method(d, "deref"))
                                .ok_or(Error::Unsupported("Deref", expr))?;
                            let dargs = self.world.tys.tuple(&[cur_ty]);
                            let dabi = self.abi_for(deref_fn, dargs, expr)?;
                            let cref = self.world.tys.reference(cur_ty, false);
                            self.call_args(&dabi, &[(V::Scalar(sa), cref)], str_ref)?
                        };
                        let call_vals = [(V::Scalar(saddr), sref), (sv, str_ref)];
                        if self.try_lower_std_method(push_def, &call_vals, Tys::UNIT, expr)?.is_none() {
                            let push_abi = self.abi_for(push_def, Tys::UNIT, expr)?;
                            let _ = self.call_args(&push_abi, &call_vals, Tys::UNIT)?;
                        }
                        if self.needs_drop(cur_ty)? {
                            let pad = self.cleanup_pad()?;
                            self.drop_glue(sa, cur_ty, pad)?;
                        }
                        if !self.dead() {
                            self.b.jump(header, &[]);
                        }
                    } else {
                        return unsupported("String::collect item type", expr);
                    }
                }
                43 => {
                    let (_, maddr, mref, ins_def, mtup, ins_ret) = *map_state.as_ref().unwrap();
                    let kty = self.world.tys.arg(ret_ty, 0);
                    let vty = self.world.tys.arg(ret_ty, 1);
                    let pp = self.spill(cur_val, cur_ty)?;
                    let kp = self.project_field(pp, cur_ty, NONE, 0, expr)?;
                    let vp = self.project_field(pp, cur_ty, NONE, 1, expr)?;
                    let kv = self.read(kp, kty)?;
                    let vv = self.read(vp, vty)?;
                    let call_vals = [(V::Scalar(maddr), mref), (kv, kty), (vv, vty)];
                    let old = if let Some(v) = self.try_lower_std_method(ins_def, &call_vals, ins_ret, expr)? {
                        v
                    } else {
                        let ins_abi = self.abi_for(ins_def, mtup, expr)?;
                        self.call_args(&ins_abi, &call_vals, ins_ret)?
                    };
                    if !self.dead() && self.needs_drop(ins_ret)? {
                        let op = self.spill(old, ins_ret)?;
                        let oa = self.place_addr(op, ins_ret, expr)?;
                        let pad = self.cleanup_pad()?;
                        self.drop_glue(oa, ins_ret, pad)?;
                    }
                    if !self.dead() {
                        self.b.jump(header, &[]);
                    }
                }
                62 => {
                    let (_, maddr, mref, ins_def, mtup, ins_ret) = *map_state.as_ref().unwrap();
                    let call_vals = [(V::Scalar(maddr), mref), (cur_val, cur_ty)];
                    if self.try_lower_std_method(ins_def, &call_vals, ins_ret, expr)?.is_none() {
                        let ins_abi = self.abi_for(ins_def, mtup, expr)?;
                        let _ = self.call_args(&ins_abi, &call_vals, ins_ret)?;
                    }
                    if !self.dead() {
                        self.b.jump(header, &[]);
                    }
                }
                44 | 45 => {
                    let acc_v = num_acc.unwrap();
                    let cur = self.b.use_var(acc_v);
                    let (val, val_ty) = if self.world.tys.kind(cur_ty) == K::Ref {
                        let ptr = self.scalar(cur_val, cur_ty)?;
                        let inner = self.world.tys.inner(cur_ty);
                        (self.read(Place::Mem(ptr, None), inner)?, inner)
                    } else {
                        (cur_val, cur_ty)
                    };
                    if val_ty != ret_ty {
                        return unsupported("iterator sum/product item type mismatch", expr);
                    }
                    let item_sc = self.scalar(val, val_ty)?;
                    let k = self.world.tys.kind(ret_ty);
                    let op = if tag == 44 {
                        if k.is_float() { BinaryOp::Fadd } else { BinaryOp::Iadd }
                    } else if k.is_float() {
                        BinaryOp::Fmul
                    } else {
                        BinaryOp::Imul
                    };
                    let nxt = self.b.binary(op, cur, item_sc);
                    self.b.def_var(acc_v, nxt);
                    self.b.jump(header, &[]);
                }
                46 => {
                    let res = self.eval_closure(args[0], &[(cur_val, cur_ty)])?;
                    if !self.dead() {
                        let b = self.scalar(res, Tys::BOOL)?;
                        let hit = self.b.create_block();
                        self.b.brif(b, hit, &[], header, &[]);
                        self.b.switch_to_block(hit);
                        if let Some(d) = dest {
                            let o = self.b.iconst(Type::I8, 1);
                            self.store(d, V::Scalar(o), ret_ty)?;
                        }
                        self.b.jump(exit, &[]);
                    }
                }
                47 => {
                    let res = self.eval_closure(args[0], &[(cur_val, cur_ty)])?;
                    if !self.dead() {
                        let b = self.scalar(res, Tys::BOOL)?;
                        let miss = self.b.create_block();
                        self.b.brif(b, header, &[], miss, &[]);
                        self.b.switch_to_block(miss);
                        if let Some(d) = dest {
                            let z = self.b.iconst(Type::I8, 0);
                            self.store(d, V::Scalar(z), ret_ty)?;
                        }
                        self.b.jump(exit, &[]);
                    }
                }
                48 => {
                    let espill = self.spill(cur_val, cur_ty)?;
                    let eaddr = self.place_addr(espill, cur_ty, expr)?;
                    let iref = self.world.tys.reference(cur_ty, false);
                    let res = self.eval_closure(args[0], &[(V::Scalar(eaddr), iref)])?;
                    if !self.dead() {
                        let b = self.scalar(res, Tys::BOOL)?;
                        let hit = self.b.create_block();
                        let drop_bb = self.b.create_block();
                        self.b.brif(b, hit, &[], drop_bb, &[]);
                        self.b.switch_to_block(hit);
                        let reloaded = self.read(espill, cur_ty)?;
                        let sv = self.construct(ret_ty, some_v, &[reloaded])?;
                        if let Some(d) = dest {
                            self.store(d, sv, ret_ty)?;
                        }
                        self.b.jump(exit, &[]);
                        self.b.switch_to_block(drop_bb);
                        if self.needs_drop(cur_ty)? {
                            let pad = self.cleanup_pad()?;
                            self.drop_glue(eaddr, cur_ty, pad)?;
                        }
                        self.b.jump(header, &[]);
                    }
                }
                49 => {
                    let res = self.eval_closure(args[0], &[(cur_val, cur_ty)])?;
                    if !self.dead() {
                        let rplace = self.spill(res, ret_ty)?;
                        let hit = self.b.create_block();
                        if let Some(cond) = self.variant_test(rplace, ret_ty, some_v)? {
                            self.b.brif(cond, hit, &[], header, &[]);
                        } else {
                            self.b.jump(hit, &[]);
                        }
                        self.b.switch_to_block(hit);
                        let rv = self.read(rplace, ret_ty)?;
                        if let Some(d) = dest {
                            self.store(d, rv, ret_ty)?;
                        }
                        self.b.jump(exit, &[]);
                    }
                }
                50 => {
                    let cv = count_var.unwrap();
                    let res = self.eval_closure(args[0], &[(cur_val, cur_ty)])?;
                    if !self.dead() {
                        let b = self.scalar(res, Tys::BOOL)?;
                        let hit = self.b.create_block();
                        let cont = self.b.create_block();
                        self.b.brif(b, hit, &[], cont, &[]);
                        self.b.switch_to_block(hit);
                        let idx = self.b.use_var(cv);
                        let sv = self.construct(ret_ty, some_v, &[V::Scalar(idx)])?;
                        if let Some(d) = dest {
                            self.store(d, sv, ret_ty)?;
                        }
                        self.b.jump(exit, &[]);
                        self.b.switch_to_block(cont);
                        let cur = self.b.use_var(cv);
                        let one = self.b.iconst(Type::I64, 1);
                        let nxt = self.b.binary(BinaryOp::Iadd, cur, one);
                        self.b.def_var(cv, nxt);
                        self.b.jump(header, &[]);
                    }
                }
                51 => {
                    let acc_p = fold_place.unwrap();
                    let acc_val = self.read(acc_p, ret_ty)?;
                    let new_acc = self.eval_closure(args[1], &[(acc_val, ret_ty), (cur_val, cur_ty)])?;
                    if !self.dead() {
                        self.store(acc_p, new_acc, ret_ty)?;
                        self.b.jump(header, &[]);
                    }
                }
                52 => {
                    let _ = self.eval_closure(args[0], &[(cur_val, cur_ty)])?;
                    if !self.dead() {
                        self.b.jump(header, &[]);
                    }
                }
                53..=58 => {
                    let hb_var = has_best_var.unwrap();
                    let bp = best_place.unwrap();
                    let espill = self.spill(cur_val, cur_ty)?;
                    let eaddr = self.place_addr(espill, cur_ty, expr)?;
                    let iref = self.world.tys.reference(cur_ty, false);
                    let cur_key = if matches!(tag, 55 | 56) {
                        Some(self.eval_closure(args[0], &[(V::Scalar(eaddr), iref)])?)
                    } else {
                        None
                    };
                    if !self.dead() {
                        let has = self.b.use_var(hb_var);
                        let first_bb = self.b.create_block();
                        let cmp_bb = self.b.create_block();
                        let replace_bb = self.b.create_block();
                        let drop_cur_bb = self.b.create_block();
                        self.b.brif(has, cmp_bb, &[], first_bb, &[]);
                        self.b.switch_to_block(first_bb);
                        let v = self.read(espill, cur_ty)?;
                        self.store(bp, v, cur_ty)?;
                        if let (Some(kv), Some(kp), Some(kty)) = (cur_key, best_key_place, best_key_ty) {
                            self.store(kp, kv, kty)?;
                        }
                        let one8 = self.b.iconst(Type::I8, 1);
                        self.b.def_var(hb_var, one8);
                        self.b.jump(header, &[]);
                        self.b.switch_to_block(cmp_bb);
                        let baddr = self.place_addr(bp, cur_ty, expr)?;
                        let take_new = match tag {
                            53 | 54 => {
                                let ord_def = self.world.path_def("core::cmp::Ordering").unwrap();
                                let ord_ty = self.world.tys.adt(ord_def, &[]);
                                let target_v = if tag == 53 {
                                    self.adt_variant_by_name(ord_def, "Less").unwrap()
                                } else {
                                    self.adt_variant_by_name(ord_def, "Greater").unwrap()
                                };
                                let ord_val = self.eval_closure(args[0], &[(V::Scalar(baddr), iref), (V::Scalar(eaddr), iref)])?;
                                if self.dead() {
                                    self.b.iconst(Type::I8, 0)
                                } else {
                                    let op = self.spill(ord_val, ord_ty)?;
                                    if tag == 53 {
                                        let eq_v = self.adt_variant_by_name(ord_def, "Equal").unwrap();
                                        let is_lt = self
                                            .variant_test(op, ord_ty, target_v)?
                                            .unwrap_or_else(|| self.b.iconst(Type::I8, 0));
                                        let is_eq = self.variant_test(op, ord_ty, eq_v)?.unwrap_or_else(|| self.b.iconst(Type::I8, 0));
                                        self.b.binary(BinaryOp::Bor, is_lt, is_eq)
                                    } else {
                                        self.variant_test(op, ord_ty, target_v)?
                                            .unwrap_or_else(|| self.b.iconst(Type::I8, 0))
                                    }
                                }
                            }
                            55 | 56 => {
                                let kty = best_key_ty.unwrap();
                                let bk = self.read(best_key_place.unwrap(), kty)?;
                                let ck = cur_key.unwrap();
                                if tag == 55 {
                                    self.compare_ord_values(ck, bk, kty, expr)?
                                } else {
                                    self.compare_ord_values(bk, ck, kty, expr)?
                                }
                            }
                            57 | 58 => {
                                let bv = self.read(bp, cur_ty)?;
                                let cv = self.read(espill, cur_ty)?;
                                if tag == 57 {
                                    self.compare_ord_values(cv, bv, cur_ty, expr)?
                                } else {
                                    self.compare_ord_values(bv, cv, cur_ty, expr)?
                                }
                            }
                            _ => unreachable!(),
                        };
                        if !self.dead() {
                            self.b.brif(take_new, replace_bb, &[], drop_cur_bb, &[]);
                        }
                        self.b.switch_to_block(replace_bb);
                        if self.needs_drop(cur_ty)? {
                            let pad = self.cleanup_pad()?;
                            self.drop_glue(baddr, cur_ty, pad)?;
                        }
                        let v2 = self.read(espill, cur_ty)?;
                        self.store(bp, v2, cur_ty)?;
                        if let (Some(kv), Some(kp), Some(kty)) = (cur_key, best_key_place, best_key_ty) {
                            if self.needs_drop(kty)? {
                                let kaddr = self.place_addr(kp, kty, expr)?;
                                let pad = self.cleanup_pad()?;
                                self.drop_glue(kaddr, kty, pad)?;
                            }
                            self.store(kp, kv, kty)?;
                        }
                        self.b.jump(header, &[]);
                        self.b.switch_to_block(drop_cur_bb);
                        if self.needs_drop(cur_ty)? {
                            let pad = self.cleanup_pad()?;
                            self.drop_glue(eaddr, cur_ty, pad)?;
                        }
                        if let (Some(kv), Some(kty)) = (cur_key, best_key_ty)
                            && self.needs_drop(kty)?
                        {
                            let ks = self.spill(kv, kty)?;
                            let ka = self.place_addr(ks, kty, expr)?;
                            let pad = self.cleanup_pad()?;
                            self.drop_glue(ka, kty, pad)?;
                        }
                        self.b.jump(header, &[]);
                    }
                }
                59 => {
                    let hb_var = has_best_var.unwrap();
                    let bp = best_place.unwrap();
                    let has = self.b.use_var(hb_var);
                    let drop_prev = self.b.create_block();
                    let store_bb = self.b.create_block();
                    self.b.brif(has, drop_prev, &[], store_bb, &[]);
                    self.b.switch_to_block(drop_prev);
                    if self.needs_drop(cur_ty)? {
                        let baddr = self.place_addr(bp, cur_ty, expr)?;
                        let pad = self.cleanup_pad()?;
                        self.drop_glue(baddr, cur_ty, pad)?;
                    }
                    self.b.jump(store_bb, &[]);
                    self.b.switch_to_block(store_bb);
                    self.store(bp, cur_val, cur_ty)?;
                    let one8 = self.b.iconst(Type::I8, 1);
                    self.b.def_var(hb_var, one8);
                    self.b.jump(header, &[]);
                }
                60 => {
                    let depth = self.scopes.len();
                    self.scopes.push_empty();
                    self.loops.push(LoopTarget {
                        depth,
                        brk: exit,
                        cont: header,
                        dest: None,
                    });
                    self.bind_irrefutable(for_pat, cur_val, cur_ty)?;
                    let _ = self.lower_block(for_body)?;
                    self.loops.pop();
                    if !self.dead() {
                        self.drop_to(depth)?;
                        self.b.jump(header, &[]);
                    }
                    self.scopes.pop_discard();
                }
                61 => {
                    let sv = self.construct(ret_ty, some_v, &[cur_val])?;
                    if let Some(d) = dest {
                        self.store(d, sv, ret_ty)?;
                    }
                    self.b.jump(exit, &[]);
                }
                68 => {
                    let (_, left_addr, vec_ref, push_def, push_args, _, col_elem_ty, push_ret_ty) = *vec_state.as_ref().unwrap();
                    let (_, right_addr, _) = *part_right_state.as_ref().unwrap();
                    let elem_place = self.spill(cur_val, cur_ty)?;
                    let elem_addr = self.place_addr(elem_place, cur_ty, expr)?;
                    let iref = self.world.tys.reference(cur_ty, false);
                    let pred = self.eval_closure(args[0], &[(V::Scalar(elem_addr), iref)])?;
                    if !self.dead() {
                        let cond = self.scalar(pred, Tys::BOOL)?;
                        let left_bb = self.b.create_block();
                        let right_bb = self.b.create_block();
                        self.b.brif(cond, left_bb, &[], right_bb, &[]);
                        self.b.switch_to_block(left_bb);
                        let lv = self.read(elem_place, cur_ty)?;
                        let call_l = [(V::Scalar(left_addr), vec_ref), (lv, col_elem_ty)];
                        if self.try_lower_std_method(push_def, &call_l, push_ret_ty, expr)?.is_none() {
                            let push_abi = self.abi_for(push_def, push_args, expr)?;
                            let _ = self.call_args(&push_abi, &call_l, push_ret_ty)?;
                        }
                        if !self.dead() {
                            self.b.jump(header, &[]);
                        }
                        self.b.switch_to_block(right_bb);
                        let rv = self.read(elem_place, cur_ty)?;
                        let call_r = [(V::Scalar(right_addr), vec_ref), (rv, col_elem_ty)];
                        if self.try_lower_std_method(push_def, &call_r, push_ret_ty, expr)?.is_none() {
                            let push_abi = self.abi_for(push_def, push_args, expr)?;
                            let _ = self.call_args(&push_abi, &call_r, push_ret_ty)?;
                        }
                        if !self.dead() {
                            self.b.jump(header, &[]);
                        }
                    }
                }
                69 => {
                    let step = self.eval_closure(args[0], &[(cur_val, cur_ty)])?;
                    if !self.dead() {
                        let step_place = self.spill(step, ret_ty)?;
                        let out_adt = self.world.tys.a(ret_ty);
                        let ok_name = if self.world.name(out_adt) == "Result" { "Ok" } else { "Some" };
                        let ok_v = self
                            .adt_variant_by_name(out_adt, ok_name)
                            .ok_or(Error::Unsupported(ok_name, expr))?;
                        let err_bb = self.b.create_block();
                        self.test_variant(ok_v, step_place, ret_ty, err_bb)?;
                        self.b.jump(header, &[]);
                        self.b.switch_to_block(err_bb);
                        if let Some(d) = dest {
                            let sv = self.read(step_place, ret_ty)?;
                            self.store(d, sv, ret_ty)?;
                        }
                        self.b.jump(exit, &[]);
                    }
                }
                _ => unreachable!(),
            }
        }

        self.b.switch_to_block(exit);
        if let Some((_, _, iter_addr, _, _, iter_drop)) = next_info
            && iter_drop
        {
            let pad = self.cleanup_pad()?;
            self.drop_glue(iter_addr, base_iter_ty, pad)?;
        }
        match tag {
            40 => Ok(V::Scalar(self.b.use_var(count_var.unwrap()))),
            41 => self.read(vec_state.unwrap().0, ret_ty),
            71 => {
                let (vec_place, _, _, _, _, col_vec_ty, _, _) = vec_state.unwrap();
                let vval = self.read(vec_place, col_vec_ty)?;
                let ibs_def = self
                    .world
                    .ext_methods(col_vec_ty, "into_boxed_slice", true)
                    .first()
                    .map(|&(d, _)| d)
                    .ok_or(Error::Unsupported("Vec::into_boxed_slice", expr))?;
                let call_vals = [(vval, col_vec_ty)];
                if let Some(boxed) = self.try_lower_std_method(ibs_def, &call_vals, ret_ty, expr)? {
                    Ok(boxed)
                } else {
                    let vec_args = self.world.tys.args_small(col_vec_ty);
                    let ibs_args = self.world.tys.tuple(&vec_args);
                    let ibs_abi = self.abi_for(ibs_def, ibs_args, expr)?;
                    self.call_args(&ibs_abi, &call_vals, ret_ty)
                }
            }
            63 | 64 => {
                let (vec_place, _, _, _, _, col_vec_ty, _, _) = vec_state.unwrap();
                let failed = self.b.use_var(collect_failed.unwrap());
                let zero = self.b.iconst(Type::I8, 0);
                let is_ok = self.b.icmp(IntCC::Eq, failed, zero);
                let wrap_bb = self.b.create_block();
                let done_bb = self.b.create_block();
                self.b.brif(is_ok, wrap_bb, &[], done_bb, &[]);
                self.b.switch_to_block(wrap_bb);
                let vval = self.read(vec_place, col_vec_ty)?;
                let ret_adt = self.world.tys.a(ret_ty);
                let ok_name = if tag == 63 { "Ok" } else { "Some" };
                let ok_v = self
                    .adt_variant_by_name(ret_adt, ok_name)
                    .ok_or(Error::Unsupported(ok_name, expr))?;
                let wrapped = self.construct(ret_ty, ok_v, &[vval])?;
                if let Some(d) = dest {
                    self.store(d, wrapped, ret_ty)?;
                }
                self.b.jump(done_bb, &[]);
                self.b.switch_to_block(done_bb);
                match dest {
                    Some(d) => self.read(d, ret_ty),
                    None => Ok(V::Zst),
                }
            }
            42 => self.read(str_state.unwrap().0, ret_ty),
            43 | 62 => self.read(map_state.unwrap().0, ret_ty),
            44 | 45 => Ok(V::Scalar(self.b.use_var(num_acc.unwrap()))),
            51 => self.read(fold_place.unwrap(), ret_ty),
            52 | 60 => Ok(V::Zst),
            68 => {
                let (left_place, _, _, _, _, col_vec_ty, _, _) = vec_state.unwrap();
                let (right_place, _, _) = part_right_state.unwrap();
                let lv = self.read(left_place, col_vec_ty)?;
                let rv = self.read(right_place, col_vec_ty)?;
                self.construct(ret_ty, NONE, &[lv, rv])
            }
            69 => match dest {
                Some(d) => self.read(d, ret_ty),
                None => Ok(V::Zst),
            },
            53..=59 => {
                let hb = self.b.use_var(has_best_var.unwrap());
                let has_bb = self.b.create_block();
                let join_bb = self.b.create_block();
                self.b.brif(hb, has_bb, &[], join_bb, &[]);
                self.b.switch_to_block(has_bb);
                let bv = self.read(best_place.unwrap(), out_item_ty)?;
                let sv = self.construct(ret_ty, some_v, &[bv])?;
                if let Some(d) = dest {
                    self.store(d, sv, ret_ty)?;
                }
                if let (Some(kp), Some(kty)) = (best_key_place, best_key_ty)
                    && self.needs_drop(kty)?
                {
                    let ka = self.place_addr(kp, kty, expr)?;
                    let pad = self.cleanup_pad()?;
                    self.drop_glue(ka, kty, pad)?;
                }
                self.b.jump(join_bb, &[]);
                self.b.switch_to_block(join_bb);
                let _ = none_v;
                match dest {
                    Some(d) => self.read(d, ret_ty),
                    None => Ok(V::Zst),
                }
            }
            _ => match dest {
                Some(d) => self.read(d, ret_ty),
                None => Ok(V::Zst),
            },
        }
    }

    fn lower_for(&mut self, expr: u32) -> R<V> {
        self.mark_loop_maybe(expr);
        let children = self.src.children(expr);
        let rest: Vec<u32> = children.iter().copied().filter(|child| self.src.kind(*child) != N::Label).collect();
        let (pat, iter, body) = (rest[0], rest[1], rest[2]);
        let async_for_slot = self.async_cx.as_ref().and_then(|a| a.extra_addrs.get(&expr).copied());
        if async_for_slot.is_none() && matches!(self.t.res(expr), Res::Combinator(60)) {
            return self.lower_iter_pipeline(60, expr, &[], Tys::UNIT, pat, body);
        }
        let iter_ty = self.node_ty(iter);
        if async_for_slot.is_none()
            && matches!(self.t.res(expr), Res::Builtin)
            && (self.world.tys.kind(iter_ty) != K::Array
                || !self.needs_drop(self.world.tys.inner(iter_ty))?
                || self.world.for_types(iter_ty).is_none())
        {
            return self.lower_for_builtin(expr, pat, iter, iter_ty, body);
        }
        if async_for_slot.is_none()
            && let Some(res) = self.try_lower_for_range_or_vec(expr, pat, iter, iter_ty, body)?
        {
            return Ok(res);
        }
        let Some((into_iter_ty, item_ty)) = self.world.for_types(iter_ty) else {
            return unsupported("for loop iterator types", expr);
        };
        let (Some(into_iter), Some(next), Some(option), Some(some)) = (
            self.world.lang_def("into_iter"),
            self.world.lang_def("next"),
            self.world.prelude_def("Option", true),
            self.world.prelude_def("Some", false),
        ) else {
            return unsupported("iterator lang items", expr);
        };
        let value = self.operand(iter)?;
        if self.dead() {
            return Ok(V::Zst);
        }
        let held = self.hold_temp(value, iter_ty)?;
        let released: Vec<Value> = match held {
            V::Mem(addr) => vec![addr],
            _ => Vec::new(),
        };
        let iterator = if let Some(inlined) = self.try_lower_std_method(into_iter, &[(held, iter_ty)], into_iter_ty, expr)? {
            self.release_held(&released);
            inlined
        } else {
            let into_args = self.world.tys.tuple(&[iter_ty]);
            let into_abi = self.abi_for(into_iter, into_args, expr)?;
            self.release_held(&released);
            self.call_args(&into_abi, &[(held, iter_ty)], into_iter_ty)?
        };
        if self.dead() {
            return Ok(V::Zst);
        }
        let lay = self.lay(into_iter_ty)?;
        let addr = match async_for_slot {
            Some(a) => a,
            None => self.slot(lay.size.max(1), lay.align)?,
        };
        self.store(Place::Mem(addr, None), iterator, into_iter_ty)?;
        self.scopes.push_empty();
        if self.needs_drop(into_iter_ty)? {
            let flag = self.alloc_flag(1);
            let local = u32::MAX - self.scopes.len() as u32;
            self.moves.insert(local, 0);
            self.scopes.push_item(Owned::Local {
                addr,
                flag,
                ty: into_iter_ty,
                local,
            });
        }
        let header = self.b.create_block();
        let exit = self.b.create_block();
        self.b.jump(header, &[]);
        self.b.switch_to_block(header);
        let result = (|| -> R<()> {
            let option_ty = self.world.tys.adt(option, &[item_ty]);
            let ref_ty = self.world.tys.reference(into_iter_ty, true);
            let found =
                if self.world.tys.kind(into_iter_ty) == K::RefMut && self.world.tys.kind(self.world.tys.inner(into_iter_ty)) == K::Dyn {
                    let dyn_ref = self.read(Place::Mem(addr, None), into_iter_ty)?;
                    let dyn_ty = self.world.tys.inner(into_iter_ty);
                    let next_args = self.world.tys.tuple(&[dyn_ty]);
                    self.lower_dyn_method_call(next, next_args, &[(dyn_ref, into_iter_ty)], option_ty, expr)?
                } else if let Some(inlined) = self.try_lower_std_method(next, &[(V::Scalar(addr), ref_ty)], option_ty, expr)? {
                    inlined
                } else {
                    let next_args = self.world.tys.tuple(&[into_iter_ty]);
                    let next_abi = self.abi_for(next, next_args, expr)?;
                    self.call_args(&next_abi, &[(V::Scalar(addr), ref_ty)], option_ty)?
                };
            let place = self.spill(found, option_ty)?;
            let body_block = self.b.create_block();
            match self.variant_test(place, option_ty, some)? {
                Some(test) => self.b.brif(test, body_block, &[], exit, &[]),
                None => return unsupported("Option layout without a tag", expr),
            }
            self.b.switch_to_block(body_block);
            self.scopes.push_empty();
            let item_place = self.project_field_any(place, option_ty, some, 0, expr)?;
            let item = self.read(item_place, item_ty)?;
            self.bind_irrefutable(pat, item, item_ty)?;
            self.loops.push(LoopTarget {
                depth: self.scopes.len() - 1,
                brk: exit,
                cont: header,
                dest: None,
            });
            let body_result = self.lower_block(body);
            self.loops.pop();
            body_result?;
            if !self.dead() {
                self.flush_temps()?;
                let depth = self.scopes.len() - 1;
                self.drop_to(depth)?;
                self.b.jump(header, &[]);
            }
            self.scopes.pop_discard();
            Ok(())
        })();
        self.b.switch_to_block(exit);
        result?;
        let scope = self.scopes.pop_vec();
        let list: Vec<Owned> = scope.iter().rev().copied().collect();
        for (index, owned) in list.iter().enumerate() {
            let mut remaining: Vec<Owned> = list[index + 1..].to_vec();
            remaining.extend(self.live_owned(0));
            let pad = self.pad_for(&remaining)?;
            if let Owned::Local { addr, ty, .. } = *owned {
                self.drop_glue(addr, ty, pad)?;
            }
        }
        Ok(V::Zst)
    }

    fn lower_try(&mut self, expr: u32, output: Ty) -> R<V> {
        let inner = self.src.children(expr)[0];
        let operand_ty = self.node_ty(inner);
        let value = self.operand(inner)?;
        if self.dead() {
            return Ok(V::Zst);
        }
        let option = self.world.prelude_def("Option", true);
        let result = self.world.prelude_def("Result", true);
        let ret_ty = self.ret_ty;
        if self.world.tys.kind(operand_ty) == K::Adt && self.world.tys.kind(ret_ty) == K::Adt {
            let op_def = self.world.tys.a(operand_ty);
            let ret_def = self.world.tys.a(ret_ty);
            if Some(op_def) == option && Some(ret_def) == option && self.world.load_adt(op_def) {
                let variants = self.world.def_variants[op_def as usize].clone();
                if let (Some(some_var), Some(none_var)) = (
                    variants.iter().copied().find(|v| self.world.name(*v) == "Some"),
                    variants.iter().copied().find(|v| self.world.name(*v) == "None"),
                ) {
                    let place = self.spill(value, operand_ty)?;
                    let continue_block = self.b.create_block();
                    let break_block = self.b.create_block();
                    if let Some(test) = self.variant_test(place, operand_ty, some_var)? {
                        self.b.brif(test, continue_block, &[], break_block, &[]);
                    } else {
                        self.b.jump(continue_block, &[]);
                    }
                    self.b.switch_to_block(break_block);
                    self.b.set_cold(break_block);
                    let ret_val = self.construct(ret_ty, none_var, &[])?;
                    if !self.dead() {
                        self.emit_return(ret_val)?;
                    }
                    self.b.switch_to_block(continue_block);
                    let out_place = self.project_field_any(place, operand_ty, some_var, 0, expr)?;
                    return self.read(out_place, output);
                }
            }
            if Some(op_def) == result && Some(ret_def) == result && self.world.load_adt(op_def) {
                let op_args = self.world.tys.args_small(operand_ty);
                let ret_args = self.world.tys.args_of(ret_ty).to_vec();
                let variants = self.world.def_variants[op_def as usize].clone();
                if op_args.len() == 2
                    && ret_args.len() == 2
                    && let (Some(ok_var), Some(err_var)) = (
                        variants.iter().copied().find(|v| self.world.name(*v) == "Ok"),
                        variants.iter().copied().find(|v| self.world.name(*v) == "Err"),
                    )
                {
                    let op_err = op_args[1];
                    let ret_err = ret_args[1];
                    let place = self.spill(value, operand_ty)?;
                    let continue_block = self.b.create_block();
                    let break_block = self.b.create_block();
                    if let Some(test) = self.variant_test(place, operand_ty, ok_var)? {
                        self.b.brif(test, continue_block, &[], break_block, &[]);
                    } else {
                        self.b.jump(continue_block, &[]);
                    }
                    self.b.switch_to_block(break_block);
                    self.b.set_cold(break_block);
                    let err_place = self.project_field_any(place, operand_ty, err_var, 0, expr)?;
                    let err_val = self.read(err_place, op_err)?;
                    let converted = if op_err == ret_err {
                        err_val
                    } else if let Some(v) = self.try_lower_conversion(err_val, op_err, ret_err, expr)? {
                        v
                    } else if let Some(from_trait) = self.world.prelude_def("From", true)
                        && let Some(from_fn) = self.world.trait_method(from_trait, "from")
                    {
                        let from_args = self.world.tys.tuple(&[ret_err, op_err]);
                        let from_abi = self.abi_for(from_fn, from_args, expr)?;
                        let mut vals = vec![(err_val, op_err)];
                        if from_abi.args.len() == 2 {
                            let token = self.src.hi(expr) - 1;
                            let loc = self.location_token(token)?;
                            vals.push((V::Scalar(loc), self.world.tys.ptr(Tys::UNIT, false)));
                        }
                        self.call_args(&from_abi, &vals, ret_err)?
                    } else {
                        return unsupported("? error conversion", expr);
                    };
                    if !self.dead() {
                        let ret_val = self.construct(ret_ty, err_var, &[converted])?;
                        if !self.dead() {
                            self.emit_return(ret_val)?;
                        }
                    }
                    self.b.switch_to_block(continue_block);
                    let out_place = self.project_field_any(place, operand_ty, ok_var, 0, expr)?;
                    return self.read(out_place, output);
                }
            }
            if Some(op_def) == result
                && self.world.path_small(ret_def) == "core::task::poll::Poll"
                && self.world.load_adt(op_def)
                && self.world.load_adt(ret_def)
                && let Some(&poll_inner) = self.world.tys.args_of(ret_ty).first()
                && let Some(ready_var) = self.adt_variant_by_name(ret_def, "Ready")
            {
                let (res_ty, opt_wrap) = if self.world.tys.kind(poll_inner) == K::Adt && Some(self.world.tys.a(poll_inner)) == result {
                    (poll_inner, None)
                } else if self.world.tys.kind(poll_inner) == K::Adt
                    && Some(self.world.tys.a(poll_inner)) == option
                    && let Some(&oi) = self.world.tys.args_of(poll_inner).first()
                    && self.world.tys.kind(oi) == K::Adt
                    && Some(self.world.tys.a(oi)) == result
                    && let Some(some_v) = self.adt_variant_by_name(self.world.tys.a(poll_inner), "Some")
                {
                    (oi, Some((poll_inner, some_v)))
                } else {
                    (Ty::NONE, None)
                };
                if !res_ty.is_none() {
                    let op_args = self.world.tys.args_small(operand_ty);
                    let ret_args = self.world.tys.args_of(res_ty).to_vec();
                    let variants = self.world.def_variants[op_def as usize].clone();
                    if op_args.len() == 2
                        && ret_args.len() == 2
                        && let (Some(ok_var), Some(err_var)) = (
                            variants.iter().copied().find(|v| self.world.name(*v) == "Ok"),
                            variants.iter().copied().find(|v| self.world.name(*v) == "Err"),
                        )
                    {
                        let op_err = op_args[1];
                        let ret_err = ret_args[1];
                        let place = self.spill(value, operand_ty)?;
                        let continue_block = self.b.create_block();
                        let break_block = self.b.create_block();
                        if let Some(test) = self.variant_test(place, operand_ty, ok_var)? {
                            self.b.brif(test, continue_block, &[], break_block, &[]);
                        } else {
                            self.b.jump(continue_block, &[]);
                        }
                        self.b.switch_to_block(break_block);
                        self.b.set_cold(break_block);
                        let err_place = self.project_field_any(place, operand_ty, err_var, 0, expr)?;
                        let err_val = self.read(err_place, op_err)?;
                        let converted = if op_err == ret_err {
                            err_val
                        } else if let Some(v) = self.try_lower_conversion(err_val, op_err, ret_err, expr)? {
                            v
                        } else if let Some(from_trait) = self.world.prelude_def("From", true)
                            && let Some(from_fn) = self.world.trait_method(from_trait, "from")
                        {
                            let from_args = self.world.tys.tuple(&[ret_err, op_err]);
                            let from_abi = self.abi_for(from_fn, from_args, expr)?;
                            let mut vals = vec![(err_val, op_err)];
                            if from_abi.args.len() == 2 {
                                let token = self.src.hi(expr) - 1;
                                let loc = self.location_token(token)?;
                                vals.push((V::Scalar(loc), self.world.tys.ptr(Tys::UNIT, false)));
                            }
                            self.call_args(&from_abi, &vals, ret_err)?
                        } else {
                            return unsupported("? error conversion", expr);
                        };
                        if !self.dead() {
                            let err_res = self.construct(res_ty, err_var, &[converted])?;
                            let inner_ret = if let Some((opt_ty, some_v)) = opt_wrap {
                                self.construct(opt_ty, some_v, &[err_res])?
                            } else {
                                err_res
                            };
                            let ret_val = self.construct(ret_ty, ready_var, &[inner_ret])?;
                            if !self.dead() {
                                self.emit_return(ret_val)?;
                            }
                        }
                        self.b.switch_to_block(continue_block);
                        let out_place = self.project_field_any(place, operand_ty, ok_var, 0, expr)?;
                        return self.read(out_place, output);
                    }
                }
            }
            if self.world.path_small(op_def) == "core::task::poll::Poll"
                && self.world.path_small(ret_def) == "core::task::poll::Poll"
                && self.world.load_adt(op_def)
                && self.world.load_adt(ret_def)
                && let Some(&op_inner) = self.world.tys.args_of(operand_ty).first()
                && let Some(&ret_inner) = self.world.tys.args_of(ret_ty).first()
                && let (Some(ready_v), Some(pending_v)) = (
                    self.adt_variant_by_name(op_def, "Ready"),
                    self.adt_variant_by_name(op_def, "Pending"),
                )
            {
                let op_is_res = self.world.tys.kind(op_inner) == K::Adt && Some(self.world.tys.a(op_inner)) == result;
                let (ret_res_ty, ret_opt_wrap) = if self.world.tys.kind(ret_inner) == K::Adt && Some(self.world.tys.a(ret_inner)) == result
                {
                    (ret_inner, None)
                } else if self.world.tys.kind(ret_inner) == K::Adt
                    && Some(self.world.tys.a(ret_inner)) == option
                    && let Some(&oi) = self.world.tys.args_of(ret_inner).first()
                    && self.world.tys.kind(oi) == K::Adt
                    && Some(self.world.tys.a(oi)) == result
                    && let Some(some_v) = self.adt_variant_by_name(self.world.tys.a(ret_inner), "Some")
                {
                    (oi, Some((ret_inner, some_v)))
                } else {
                    (Ty::NONE, None)
                };
                if op_is_res
                    && !ret_res_ty.is_none()
                    && let Some(res_def) = result
                    && self.world.load_adt(res_def)
                    && let (Some(ok_var), Some(err_var)) =
                        (self.adt_variant_by_name(res_def, "Ok"), self.adt_variant_by_name(res_def, "Err"))
                {
                    let op_ok = self.world.tys.arg(op_inner, 0);
                    let op_err = self.world.tys.arg(op_inner, 1);
                    let ret_err = self.world.tys.arg(ret_res_ty, 1);
                    let place = self.spill(value, operand_ty)?;
                    let dest = self.dest(output)?;
                    let ready_bb = self.b.create_block();
                    let pending_bb = self.b.create_block();
                    let ok_bb = self.b.create_block();
                    let err_bb = self.b.create_block();
                    let join_bb = self.b.create_block();
                    if let Some(is_ready) = self.variant_test(place, operand_ty, ready_v)? {
                        self.b.brif(is_ready, ready_bb, &[], pending_bb, &[]);
                    } else {
                        self.b.jump(ready_bb, &[]);
                    }
                    self.b.switch_to_block(pending_bb);
                    let pend_out = self.construct(output, pending_v, &[])?;
                    if let Some(d) = dest {
                        self.store(d, pend_out, output)?;
                    }
                    self.b.jump(join_bb, &[]);

                    self.b.switch_to_block(ready_bb);
                    let res_place = self.project_field_any(place, operand_ty, ready_v, 0, expr)?;
                    if let Some(is_ok) = self.variant_test(res_place, op_inner, ok_var)? {
                        self.b.brif(is_ok, ok_bb, &[], err_bb, &[]);
                    } else {
                        self.b.jump(ok_bb, &[]);
                    }
                    self.b.switch_to_block(err_bb);
                    self.b.set_cold(err_bb);
                    let err_place = self.project_field_any(res_place, op_inner, err_var, 0, expr)?;
                    let err_val = self.read(err_place, op_err)?;
                    let converted = if op_err == ret_err {
                        err_val
                    } else if let Some(v) = self.try_lower_conversion(err_val, op_err, ret_err, expr)? {
                        v
                    } else if let Some(from_trait) = self.world.prelude_def("From", true)
                        && let Some(from_fn) = self.world.trait_method(from_trait, "from")
                    {
                        let from_args = self.world.tys.tuple(&[ret_err, op_err]);
                        let from_abi = self.abi_for(from_fn, from_args, expr)?;
                        let mut vals = vec![(err_val, op_err)];
                        if from_abi.args.len() == 2 {
                            let token = self.src.hi(expr) - 1;
                            let loc = self.location_token(token)?;
                            vals.push((V::Scalar(loc), self.world.tys.ptr(Tys::UNIT, false)));
                        }
                        self.call_args(&from_abi, &vals, ret_err)?
                    } else {
                        return unsupported("? error conversion", expr);
                    };
                    if !self.dead() {
                        let err_res = self.construct(ret_res_ty, err_var, &[converted])?;
                        let inner_ret = if let Some((opt_ty, some_v)) = ret_opt_wrap {
                            self.construct(opt_ty, some_v, &[err_res])?
                        } else {
                            err_res
                        };
                        let ret_val = self.construct(ret_ty, ready_v, &[inner_ret])?;
                        if !self.dead() {
                            self.emit_return(ret_val)?;
                        }
                    }

                    self.b.switch_to_block(ok_bb);
                    let ok_place = self.project_field_any(res_place, op_inner, ok_var, 0, expr)?;
                    let ok_val = self.read(ok_place, op_ok)?;
                    let ready_out = self.construct(output, ready_v, &[ok_val])?;
                    if let Some(d) = dest {
                        self.store(d, ready_out, output)?;
                    }
                    self.b.jump(join_bb, &[]);

                    self.b.switch_to_block(join_bb);
                    return match dest {
                        Some(d) => self.read(d, output),
                        None => Ok(V::Zst),
                    };
                }
            }
        }
        let Some((_, residual)) = self.world.try_parts(operand_ty) else {
            return unsupported("? operand", expr);
        };
        let (Some(branch), Some(from_residual), Some(continue_variant), Some(break_variant)) = (
            self.world.lang_def("branch"),
            self.world.lang_def("from_residual"),
            self.world.lang_def("Continue"),
            self.world.lang_def("Break"),
        ) else {
            return unsupported("Try lang items", expr);
        };
        let control_flow = self.world.def_parent[continue_variant as usize];
        if !self.world.load_adt(control_flow) {
            return unsupported("ControlFlow from the records", expr);
        }
        let flow_ty = self.world.tys.adt(control_flow, &[residual, output]);
        let branch_args = self.world.tys.tuple(&[operand_ty]);
        let branch_abi = self.abi_for(branch, branch_args, expr)?;
        let flow = self.call_args(&branch_abi, &[(value, operand_ty)], flow_ty)?;
        if self.dead() {
            return Ok(V::Zst);
        }
        let place = self.spill(flow, flow_ty)?;
        let continue_block = self.b.create_block();
        let break_block = self.b.create_block();
        match self.variant_test(place, flow_ty, continue_variant)? {
            Some(test) => self.b.brif(test, continue_block, &[], break_block, &[]),
            None => return unsupported("ControlFlow layout without a tag", expr),
        }
        self.b.switch_to_block(break_block);
        self.b.set_cold(break_block);
        let residual_place = self.project_field_any(place, flow_ty, break_variant, 0, expr)?;
        let residual_value = self.read(residual_place, residual)?;
        let ret_ty = self.ret_ty;
        let from_args = self.world.tys.tuple(&[ret_ty, residual]);
        let from_abi = self.abi_for(from_residual, from_args, expr)?;
        let mut values = vec![(residual_value, residual)];
        if from_abi.args.len() == 2 {
            let token = self.src.hi(expr) - 1;
            let location = self.location_token(token)?;
            let location_ty = self.world.tys.ptr(Tys::UNIT, false);
            values.push((V::Scalar(location), location_ty));
        }
        let result = self.call_args(&from_abi, &values, ret_ty)?;
        if !self.dead() {
            self.emit_return(result)?;
        }
        self.b.switch_to_block(continue_block);
        let output_place = self.project_field_any(place, flow_ty, continue_variant, 0, expr)?;
        self.read(output_place, output)
    }

    fn slice_or_str_intrinsic(&mut self, def: u32) -> Option<u8> {
        let op = match self.world.name(def) {
            "len" => 0u8,
            "as_ptr" | "as_mut_ptr" => 1u8,
            "is_empty" => 2u8,
            "as_bytes" => 3u8,
            _ => return None,
        };
        if !self.world.ext.def_src.contains_key(&def) {
            return None;
        }
        let parent = self.world.def_parent[def as usize];
        if parent == NONE || self.world.kind(parent) != DefKind::Impl {
            return None;
        }
        let &(rec_id, row) = self.world.ext.def_src.get(&parent)?;
        let rec = self.world.ext.recs[rec_id as usize];
        if rec.krate() != "core" {
            return None;
        }
        let extra = rec.def_extra(row);
        if extra == NONE || extra as usize >= rec.rows(nanorust_export::S::ImplDef) {
            return None;
        }
        let self_ty = rec.u32(nanorust_export::S::ImplSelf, extra as usize);
        let kind = rec.ty_kind(self_ty);
        if matches!(kind, nanorust_export::schema::Ty::Slice | nanorust_export::schema::Ty::Str)
            && rec.u32(nanorust_export::S::ImplTrait, extra as usize) == NONE
        {
            Some(op)
        } else {
            None
        }
    }

    fn lower_for_builtin(&mut self, expr: u32, pat: u32, iter: u32, iter_ty: Ty, body: u32) -> R<V> {
        let kind = self.world.tys.kind(iter_ty);
        let value = self.operand(iter)?;
        if self.dead() {
            return Ok(V::Zst);
        }
        let (base_ptr, len_val, elem_ty, by_ref, item_ty) = if kind == K::Array {
            let elem_ty = self.world.tys.inner(iter_ty);
            let count = self.world.tys.b(iter_ty) as u64;
            let place = self.spill(value, iter_ty)?;
            let addr = self.place_addr(place, iter_ty, expr)?;
            let len_val = self.b.iconst(Type::I64, count as u128);
            (addr, len_val, elem_ty, false, elem_ty)
        } else if kind.is_ref() {
            let pointee = self.world.tys.inner(iter_ty);
            let pk = self.world.tys.kind(pointee);
            let elem_ty = self.world.tys.inner(pointee);
            let mutable = kind == K::RefMut;
            let item_ty = self.world.tys.reference(elem_ty, mutable);
            if pk == K::Slice {
                let (ptr, len_val) = self.pair(value, iter_ty)?;
                (ptr, len_val, elem_ty, true, item_ty)
            } else if pk == K::Array {
                let ptr = self.scalar(value, iter_ty)?;
                let count = self.world.tys.b(pointee) as u64;
                let len_val = self.b.iconst(Type::I64, count as u128);
                (ptr, len_val, elem_ty, true, item_ty)
            } else {
                return unsupported("builtin for loop receiver", expr);
            }
        } else {
            return unsupported("builtin for loop receiver", expr);
        };
        let elem_lay = self.lay(elem_ty)?;
        let idx_var = self.b.declare_var(Type::I64);
        let zero = self.b.iconst(Type::I64, 0);
        self.b.def_var(idx_var, zero);
        let header = self.b.create_block();
        let body_block = self.b.create_block();
        let exit = self.b.create_block();
        self.b.jump(header, &[]);
        self.b.switch_to_block(header);
        let idx = self.b.use_var(idx_var);
        let more = self.b.icmp(IntCC::Ult, idx, len_val);
        self.b.brif(more, body_block, &[], exit, &[]);
        self.b.switch_to_block(body_block);
        let one = self.b.iconst(Type::I64, 1);
        let next_idx = self.b.binary(BinaryOp::Iadd, idx, one);
        self.b.def_var(idx_var, next_idx);
        let elem_size = self.b.iconst(Type::I64, elem_lay.size as u128);
        let offset = self.b.binary(BinaryOp::Imul, idx, elem_size);
        let offset = self.b.cast(CastOp::Bitcast, Type::Ptr, offset);
        let elem_addr = self.b.binary(BinaryOp::Iadd, base_ptr, offset);
        let item = if by_ref {
            V::Scalar(elem_addr)
        } else {
            self.read(Place::Mem(elem_addr, None), elem_ty)?
        };
        self.scopes.push_empty();
        self.bind_irrefutable(pat, item, item_ty)?;
        self.loops.push(LoopTarget {
            depth: self.scopes.len() - 1,
            brk: exit,
            cont: header,
            dest: None,
        });
        let body_result = self.lower_block(body);
        self.loops.pop();
        body_result?;
        if !self.dead() {
            self.flush_temps()?;
            let depth = self.scopes.len() - 1;
            self.drop_to(depth)?;
            self.b.jump(header, &[]);
        }
        self.scopes.pop_discard();
        self.b.switch_to_block(exit);
        if !by_ref && self.needs_drop(elem_ty)? {
            let drop_head = self.b.create_block();
            let drop_body = self.b.create_block();
            let drop_done = self.b.create_block();
            self.b.jump(drop_head, &[]);
            self.b.switch_to_block(drop_head);
            let rem = self.b.use_var(idx_var);
            let more_drop = self.b.icmp(IntCC::Ult, rem, len_val);
            self.b.brif(more_drop, drop_body, &[], drop_done, &[]);
            self.b.switch_to_block(drop_body);
            let one_d = self.b.iconst(Type::I64, 1);
            let next_rem = self.b.binary(BinaryOp::Iadd, rem, one_d);
            self.b.def_var(idx_var, next_rem);
            let elem_addr_d = if elem_lay.size == 0 {
                base_ptr
            } else {
                let es = self.b.iconst(Type::I64, elem_lay.size as u128);
                let off = self.b.binary(BinaryOp::Imul, rem, es);
                let off_p = self.b.cast(CastOp::Bitcast, Type::Ptr, off);
                self.b.binary(BinaryOp::Iadd, base_ptr, off_p)
            };
            let pad = self.cleanup_pad()?;
            self.drop_glue(elem_addr_d, elem_ty, pad)?;
            if !self.dead() {
                self.b.jump(drop_head, &[]);
            }
            self.b.switch_to_block(drop_done);
        }
        Ok(V::Zst)
    }

    fn try_lower_for_range_or_vec(&mut self, expr: u32, pat: u32, iter: u32, iter_ty: Ty, body: u32) -> R<Option<V>> {
        let kind = self.world.tys.kind(iter_ty);
        if kind == K::Adt {
            let adt = self.world.tys.a(iter_ty);
            let is_range = self.world.lang_def("Range") == Some(adt) || self.world.path_def("core::ops::range::Range") == Some(adt);
            let is_range_incl =
                self.world.lang_def("RangeInclusive") == Some(adt) || self.world.path_def("core::ops::range::RangeInclusive") == Some(adt);
            if (is_range || is_range_incl) && self.world.tys.args_of(iter_ty).len() == 1 {
                let elem_ty = self.world.tys.arg(iter_ty, 0);
                let ek = self.world.tys.kind(elem_ty);
                if ek.is_int() && !matches!(ek, K::I128 | K::U128) {
                    self.world.load_adt(adt);
                    let (lay, ftys) = self.field_layout(iter_ty, expr)?;
                    let fields = self.world.def_fields[adt as usize].clone();
                    let start_idx = fields.iter().position(|f| self.world.syms.str(f.name) == "start");
                    let end_idx = fields.iter().position(|f| self.world.syms.str(f.name) == "end");
                    let exh_idx = fields.iter().position(|f| self.world.syms.str(f.name) == "exhausted");
                    if let (Some(si), Some(ei)) = (start_idx, end_idx)
                        && (!is_range_incl || exh_idx.is_some())
                    {
                        let value = self.operand(iter)?;
                        if self.dead() {
                            return Ok(Some(V::Zst));
                        }
                        let place = self.spill(value, iter_ty)?;
                        let base = self.place_addr(place, iter_ty, expr)?;
                        let start_off = lay.offsets[si];
                        let end_off = lay.offsets[ei];
                        let s_addr = if start_off == 0 {
                            base
                        } else {
                            let o = self.b.iconst(Type::Ptr, start_off as u128);
                            self.b.binary(BinaryOp::Iadd, base, o)
                        };
                        let e_addr = if end_off == 0 {
                            base
                        } else {
                            let o = self.b.iconst(Type::Ptr, end_off as u128);
                            self.b.binary(BinaryOp::Iadd, base, o)
                        };
                        let start_val = self.read(Place::Mem(s_addr, None), ftys[si])?;
                        let end_val = self.read(Place::Mem(e_addr, None), ftys[ei])?;
                        let start_s = self.scalar(start_val, elem_ty)?;
                        let end_s = self.scalar(end_val, elem_ty)?;
                        let ir_ty = self.b.body.value_type(start_s);
                        let signed = ek.is_signed();
                        let cur_var = self.b.declare_var(ir_ty);
                        self.b.def_var(cur_var, start_s);
                        let done_var = if let Some(xi) = exh_idx {
                            let exh_off = lay.offsets[xi];
                            let x_addr = if exh_off == 0 {
                                base
                            } else {
                                let o = self.b.iconst(Type::Ptr, exh_off as u128);
                                self.b.binary(BinaryOp::Iadd, base, o)
                            };
                            let exh_val = self.read(Place::Mem(x_addr, None), ftys[xi])?;
                            let exh_s = self.scalar(exh_val, Tys::BOOL)?;
                            let dv = self.b.declare_var(Type::I8);
                            self.b.def_var(dv, exh_s);
                            Some(dv)
                        } else {
                            None
                        };
                        let header = self.b.create_block();
                        let body_block = self.b.create_block();
                        let exit = self.b.create_block();
                        self.b.jump(header, &[]);
                        self.b.switch_to_block(header);
                        if let Some(dv) = done_var {
                            let check_le = self.b.create_block();
                            let done = self.b.use_var(dv);
                            self.b.brif(done, exit, &[], check_le, &[]);
                            self.b.switch_to_block(check_le);
                            let cur = self.b.use_var(cur_var);
                            let cc = if signed { IntCC::Sle } else { IntCC::Ule };
                            let more = self.b.icmp(cc, cur, end_s);
                            self.b.brif(more, body_block, &[], exit, &[]);
                            self.b.switch_to_block(body_block);
                            let is_last = self.b.icmp(IntCC::Eq, cur, end_s);
                            self.b.def_var(dv, is_last);
                            let one = self.b.iconst(ir_ty, 1);
                            let next_cur = self.b.binary(BinaryOp::Iadd, cur, one);
                            self.b.def_var(cur_var, next_cur);
                            self.scopes.push_empty();
                            self.bind_irrefutable(pat, V::Scalar(cur), elem_ty)?;
                        } else {
                            let cur = self.b.use_var(cur_var);
                            let cc = if signed { IntCC::Slt } else { IntCC::Ult };
                            let more = self.b.icmp(cc, cur, end_s);
                            self.b.brif(more, body_block, &[], exit, &[]);
                            self.b.switch_to_block(body_block);
                            let one = self.b.iconst(ir_ty, 1);
                            let next_cur = self.b.binary(BinaryOp::Iadd, cur, one);
                            self.b.def_var(cur_var, next_cur);
                            self.scopes.push_empty();
                            self.bind_irrefutable(pat, V::Scalar(cur), elem_ty)?;
                        }
                        self.loops.push(LoopTarget {
                            depth: self.scopes.len() - 1,
                            brk: exit,
                            cont: header,
                            dest: None,
                        });
                        let body_result = self.lower_block(body);
                        self.loops.pop();
                        body_result?;
                        if !self.dead() {
                            self.flush_temps()?;
                            let depth = self.scopes.len() - 1;
                            self.drop_to(depth)?;
                            self.b.jump(header, &[]);
                        }
                        self.scopes.pop_discard();
                        self.b.switch_to_block(exit);
                        return Ok(Some(V::Zst));
                    }
                }
            }
        }
        if kind.is_ref() {
            let pointee = self.world.tys.inner(iter_ty);
            if let Some((ptr_off, _, len_off, elem_ty)) = self.vec_field_offsets(pointee)? {
                let value = self.operand(iter)?;
                if self.dead() {
                    return Ok(Some(V::Zst));
                }
                let vec_addr = self.scalar(value, iter_ty)?;
                let base_ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), vec_addr, ptr_off as i32);
                let len_val = self.b.load(Type::I64, MemFlags::aligned(8), vec_addr, len_off as i32);
                let mutable = kind == K::RefMut;
                let item_ty = self.world.tys.reference(elem_ty, mutable);
                let elem_lay = self.lay(elem_ty)?;
                let idx_var = self.b.declare_var(Type::I64);
                let zero = self.b.iconst(Type::I64, 0);
                self.b.def_var(idx_var, zero);
                let header = self.b.create_block();
                let body_block = self.b.create_block();
                let exit = self.b.create_block();
                self.b.jump(header, &[]);
                self.b.switch_to_block(header);
                let idx = self.b.use_var(idx_var);
                let more = self.b.icmp(IntCC::Ult, idx, len_val);
                self.b.brif(more, body_block, &[], exit, &[]);
                self.b.switch_to_block(body_block);
                let one = self.b.iconst(Type::I64, 1);
                let next_idx = self.b.binary(BinaryOp::Iadd, idx, one);
                self.b.def_var(idx_var, next_idx);
                let elem_size = self.b.iconst(Type::I64, elem_lay.size as u128);
                let offset = self.b.binary(BinaryOp::Imul, idx, elem_size);
                let offset = self.b.cast(CastOp::Bitcast, Type::Ptr, offset);
                let elem_addr = self.b.binary(BinaryOp::Iadd, base_ptr, offset);
                self.scopes.push_empty();
                self.bind_irrefutable(pat, V::Scalar(elem_addr), item_ty)?;
                self.loops.push(LoopTarget {
                    depth: self.scopes.len() - 1,
                    brk: exit,
                    cont: header,
                    dest: None,
                });
                let body_result = self.lower_block(body);
                self.loops.pop();
                body_result?;
                if !self.dead() {
                    self.flush_temps()?;
                    let depth = self.scopes.len() - 1;
                    self.drop_to(depth)?;
                    self.b.jump(header, &[]);
                }
                self.scopes.pop_discard();
                self.b.switch_to_block(exit);
                return Ok(Some(V::Zst));
            }
        }
        self.try_lower_for_slice_array_owned_vec(expr, pat, iter, iter_ty, body)
    }

    fn try_lower_extra_std_method(&mut self, def: u32, values: &[(V, Ty)], ret_ty: Ty, expr: u32) -> R<Option<V>> {
        if !self.world.ext.def_src.contains_key(&def) || values.is_empty() {
            return Ok(None);
        }
        let name = self.world.name(def).to_string();
        let recv_ty = self.world.normalize_deep(values[0].1);
        let ret_ty = self.world.normalize_deep(ret_ty);
        if name == "append"
            && values.len() == 2
            && ret_ty == Tys::UNIT
            && self.world.tys.kind(recv_ty) == K::RefMut
            && self.world.tys.kind(values[1].1) == K::RefMut
        {
            let inner_ty = self.world.normalize_deep(self.world.tys.inner(recv_ty));
            let other_inner = self.world.normalize_deep(self.world.tys.inner(values[1].1));
            if inner_ty == other_inner
                && let Some((ptr_off, cap_off, len_off, elem_ty)) = self.vec_field_offsets(inner_ty)?
            {
                let self_addr = self.scalar(values[0].0, values[0].1)?;
                let other_addr = self.scalar(values[1].0, values[1].1)?;
                let elem_lay = self.lay(elem_ty)?;
                let zero = self.b.iconst(Type::I64, 0);
                let other_len = self.b.load(Type::I64, MemFlags::aligned(8), other_addr, len_off as i32);
                if elem_lay.size == 0 {
                    let self_len = self.b.load(Type::I64, MemFlags::aligned(8), self_addr, len_off as i32);
                    let new_len = self.b.binary(BinaryOp::Iadd, self_len, other_len);
                    self.b.store(MemFlags::aligned(8), new_len, self_addr, len_off as i32);
                    self.b.store(MemFlags::aligned(8), zero, other_addr, len_off as i32);
                    return Ok(Some(V::Zst));
                }
                let Some(alloc_fn) = self.alloc_import("__rust_alloc") else {
                    return Ok(None);
                };
                let Some(realloc_fn) = self.alloc_import("__rust_realloc") else {
                    return Ok(None);
                };
                let has_other = self.b.icmp(IntCC::Ne, other_len, zero);
                let copy_bb = self.b.create_block();
                let grow_bb = self.b.create_block();
                let fresh_bb = self.b.create_block();
                let realloc_bb = self.b.create_block();
                let store_buf_bb = self.b.create_block();
                let do_copy_bb = self.b.create_block();
                let done_bb = self.b.create_block();
                self.b.brif(has_other, copy_bb, &[], done_bb, &[]);
                self.b.switch_to_block(copy_bb);
                let self_len = self.b.load(Type::I64, MemFlags::aligned(8), self_addr, len_off as i32);
                let self_cap = self.b.load(Type::I64, MemFlags::aligned(8), self_addr, cap_off as i32);
                let self_ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), self_addr, ptr_off as i32);
                let new_len = self.b.binary(BinaryOp::Iadd, self_len, other_len);
                let need_grow = self.b.icmp(IntCC::Ugt, new_len, self_cap);
                self.b.brif(need_grow, grow_bb, &[], do_copy_bb, &[]);
                self.b.switch_to_block(grow_bb);
                let two = self.b.iconst(Type::I64, 2);
                let four = self.b.iconst(Type::I64, 4);
                let doubled = self.b.binary(BinaryOp::Imul, self_cap, two);
                let ge4 = self.b.icmp(IntCC::Uge, new_len, four);
                let min_cap = self.b.select(ge4, new_len, four);
                let use_dbl = self.b.icmp(IntCC::Uge, doubled, min_cap);
                let new_cap = self.b.select(use_dbl, doubled, min_cap);
                let es = self.b.iconst(Type::I64, elem_lay.size as u128);
                let align_v = self.b.iconst(Type::I64, elem_lay.align.max(1) as u128);
                let new_bytes = self.b.binary(BinaryOp::Imul, new_cap, es);
                let new_ptr_var = self.b.declare_var(Type::Ptr);
                let was_empty = self.b.icmp(IntCC::Eq, self_cap, zero);
                self.b.brif(was_empty, fresh_bb, &[], realloc_bb, &[]);
                self.b.switch_to_block(fresh_bb);
                let fp = self.b.call(alloc_fn, &[new_bytes, align_v], &[Type::Ptr])[0];
                self.b.def_var(new_ptr_var, fp);
                self.b.jump(store_buf_bb, &[]);
                self.b.switch_to_block(realloc_bb);
                let old_bytes = self.b.binary(BinaryOp::Imul, self_cap, es);
                let rp = self.b.call(realloc_fn, &[self_ptr, old_bytes, align_v, new_bytes], &[Type::Ptr])[0];
                self.b.def_var(new_ptr_var, rp);
                self.b.jump(store_buf_bb, &[]);
                self.b.switch_to_block(store_buf_bb);
                let grown_ptr = self.b.use_var(new_ptr_var);
                self.b.store(MemFlags::aligned(8), grown_ptr, self_addr, ptr_off as i32);
                self.b.store(MemFlags::aligned(8), new_cap, self_addr, cap_off as i32);
                self.b.jump(do_copy_bb, &[]);
                self.b.switch_to_block(do_copy_bb);
                let dst_base = self.b.load(Type::Ptr, MemFlags::aligned(8), self_addr, ptr_off as i32);
                let es2 = self.b.iconst(Type::I64, elem_lay.size as u128);
                let dst_off = self.b.binary(BinaryOp::Imul, self_len, es2);
                let dst_off_p = self.b.cast(CastOp::Bitcast, Type::Ptr, dst_off);
                let dst_ptr = self.b.binary(BinaryOp::Iadd, dst_base, dst_off_p);
                let src_ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), other_addr, ptr_off as i32);
                let copy_bytes = self.b.binary(BinaryOp::Imul, other_len, es2);
                self.b.memcpy(dst_ptr, src_ptr, copy_bytes);
                self.b.store(MemFlags::aligned(8), new_len, self_addr, len_off as i32);
                self.b.store(MemFlags::aligned(8), zero, other_addr, len_off as i32);
                self.b.jump(done_bb, &[]);
                self.b.switch_to_block(done_bb);
                return Ok(Some(V::Zst));
            }
        }
        if name == "into"
            && values.len() == 1
            && self.world.tys.kind(recv_ty) == K::Adt
            && self.world.prelude_def("String", true) == Some(self.world.tys.a(recv_ty))
            && self.world.tys.kind(ret_ty) == K::Adt
            && self.world.lang_def("owned_box") == Some(self.world.tys.a(ret_ty))
            && self.world.tys.args_of(ret_ty).first().copied() == Some(Tys::STR)
            && let Some((ptr_off, cap_off, len_off, _)) = self.vec_field_offsets(recv_ty)?
            && let Some(alloc_fn) = self.alloc_import("__rust_alloc")
            && let Some(dealloc_fn) = self.alloc_import("__rust_dealloc")
        {
            let sp = self.spill(values[0].0, recv_ty)?;
            let saddr = self.place_addr(sp, recv_ty, expr)?;
            let ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), saddr, ptr_off as i32);
            let cap = self.b.load(Type::I64, MemFlags::aligned(8), saddr, cap_off as i32);
            let len = self.b.load(Type::I64, MemFlags::aligned(8), saddr, len_off as i32);
            let zero = self.b.iconst(Type::I64, 0);
            let one = self.b.iconst(Type::I64, 1);
            let dangling = self.b.iconst(Type::Ptr, 1);
            let out_ptr = self.b.declare_var(Type::Ptr);
            self.b.def_var(out_ptr, dangling);
            let is_empty = self.b.icmp(IntCC::Eq, len, zero);
            let alloc_bb = self.b.create_block();
            let free_chk_bb = self.b.create_block();
            let free_bb = self.b.create_block();
            let done_bb = self.b.create_block();
            self.b.brif(is_empty, free_chk_bb, &[], alloc_bb, &[]);
            self.b.switch_to_block(alloc_bb);
            let buf = self.b.call(alloc_fn, &[len, one], &[Type::Ptr])[0];
            self.b.memcpy(buf, ptr, len);
            self.b.def_var(out_ptr, buf);
            self.b.jump(free_chk_bb, &[]);
            self.b.switch_to_block(free_chk_bb);
            let has_cap = self.b.icmp(IntCC::Ne, cap, zero);
            self.b.brif(has_cap, free_bb, &[], done_bb, &[]);
            self.b.switch_to_block(free_bb);
            self.b.call(dealloc_fn, &[ptr, cap, one], &[]);
            self.b.jump(done_bb, &[]);
            self.b.switch_to_block(done_bb);
            return Ok(Some(V::Pair(self.b.use_var(out_ptr), len)));
        }
        if name == "retain" && values.len() == 2 && ret_ty == Tys::UNIT && self.world.tys.kind(recv_ty) == K::RefMut {
            let map_ty = self.world.normalize_deep(self.world.tys.inner(recv_ty));
            if self.world.tys.kind(map_ty) == K::Adt
                && self.world.path_small(self.world.tys.a(map_ty)) == "std::collections::hash::map::HashMap"
                && self.world.tys.args_of(map_ty).len() >= 3
                && let Some((base_off, hb_map_ty)) = self.field_offset_by_name(map_ty, "base")?
                && let Some((tbl_rel, raw_tbl_ty)) = self.field_offset_by_name(hb_map_ty, "table")?
                && let Some((rt_rel, rt_inner_ty)) = self.field_offset_by_name(raw_tbl_ty, "table")?
                && let Some((ctrl_rel, _)) = self.field_offset_by_name(rt_inner_ty, "ctrl")?
                && let Some((mask_rel, _)) = self.field_offset_by_name(rt_inner_ty, "bucket_mask")?
                && let Some((items_rel, _)) = self.field_offset_by_name(rt_inner_ty, "items")?
                && let Some(&kv_ty) = self.world.tys.args_of(raw_tbl_ty).first()
                && self.world.tys.kind(kv_ty) == K::Tuple
                && self.world.tys.args_of(kv_ty).len() == 2
            {
                let args = self.world.tys.args_of(map_ty).to_vec();
                let k_ty = args[0];
                let v_ty = args[1];
                let (kv_lay, _) = self.field_layout(kv_ty, NONE)?;
                let k_off = kv_lay.offsets[0];
                let v_off = kv_lay.offsets[1];
                let kv_size = kv_lay.size;
                let base_rt = base_off + tbl_rel + rt_rel;
                let ctrl_off = base_rt + ctrl_rel;
                let mask_off = base_rt + mask_rel;
                let items_off = base_rt + items_rel;
                let map_ptr = self.scalar(values[0].0, values[0].1)?;
                let f_ty = self.world.normalize_deep(values[1].1);
                let f_lay = self.lay(f_ty)?;
                let f_arg = if f_lay.size > 0 {
                    let f_slot = self.slot(f_lay.size, f_lay.align)?;
                    self.store(Place::Mem(f_slot, None), values[1].0, f_ty)?;
                    V::Mem(f_slot)
                } else {
                    values[1].0
                };
                let zero64 = self.b.iconst(Type::I64, 0);
                let one64 = self.b.iconst(Type::I64, 1);
                let sixteen64 = self.b.iconst(Type::I64, 16);
                let mask = self.b.load(Type::I64, MemFlags::aligned(8), map_ptr, mask_off as i32);
                let has_tbl = self.b.icmp(IntCC::Ne, mask, zero64);
                let loop_start = self.b.create_block();
                let hdr = self.b.create_block();
                let body = self.b.create_block();
                let call_bb = self.b.create_block();
                let erase_bb = self.b.create_block();
                let step = self.b.create_block();
                let done_bb = self.b.create_block();
                self.b.brif(has_tbl, loop_start, &[], done_bb, &[]);
                self.b.switch_to_block(loop_start);
                let ctrl = self.b.load(Type::Ptr, MemFlags::aligned(8), map_ptr, ctrl_off as i32);
                let n = self.b.binary(BinaryOp::Iadd, mask, one64);
                let idx_var = self.b.declare_var(Type::I64);
                self.b.def_var(idx_var, zero64);
                self.b.jump(hdr, &[]);
                self.b.switch_to_block(hdr);
                let idx = self.b.use_var(idx_var);
                let more = self.b.icmp(IntCC::Ult, idx, n);
                self.b.brif(more, body, &[], done_bb, &[]);
                self.b.switch_to_block(body);
                let idx_p = self.b.cast(CastOp::Bitcast, Type::Ptr, idx);
                let tp = self.b.binary(BinaryOp::Iadd, ctrl, idx_p);
                let tag = self.b.load(Type::I8, MemFlags::aligned(1), tp, 0);
                let zero8 = self.b.iconst(Type::I8, 0);
                let is_full = self.b.icmp(IntCC::Sge, tag, zero8);
                self.b.brif(is_full, call_bb, &[], step, &[]);
                self.b.switch_to_block(call_bb);
                let bptr = if kv_size == 0 {
                    ctrl
                } else {
                    let idx1 = self.b.binary(BinaryOp::Iadd, idx, one64);
                    let es = self.b.iconst(Type::I64, kv_size as u128);
                    let off = self.b.binary(BinaryOp::Imul, idx1, es);
                    let off_p = self.b.cast(CastOp::Bitcast, Type::Ptr, off);
                    self.b.binary(BinaryOp::Isub, ctrl, off_p)
                };
                let k_ptr = if k_off == 0 {
                    bptr
                } else {
                    let ko = self.b.iconst(Type::Ptr, k_off as u128);
                    self.b.binary(BinaryOp::Iadd, bptr, ko)
                };
                let v_ptr = if v_off == 0 {
                    bptr
                } else {
                    let vo = self.b.iconst(Type::Ptr, v_off as u128);
                    self.b.binary(BinaryOp::Iadd, bptr, vo)
                };
                let k_ref = self.world.tys.reference(k_ty, false);
                let v_mut = self.world.tys.reference(v_ty, true);
                let keep_v = self.call_callable_val(
                    f_arg,
                    f_ty,
                    &[(V::Scalar(k_ptr), k_ref), (V::Scalar(v_ptr), v_mut)],
                    Tys::BOOL,
                    expr,
                )?;
                if !self.dead() {
                    let keep = self.scalar(keep_v, Tys::BOOL)?;
                    self.b.brif(keep, step, &[], erase_bb, &[]);
                }
                self.b.switch_to_block(erase_bb);
                let del_tag = self.b.iconst(Type::I8, 0x80);
                self.b.store(MemFlags::aligned(1), del_tag, tp, 0);
                let sub = self.b.binary(BinaryOp::Isub, idx, sixteen64);
                let wrapped = self.b.binary(BinaryOp::Band, sub, mask);
                let mirror = self.b.binary(BinaryOp::Iadd, wrapped, sixteen64);
                let mirror_p = self.b.cast(CastOp::Bitcast, Type::Ptr, mirror);
                let mp = self.b.binary(BinaryOp::Iadd, ctrl, mirror_p);
                self.b.store(MemFlags::aligned(1), del_tag, mp, 0);
                let cur_items = self.b.load(Type::I64, MemFlags::aligned(8), map_ptr, items_off as i32);
                let next_items = self.b.binary(BinaryOp::Isub, cur_items, one64);
                self.b.store(MemFlags::aligned(8), next_items, map_ptr, items_off as i32);
                if self.needs_drop(kv_ty)? {
                    let pad = self.cleanup_pad()?;
                    self.drop_glue(bptr, kv_ty, pad)?;
                }
                if !self.dead() {
                    self.b.jump(step, &[]);
                }
                self.b.switch_to_block(step);
                let cur_i = self.b.use_var(idx_var);
                let next_i = self.b.binary(BinaryOp::Iadd, cur_i, one64);
                self.b.def_var(idx_var, next_i);
                self.b.jump(hdr, &[]);
                self.b.switch_to_block(done_bb);
                if self.needs_drop(f_ty)?
                    && let V::Mem(f_slot) = f_arg
                {
                    let pad = self.cleanup_pad()?;
                    self.drop_glue(f_slot, f_ty, pad)?;
                }
                return Ok(Some(V::Zst));
            }
        }
        if name == "hash_one" && values.len() == 2 && ret_ty == Ty(K::U64 as u32) && self.world.tys.kind(recv_ty).is_ref() {
            let s_ty = self.world.normalize_deep(self.world.tys.inner(recv_ty));
            if self.world.tys.kind(s_ty) == K::Adt
                && self.world.name(self.world.tys.a(s_ty)) == "BuildHasherDefault"
                && let Some(&h_ty) = self.world.tys.args_of(s_ty).first()
                && let Some(h) = self.emit_ext_hash_key(h_ty, values[1].0, values[1].1, expr)?
            {
                return Ok(Some(V::Scalar(h)));
            }
        }
        if name == "eq"
            && values.len() == 2
            && ret_ty == Tys::BOOL
            && self.world.tys.kind(recv_ty).is_ref()
            && self.world.tys.kind(values[1].1).is_ref()
        {
            if let Some((p0, l0)) = self.extract_str_ref_bytes(values[0].0, recv_ty)?
                && let Some((p1, l1)) = self.extract_str_ref_bytes(values[1].0, values[1].1)?
            {
                return Ok(Some(V::Scalar(self.emit_bytes_eq(p0, l0, p1, l1))));
            }
            let inner0 = self.world.normalize_deep(self.world.tys.inner(recv_ty));
            let inner1 = self.world.normalize_deep(self.world.tys.inner(values[1].1));
            let is_eq_handled = matches!(self.world.tys.kind(inner0), K::Tuple | K::Array | K::Slice)
                || self.is_option_ty(inner0)
                || self.vec_field_offsets(inner0)?.is_some();
            if inner0 == inner1 && is_eq_handled && self.can_eq_inner(inner0, expr) {
                if self.world.tys.kind(inner0) == K::Slice {
                    let elem_ty = self.world.normalize_deep(self.world.tys.inner(inner0));
                    let (p0, l0) = self.pair(values[0].0, recv_ty)?;
                    let (p1, l1) = self.pair(values[1].0, values[1].1)?;
                    if let Some(eq_v) = self.emit_seq_eq(p0, l0, p1, l1, elem_ty, expr)? {
                        return Ok(Some(V::Scalar(eq_v)));
                    }
                } else {
                    let p0 = self.scalar(values[0].0, recv_ty)?;
                    let p1 = self.scalar(values[1].0, values[1].1)?;
                    if let Some(eq_v) = self.emit_eq_ptrs(p0, p1, inner0, expr)? {
                        return Ok(Some(V::Scalar(eq_v)));
                    }
                }
            }
        }
        if name == "hash"
            && values.len() == 2
            && ret_ty == Tys::UNIT
            && self.world.tys.kind(recv_ty).is_ref()
            && self.world.tys.kind(values[1].1) == K::RefMut
        {
            let inner_ty = self.world.normalize_deep(self.world.tys.inner(recv_ty));
            let h_ty = self.world.normalize_deep(self.world.tys.inner(values[1].1));
            let is_handled = self.is_str_or_string_ty(inner_ty)
                || self.is_option_ty(inner_ty)
                || matches!(self.world.tys.kind(inner_ty), K::Tuple | K::Slice | K::Array)
                || self.vec_field_offsets(inner_ty)?.is_some();
            if is_handled
                && let Some(hasher_trait) = self.world.path_def("core::hash::Hasher")
                && let Some(write_method) = self.world.trait_method(hasher_trait, "write")
            {
                let write_args = self.world.tys.tuple(&[h_ty]);
                if let Ok(write_abi) = self.abi_for(write_method, write_args, expr) {
                    let state_ptr = self.scalar(values[1].0, values[1].1)?;
                    if self.emit_hash_ref(values[0].0, recv_ty, state_ptr, h_ty, &write_abi, expr)? {
                        return Ok(Some(V::Zst));
                    }
                }
            }
        }
        Ok(None)
    }

    fn emit_ext_hash_key(&mut self, h_ty: Ty, k_val: V, k_ty: Ty, expr: u32) -> R<Option<Value>> {
        let Some(default_trait) = self.world.path_def("core::default::Default") else {
            return Ok(None);
        };
        let Some(default_method) = self.world.trait_method(default_trait, "default") else {
            return Ok(None);
        };
        let Some(hash_trait) = self.world.path_def("core::hash::Hash") else {
            return Ok(None);
        };
        let Some(hash_method) = self.world.trait_method(hash_trait, "hash") else {
            return Ok(None);
        };
        let Some(hasher_trait) = self.world.path_def("core::hash::Hasher") else {
            return Ok(None);
        };
        let Some(finish_method) = self.world.trait_method(hasher_trait, "finish") else {
            return Ok(None);
        };
        let def_args = self.world.tys.tuple(&[h_ty]);
        let Ok(def_abi) = self.abi_for(default_method, def_args, expr) else {
            return Ok(None);
        };
        let Ok(fin_abi) = self.abi_for(finish_method, def_args, expr) else {
            return Ok(None);
        };
        let mut qv = k_val;
        let mut qt = k_ty;
        while self.world.tys.kind(qt).is_ref() && self.world.tys.kind(self.world.tys.inner(qt)).is_ref() {
            let p = self.scalar(qv, qt)?;
            qt = self.world.tys.inner(qt);
            qv = self.read(Place::Mem(p, None), qt)?;
        }
        let key_inner = self.world.normalize_deep(if self.world.tys.kind(qt).is_ref() {
            self.world.tys.inner(qt)
        } else {
            qt
        });
        let use_struct_hash = self.is_str_or_string_ty(key_inner)
            || self.is_option_ty(key_inner)
            || matches!(self.world.tys.kind(key_inner), K::Tuple | K::Slice | K::Array | K::Bool | K::Char)
            || self.world.tys.kind(key_inner).is_int()
            || self.vec_field_offsets(key_inner)?.is_some();
        if use_struct_hash
            && let Some(write_method) = self.world.trait_method(hasher_trait, "write")
            && let Ok(write_abi) = self.abi_for(write_method, def_args, expr)
        {
            let h_val = self.call_args(&def_abi, &[], h_ty)?;
            let h_lay = self.lay(h_ty)?;
            let h_slot = self.slot(h_lay.size.max(1), h_lay.align)?;
            self.store(Place::Mem(h_slot, None), h_val, h_ty)?;
            let k_ref_val = if self.world.tys.kind(qt).is_ref() {
                qv
            } else {
                let kp = self.spill(qv, qt)?;
                V::Scalar(self.place_addr(kp, qt, expr)?)
            };
            let k_ref_ty = self.world.tys.reference(key_inner, false);
            if self.emit_hash_ref(k_ref_val, k_ref_ty, h_slot, h_ty, &write_abi, expr)? {
                let h_ref_ty = self.world.tys.reference(h_ty, false);
                let u64_ty = Ty(K::U64 as u32);
                let out = self.call_args(&fin_abi, &[(V::Scalar(h_slot), h_ref_ty)], u64_ty)?;
                return Ok(Some(self.scalar(out, u64_ty)?));
            }
        }
        let hash_args = self.world.tys.tuple(&[key_inner, h_ty]);
        let Ok(hash_abi) = self.abi_for(hash_method, hash_args, expr) else {
            return Ok(None);
        };
        let h_val = self.call_args(&def_abi, &[], h_ty)?;
        let h_lay = self.lay(h_ty)?;
        let h_slot = self.slot(h_lay.size.max(1), h_lay.align)?;
        self.store(Place::Mem(h_slot, None), h_val, h_ty)?;
        let k_ref_val = if self.world.tys.kind(qt).is_ref() {
            qv
        } else {
            let kp = self.spill(qv, qt)?;
            V::Scalar(self.place_addr(kp, qt, expr)?)
        };
        let k_ref_ty = self.world.tys.reference(key_inner, false);
        let h_mut_ty = self.world.tys.reference(h_ty, true);
        let _ = self.call_args(&hash_abi, &[(k_ref_val, k_ref_ty), (V::Scalar(h_slot), h_mut_ty)], Tys::UNIT)?;
        let h_ref_ty = self.world.tys.reference(h_ty, false);
        let u64_ty = Ty(K::U64 as u32);
        let out = self.call_args(&fin_abi, &[(V::Scalar(h_slot), h_ref_ty)], u64_ty)?;
        Ok(Some(self.scalar(out, u64_ty)?))
    }

    fn is_option_ty(&mut self, ty: Ty) -> bool {
        let ty = self.world.normalize_deep(ty);
        self.world.tys.kind(ty) == K::Adt
            && self.world.prelude_def("Option", true) == Some(self.world.tys.a(ty))
            && !self.world.tys.args_of(ty).is_empty()
    }

    fn is_str_or_string_ty(&mut self, ty: Ty) -> bool {
        let ty = self.world.normalize_deep(ty);
        if ty == Tys::STR {
            return true;
        }
        if self.world.tys.kind(ty) == K::Adt {
            let def = self.world.tys.a(ty);
            if self.world.prelude_def("String", true) == Some(def) {
                return true;
            }
            if self.world.lang_def("owned_box") == Some(def) && self.world.tys.args_of(ty).first().copied() == Some(Tys::STR) {
                return true;
            }
        }
        false
    }

    fn extract_str_ref_bytes(&mut self, val: V, ref_ty: Ty) -> R<Option<(Value, Value)>> {
        let ref_ty = self.world.normalize_deep(ref_ty);
        if !self.world.tys.kind(ref_ty).is_ref() {
            return Ok(None);
        }
        let inner = self.world.normalize_deep(self.world.tys.inner(ref_ty));
        if inner == Tys::STR {
            let (p, l) = self.pair(val, ref_ty)?;
            return Ok(Some((p, l)));
        }
        if self.world.tys.kind(inner) == K::Adt {
            let def = self.world.tys.a(inner);
            if self.world.lang_def("owned_box") == Some(def) && self.world.tys.args_of(inner).first().copied() == Some(Tys::STR) {
                let sp = self.scalar(val, ref_ty)?;
                let p = self.b.load(Type::Ptr, MemFlags::aligned(8), sp, 0);
                let l = self.b.load(Type::I64, MemFlags::aligned(8), sp, 8);
                return Ok(Some((p, l)));
            }
            if self.world.prelude_def("String", true) == Some(def)
                && let Some((ptr_off, _, len_off, _)) = self.vec_field_offsets(inner)?
            {
                let sp = self.scalar(val, ref_ty)?;
                let p = self.b.load(Type::Ptr, MemFlags::aligned(8), sp, ptr_off as i32);
                let l = self.b.load(Type::I64, MemFlags::aligned(8), sp, len_off as i32);
                return Ok(Some((p, l)));
            }
        }
        Ok(None)
    }

    fn emit_bytes_eq(&mut self, p0: Value, l0: Value, p1: Value, l1: Value) -> Value {
        let res_v = self.b.declare_var(Type::I8);
        let zero8 = self.b.iconst(Type::I8, 0);
        let one8 = self.b.iconst(Type::I8, 1);
        let zero64 = self.b.iconst(Type::I64, 0);
        let one64 = self.b.iconst(Type::I64, 1);
        self.b.def_var(res_v, zero8);
        let same_len = self.b.icmp(IntCC::Eq, l0, l1);
        let loop_init = self.b.create_block();
        let hdr = self.b.create_block();
        let body = self.b.create_block();
        let step = self.b.create_block();
        let eq_bb = self.b.create_block();
        let done = self.b.create_block();
        self.b.brif(same_len, loop_init, &[], done, &[]);
        self.b.switch_to_block(loop_init);
        let idx_v = self.b.declare_var(Type::I64);
        self.b.def_var(idx_v, zero64);
        self.b.jump(hdr, &[]);
        self.b.switch_to_block(hdr);
        let idx = self.b.use_var(idx_v);
        let more = self.b.icmp(IntCC::Ult, idx, l0);
        self.b.brif(more, body, &[], eq_bb, &[]);
        self.b.switch_to_block(body);
        let idx_p = self.b.cast(CastOp::Bitcast, Type::Ptr, idx);
        let a_ptr = self.b.binary(BinaryOp::Iadd, p0, idx_p);
        let b_ptr = self.b.binary(BinaryOp::Iadd, p1, idx_p);
        let a_b = self.b.load(Type::I8, MemFlags::aligned(1), a_ptr, 0);
        let b_b = self.b.load(Type::I8, MemFlags::aligned(1), b_ptr, 0);
        let same_b = self.b.icmp(IntCC::Eq, a_b, b_b);
        self.b.brif(same_b, step, &[], done, &[]);
        self.b.switch_to_block(step);
        let next = self.b.binary(BinaryOp::Iadd, idx, one64);
        self.b.def_var(idx_v, next);
        self.b.jump(hdr, &[]);
        self.b.switch_to_block(eq_bb);
        self.b.def_var(res_v, one8);
        self.b.jump(done, &[]);
        self.b.switch_to_block(done);
        self.b.use_var(res_v)
    }

    fn emit_hash_ref(&mut self, ref_val: V, ref_ty: Ty, state_ptr: Value, h_ty: Ty, write_abi: &FnAbi, expr: u32) -> R<bool> {
        let ref_ty = self.world.normalize_deep(ref_ty);
        let inner_ty = self.world.normalize_deep(self.world.tys.inner(ref_ty));
        let h_mut_ty = self.world.tys.reference(h_ty, true);
        let u8_slice_ty = self.world.tys.slice(Ty(K::U8 as u32));
        let bytes_ref_ty = self.world.tys.reference(u8_slice_ty, false);
        if let Some((s_ptr, s_len)) = self.extract_str_ref_bytes(ref_val, ref_ty)? {
            let _ = self.call_args(
                write_abi,
                &[(V::Scalar(state_ptr), h_mut_ty), (V::Pair(s_ptr, s_len), bytes_ref_ty)],
                Tys::UNIT,
            )?;
            let ff_slot = self.slot(1, 1)?;
            let ff = self.b.iconst(Type::I8, 0xff);
            self.b.store(MemFlags::aligned(1), ff, ff_slot, 0);
            let one = self.b.iconst(Type::I64, 1);
            let _ = self.call_args(
                write_abi,
                &[(V::Scalar(state_ptr), h_mut_ty), (V::Pair(ff_slot, one), bytes_ref_ty)],
                Tys::UNIT,
            )?;
            return Ok(true);
        }
        let ik = self.world.tys.kind(inner_ty);
        if ik.is_int() || matches!(ik, K::Bool | K::Char) {
            let ptr = self.scalar(ref_val, ref_ty)?;
            let lay = self.lay(inner_ty)?;
            let sz = self.b.iconst(Type::I64, lay.size as u128);
            let _ = self.call_args(
                write_abi,
                &[(V::Scalar(state_ptr), h_mut_ty), (V::Pair(ptr, sz), bytes_ref_ty)],
                Tys::UNIT,
            )?;
            return Ok(true);
        }
        if ik == K::Tuple {
            let ptr = self.scalar(ref_val, ref_ty)?;
            let lay = self.lay(inner_ty)?;
            let elems = self.world.tys.args_small(inner_ty);
            for (i, &et) in elems.iter().enumerate() {
                let off = lay.offsets[i];
                let ep = if off == 0 {
                    ptr
                } else {
                    let o = self.b.iconst(Type::Ptr, off as u128);
                    self.b.binary(BinaryOp::Iadd, ptr, o)
                };
                let er = self.world.tys.reference(et, false);
                if !self.emit_hash_ref(V::Scalar(ep), er, state_ptr, h_ty, write_abi, expr)? {
                    return Ok(false);
                }
            }
            return Ok(true);
        }
        let seq_info: Option<(Value, Value, Ty, bool)> = if ik == K::Slice {
            let elem_ty = self.world.normalize_deep(self.world.tys.inner(inner_ty));
            let (ptr, len) = self.pair(ref_val, ref_ty)?;
            Some((ptr, len, elem_ty, true))
        } else if ik == K::Array {
            let elem_ty = self.world.normalize_deep(self.world.tys.inner(inner_ty));
            let ptr = self.scalar(ref_val, ref_ty)?;
            let len = self.b.iconst(Type::I64, self.world.tys.b(inner_ty) as u128);
            Some((ptr, len, elem_ty, false))
        } else if let Some((ptr_off, _, len_off, elem_ty)) = self.vec_field_offsets(inner_ty)? {
            let vec_ptr = self.scalar(ref_val, ref_ty)?;
            let ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), vec_ptr, ptr_off as i32);
            let len = self.b.load(Type::I64, MemFlags::aligned(8), vec_ptr, len_off as i32);
            Some((ptr, len, elem_ty, true))
        } else {
            None
        };
        if let Some((data_ptr, len, elem_ty, hash_len_prefix)) = seq_info {
            if hash_len_prefix {
                let len_slot = self.slot(8, 8)?;
                self.b.store(MemFlags::aligned(8), len, len_slot, 0);
                let eight = self.b.iconst(Type::I64, 8);
                let _ = self.call_args(
                    write_abi,
                    &[(V::Scalar(state_ptr), h_mut_ty), (V::Pair(len_slot, eight), bytes_ref_ty)],
                    Tys::UNIT,
                )?;
            }
            let elem_lay = self.lay(elem_ty)?;
            let elem_ref_ty = self.world.tys.reference(elem_ty, false);
            let zero = self.b.iconst(Type::I64, 0);
            let one = self.b.iconst(Type::I64, 1);
            let idx_var = self.b.declare_var(Type::I64);
            self.b.def_var(idx_var, zero);
            let hdr = self.b.create_block();
            let body = self.b.create_block();
            let done = self.b.create_block();
            self.b.jump(hdr, &[]);
            self.b.switch_to_block(hdr);
            let idx = self.b.use_var(idx_var);
            let more = self.b.icmp(IntCC::Ult, idx, len);
            self.b.brif(more, body, &[], done, &[]);
            self.b.switch_to_block(body);
            let elem_ptr = if elem_lay.size == 0 {
                data_ptr
            } else {
                let es = self.b.iconst(Type::I64, elem_lay.size as u128);
                let off = self.b.binary(BinaryOp::Imul, idx, es);
                let off_p = self.b.cast(CastOp::Bitcast, Type::Ptr, off);
                self.b.binary(BinaryOp::Iadd, data_ptr, off_p)
            };
            if !self.emit_hash_ref(V::Scalar(elem_ptr), elem_ref_ty, state_ptr, h_ty, write_abi, expr)? {
                return Ok(false);
            }
            if !self.dead() {
                let next = self.b.binary(BinaryOp::Iadd, idx, one);
                self.b.def_var(idx_var, next);
                self.b.jump(hdr, &[]);
            }
            self.b.switch_to_block(done);
            return Ok(true);
        }
        if self.is_option_ty(inner_ty)
            && let Some(some_v) = self.adt_variant_by_name(self.world.tys.a(inner_ty), "Some")
        {
            let t_ty = self.world.normalize_deep(self.world.tys.arg(inner_ty, 0));
            let opt_ptr = self.scalar(ref_val, ref_ty)?;
            let is_some = self.variant_test(Place::Mem(opt_ptr, None), inner_ty, some_v)?;
            let tag_slot = self.slot(1, 1)?;
            let one64 = self.b.iconst(Type::I64, 1);
            let some_bb = self.b.create_block();
            let none_bb = self.b.create_block();
            let done_bb = self.b.create_block();
            if let Some(cond) = is_some {
                self.b.brif(cond, some_bb, &[], none_bb, &[]);
            } else {
                self.b.jump(some_bb, &[]);
            }
            self.b.switch_to_block(none_bb);
            let z8 = self.b.iconst(Type::I8, 0);
            self.b.store(MemFlags::aligned(1), z8, tag_slot, 0);
            let _ = self.call_args(
                write_abi,
                &[(V::Scalar(state_ptr), h_mut_ty), (V::Pair(tag_slot, one64), bytes_ref_ty)],
                Tys::UNIT,
            )?;
            self.b.jump(done_bb, &[]);
            self.b.switch_to_block(some_bb);
            let o8 = self.b.iconst(Type::I8, 1);
            self.b.store(MemFlags::aligned(1), o8, tag_slot, 0);
            let _ = self.call_args(
                write_abi,
                &[(V::Scalar(state_ptr), h_mut_ty), (V::Pair(tag_slot, one64), bytes_ref_ty)],
                Tys::UNIT,
            )?;
            let payload_place = self.project_field_any(Place::Mem(opt_ptr, None), inner_ty, some_v, 0, expr)?;
            let payload_addr = self.place_addr(payload_place, t_ty, expr)?;
            let t_ref_ty = self.world.tys.reference(t_ty, false);
            if !self.emit_hash_ref(V::Scalar(payload_addr), t_ref_ty, state_ptr, h_ty, write_abi, expr)? {
                return Ok(false);
            }
            if !self.dead() {
                self.b.jump(done_bb, &[]);
            }
            self.b.switch_to_block(done_bb);
            return Ok(true);
        }
        let Some(hash_trait) = self.world.path_def("core::hash::Hash") else {
            return Ok(false);
        };
        let Some(hash_method) = self.world.trait_method(hash_trait, "hash") else {
            return Ok(false);
        };
        let hash_args = self.world.tys.tuple(&[inner_ty, h_ty]);
        let Ok(hash_abi) = self.abi_for(hash_method, hash_args, expr) else {
            return Ok(false);
        };
        let _ = self.call_args(&hash_abi, &[(ref_val, ref_ty), (V::Scalar(state_ptr), h_mut_ty)], Tys::UNIT)?;
        Ok(true)
    }

    fn emit_seq_eq(&mut self, p0: Value, l0: Value, p1: Value, l1: Value, elem_ty: Ty, expr: u32) -> R<Option<Value>> {
        let elem_lay = self.lay(elem_ty)?;
        let res_v = self.b.declare_var(Type::I8);
        let zero8 = self.b.iconst(Type::I8, 0);
        let one8 = self.b.iconst(Type::I8, 1);
        let zero64 = self.b.iconst(Type::I64, 0);
        let one64 = self.b.iconst(Type::I64, 1);
        self.b.def_var(res_v, zero8);
        let same_len = self.b.icmp(IntCC::Eq, l0, l1);
        let init_bb = self.b.create_block();
        let hdr = self.b.create_block();
        let body = self.b.create_block();
        let step = self.b.create_block();
        let eq_bb = self.b.create_block();
        let done = self.b.create_block();
        self.b.brif(same_len, init_bb, &[], done, &[]);
        self.b.switch_to_block(init_bb);
        let idx_v = self.b.declare_var(Type::I64);
        self.b.def_var(idx_v, zero64);
        self.b.jump(hdr, &[]);
        self.b.switch_to_block(hdr);
        let idx = self.b.use_var(idx_v);
        let more = self.b.icmp(IntCC::Ult, idx, l0);
        self.b.brif(more, body, &[], eq_bb, &[]);
        self.b.switch_to_block(body);
        let (ep0, ep1) = if elem_lay.size == 0 {
            (p0, p1)
        } else {
            let es = self.b.iconst(Type::I64, elem_lay.size as u128);
            let off = self.b.binary(BinaryOp::Imul, idx, es);
            let off_p = self.b.cast(CastOp::Bitcast, Type::Ptr, off);
            (self.b.binary(BinaryOp::Iadd, p0, off_p), self.b.binary(BinaryOp::Iadd, p1, off_p))
        };
        let Some(ev) = self.emit_eq_ptrs(ep0, ep1, elem_ty, expr)? else {
            return Ok(None);
        };
        self.b.brif(ev, step, &[], done, &[]);
        self.b.switch_to_block(step);
        let next = self.b.binary(BinaryOp::Iadd, idx, one64);
        self.b.def_var(idx_v, next);
        self.b.jump(hdr, &[]);
        self.b.switch_to_block(eq_bb);
        self.b.def_var(res_v, one8);
        self.b.jump(done, &[]);
        self.b.switch_to_block(done);
        Ok(Some(self.b.use_var(res_v)))
    }

    fn can_eq_inner(&mut self, ty: Ty, expr: u32) -> bool {
        let ty = self.world.normalize_deep(ty);
        let k = self.world.tys.kind(ty);
        if k.is_int() || matches!(k, K::Bool | K::Char | K::F32 | K::F64) || self.is_str_or_string_ty(ty) {
            return true;
        }
        if k == K::Tuple {
            let elems = self.world.tys.args_small(ty);
            return elems.iter().all(|&et| self.can_eq_inner(et, expr));
        }
        if matches!(k, K::Array | K::Slice) {
            let elem_ty = self.world.normalize_deep(self.world.tys.inner(ty));
            return self.can_eq_inner(elem_ty, expr);
        }
        if self.is_option_ty(ty) {
            let t_ty = self.world.normalize_deep(self.world.tys.arg(ty, 0));
            return self.can_eq_inner(t_ty, expr);
        }
        if let Ok(Some((_, _, _, elem_ty))) = self.vec_field_offsets(ty) {
            return self.can_eq_inner(elem_ty, expr);
        }
        let Some(eq_trait) = self.world.lang_def("eq") else {
            return false;
        };
        let Some(eq_method) = self.world.trait_method(eq_trait, "eq") else {
            return false;
        };
        let eq_args = self.world.tys.tuple(&[ty, ty]);
        self.abi_for(eq_method, eq_args, expr).is_ok()
    }

    fn emit_eq_ptrs(&mut self, p0: Value, p1: Value, ty: Ty, expr: u32) -> R<Option<Value>> {
        let ty = self.world.normalize_deep(ty);
        let k = self.world.tys.kind(ty);
        if k.is_int() || matches!(k, K::Bool | K::Char) {
            let lay = self.lay(ty)?;
            if lay.size == 16 {
                let a0 = self.b.load(Type::I64, MemFlags::aligned(lay.align.min(8)), p0, 0);
                let b0 = self.b.load(Type::I64, MemFlags::aligned(lay.align.min(8)), p1, 0);
                let a1 = self.b.load(Type::I64, MemFlags::aligned(lay.align.min(8)), p0, 8);
                let b1 = self.b.load(Type::I64, MemFlags::aligned(lay.align.min(8)), p1, 8);
                let e0 = self.b.icmp(IntCC::Eq, a0, b0);
                let e1 = self.b.icmp(IntCC::Eq, a1, b1);
                return Ok(Some(self.b.binary(BinaryOp::Band, e0, e1)));
            }
            let ir = match lay.size {
                1 => Type::I8,
                2 => Type::I16,
                4 => Type::I32,
                _ => Type::I64,
            };
            let a = self.b.load(ir, MemFlags::aligned(lay.align.max(1)), p0, 0);
            let b = self.b.load(ir, MemFlags::aligned(lay.align.max(1)), p1, 0);
            return Ok(Some(self.b.icmp(IntCC::Eq, a, b)));
        }
        if matches!(k, K::F32 | K::F64) {
            let ir = if k == K::F32 { Type::F32 } else { Type::F64 };
            let al = if k == K::F32 { 4 } else { 8 };
            let a = self.b.load(ir, MemFlags::aligned(al), p0, 0);
            let b = self.b.load(ir, MemFlags::aligned(al), p1, 0);
            return Ok(Some(self.b.fcmp(FloatCC::Oeq, a, b)));
        }
        if self.is_str_or_string_ty(ty) {
            let rty = self.world.tys.reference(ty, false);
            if let Some((a0, l0)) = self.extract_str_ref_bytes(V::Scalar(p0), rty)?
                && let Some((a1, l1)) = self.extract_str_ref_bytes(V::Scalar(p1), rty)?
            {
                return Ok(Some(self.emit_bytes_eq(a0, l0, a1, l1)));
            }
        }
        if k == K::Array {
            let elem_ty = self.world.normalize_deep(self.world.tys.inner(ty));
            let len = self.b.iconst(Type::I64, self.world.tys.b(ty) as u128);
            return self.emit_seq_eq(p0, len, p1, len, elem_ty, expr);
        }
        if let Some((ptr_off, _, len_off, elem_ty)) = self.vec_field_offsets(ty)? {
            let a_ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), p0, ptr_off as i32);
            let a_len = self.b.load(Type::I64, MemFlags::aligned(8), p0, len_off as i32);
            let b_ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), p1, ptr_off as i32);
            let b_len = self.b.load(Type::I64, MemFlags::aligned(8), p1, len_off as i32);
            return self.emit_seq_eq(a_ptr, a_len, b_ptr, b_len, elem_ty, expr);
        }
        if self.is_option_ty(ty)
            && let Some(some_v) = self.adt_variant_by_name(self.world.tys.a(ty), "Some")
        {
            let t_ty = self.world.normalize_deep(self.world.tys.arg(ty, 0));
            let s0 = self.variant_test(Place::Mem(p0, None), ty, some_v)?;
            let s1 = self.variant_test(Place::Mem(p1, None), ty, some_v)?;
            let one8 = self.b.iconst(Type::I8, 1);
            let c0 = s0.unwrap_or(one8);
            let c1 = s1.unwrap_or(one8);
            let res_v = self.b.declare_var(Type::I8);
            let zero8 = self.b.iconst(Type::I8, 0);
            self.b.def_var(res_v, zero8);
            let same_tag = self.b.icmp(IntCC::Eq, c0, c1);
            let same_bb = self.b.create_block();
            let both_some = self.b.create_block();
            let both_none = self.b.create_block();
            let done = self.b.create_block();
            self.b.brif(same_tag, same_bb, &[], done, &[]);
            self.b.switch_to_block(same_bb);
            self.b.brif(c0, both_some, &[], both_none, &[]);
            self.b.switch_to_block(both_none);
            self.b.def_var(res_v, one8);
            self.b.jump(done, &[]);
            self.b.switch_to_block(both_some);
            let pl0 = self.project_field_any(Place::Mem(p0, None), ty, some_v, 0, expr)?;
            let pl1 = self.project_field_any(Place::Mem(p1, None), ty, some_v, 0, expr)?;
            let a0 = self.place_addr(pl0, t_ty, expr)?;
            let a1 = self.place_addr(pl1, t_ty, expr)?;
            let Some(peq) = self.emit_eq_ptrs(a0, a1, t_ty, expr)? else {
                return Ok(None);
            };
            self.b.def_var(res_v, peq);
            self.b.jump(done, &[]);
            self.b.switch_to_block(done);
            return Ok(Some(self.b.use_var(res_v)));
        }
        if k == K::Tuple {
            let elems = self.world.tys.args_small(ty);
            if elems.is_empty() {
                return Ok(Some(self.b.iconst(Type::I8, 1)));
            }
            let lay = self.lay(ty)?;
            let res_v = self.b.declare_var(Type::I8);
            let zero8 = self.b.iconst(Type::I8, 0);
            let one8 = self.b.iconst(Type::I8, 1);
            self.b.def_var(res_v, zero8);
            let done = self.b.create_block();
            for (i, &et) in elems.iter().enumerate() {
                let off = lay.offsets[i];
                let ep0 = if off == 0 {
                    p0
                } else {
                    let o = self.b.iconst(Type::Ptr, off as u128);
                    self.b.binary(BinaryOp::Iadd, p0, o)
                };
                let ep1 = if off == 0 {
                    p1
                } else {
                    let o = self.b.iconst(Type::Ptr, off as u128);
                    self.b.binary(BinaryOp::Iadd, p1, o)
                };
                let Some(ev) = self.emit_eq_ptrs(ep0, ep1, et, expr)? else {
                    return Ok(None);
                };
                let next_bb = self.b.create_block();
                self.b.brif(ev, next_bb, &[], done, &[]);
                self.b.switch_to_block(next_bb);
            }
            self.b.def_var(res_v, one8);
            self.b.jump(done, &[]);
            self.b.switch_to_block(done);
            return Ok(Some(self.b.use_var(res_v)));
        }
        let Some(eq_trait) = self.world.lang_def("eq") else {
            return Ok(None);
        };
        let Some(eq_method) = self.world.trait_method(eq_trait, "eq") else {
            return Ok(None);
        };
        let eq_args = self.world.tys.tuple(&[ty, ty]);
        let Ok(eq_abi) = self.abi_for(eq_method, eq_args, expr) else {
            return Ok(None);
        };
        let rty = self.world.tys.reference(ty, false);
        let res = self.call_args(&eq_abi, &[(V::Scalar(p0), rty), (V::Scalar(p1), rty)], Tys::BOOL)?;
        Ok(Some(self.scalar(res, Tys::BOOL)?))
    }

    fn can_ext_key_eq(&mut self, k_ty: Ty, q_ty: Ty, expr: u32) -> bool {
        let mut qt = q_ty;
        while self.world.tys.kind(qt).is_ref() && self.world.tys.kind(self.world.tys.inner(qt)).is_ref() {
            qt = self.world.tys.inner(qt);
        }
        if !self.world.tys.kind(qt).is_ref() {
            return false;
        }
        let q_inner = self.world.normalize_deep(self.world.tys.inner(qt));
        let k_norm = self.world.normalize_deep(k_ty);
        if self.is_str_or_string_ty(k_norm) && self.is_str_or_string_ty(q_inner) {
            return true;
        }
        if q_inner != k_norm {
            return false;
        }
        self.can_eq_inner(k_norm, expr)
    }

    fn emit_ext_key_eq(&mut self, k_ptr: Value, k_ty: Ty, q_val: V, q_ty: Ty, expr: u32) -> R<Option<Value>> {
        let mut qv = q_val;
        let mut qt = q_ty;
        while self.world.tys.kind(qt).is_ref() && self.world.tys.kind(self.world.tys.inner(qt)).is_ref() {
            let p = self.scalar(qv, qt)?;
            qt = self.world.tys.inner(qt);
            qv = self.read(Place::Mem(p, None), qt)?;
        }
        if !self.world.tys.kind(qt).is_ref() {
            return Ok(None);
        }
        let q_inner = self.world.normalize_deep(self.world.tys.inner(qt));
        let k_norm = self.world.normalize_deep(k_ty);
        if self.is_str_or_string_ty(k_norm) && self.is_str_or_string_ty(q_inner) {
            let k_ref = self.world.tys.reference(k_norm, false);
            if let Some((p0, l0)) = self.extract_str_ref_bytes(V::Scalar(k_ptr), k_ref)?
                && let Some((p1, l1)) = self.extract_str_ref_bytes(qv, qt)?
            {
                return Ok(Some(self.emit_bytes_eq(p0, l0, p1, l1)));
            }
        }
        if q_inner != k_norm {
            return Ok(None);
        }
        let q_ptr = self.scalar(qv, qt)?;
        self.emit_eq_ptrs(k_ptr, q_ptr, k_norm, expr)
    }

    fn emit_ext_set_ctrl(&mut self, ctrl: Value, mask: Value, idx: Value, tag: Value) {
        let idx_p = self.b.cast(CastOp::Bitcast, Type::Ptr, idx);
        let p0 = self.b.binary(BinaryOp::Iadd, ctrl, idx_p);
        self.b.store(MemFlags::aligned(1), tag, p0, 0);
        let sixteen = self.b.iconst(Type::I64, 16);
        let sub = self.b.binary(BinaryOp::Isub, idx, sixteen);
        let wrapped = self.b.binary(BinaryOp::Band, sub, mask);
        let mirror = self.b.binary(BinaryOp::Iadd, wrapped, sixteen);
        let mirror_p = self.b.cast(CastOp::Bitcast, Type::Ptr, mirror);
        let p1 = self.b.binary(BinaryOp::Iadd, ctrl, mirror_p);
        self.b.store(MemFlags::aligned(1), tag, p1, 0);
    }

    fn emit_ext_bptr(&mut self, ctrl: Value, idx: Value, kv_size: u64) -> Value {
        if kv_size == 0 {
            return ctrl;
        }
        let one = self.b.iconst(Type::I64, 1);
        let idx1 = self.b.binary(BinaryOp::Iadd, idx, one);
        let es = self.b.iconst(Type::I64, kv_size as u128);
        let off = self.b.binary(BinaryOp::Imul, idx1, es);
        let off_p = self.b.cast(CastOp::Bitcast, Type::Ptr, off);
        self.b.binary(BinaryOp::Isub, ctrl, off_p)
    }

    fn emit_ext_cap_from_mask(&mut self, mask: Value) -> Value {
        let eight = self.b.iconst(Type::I64, 8);
        let small = self.b.icmp(IntCC::Ult, mask, eight);
        let one = self.b.iconst(Type::I64, 1);
        let n = self.b.binary(BinaryOp::Iadd, mask, one);
        let three = self.b.iconst(Type::I64, 3);
        let div8 = self.b.binary(BinaryOp::Ushr, n, three);
        let seven = self.b.iconst(Type::I64, 7);
        let large = self.b.binary(BinaryOp::Imul, div8, seven);
        self.b.select(small, mask, large)
    }

    fn emit_ext_table_sizes(&mut self, n: Value, kv_size: u64, table_align: u64) -> (Value, Value) {
        let ctrl_off = if kv_size == 0 {
            self.b.iconst(Type::I64, 0)
        } else {
            let es = self.b.iconst(Type::I64, kv_size as u128);
            let raw = self.b.binary(BinaryOp::Imul, n, es);
            let am1 = self.b.iconst(Type::I64, (table_align - 1) as u128);
            let amask = self.b.iconst(Type::I64, (!(table_align - 1)) as u128);
            let added = self.b.binary(BinaryOp::Iadd, raw, am1);
            self.b.binary(BinaryOp::Band, added, amask)
        };
        let sixteen = self.b.iconst(Type::I64, 16);
        let ctrl_bytes = self.b.binary(BinaryOp::Iadd, n, sixteen);
        let alloc_size = self.b.binary(BinaryOp::Iadd, ctrl_off, ctrl_bytes);
        (ctrl_off, alloc_size)
    }

    #[allow(clippy::too_many_arguments)]
    fn emit_ext_rehash(
        &mut self,
        map_ptr: Value,
        h_ty: Ty,
        k_ty: Ty,
        k_off: u64,
        kv_size: u64,
        kv_align: u64,
        ctrl_off: u64,
        mask_off: u64,
        growth_off: u64,
        items_off: u64,
        new_n: Value,
        alloc_fn: FuncId,
        dealloc_fn: FuncId,
        expr: u32,
    ) -> R<bool> {
        let table_align = kv_align.max(16);
        let (new_ctrl_off, new_alloc_size) = self.emit_ext_table_sizes(new_n, kv_size, table_align);
        let align_v = self.b.iconst(Type::I64, table_align as u128);
        let new_base = self.b.call(alloc_fn, &[new_alloc_size, align_v], &[Type::Ptr])[0];
        let new_ctrl_off_p = self.b.cast(CastOp::Bitcast, Type::Ptr, new_ctrl_off);
        let new_ctrl = self.b.binary(BinaryOp::Iadd, new_base, new_ctrl_off_p);
        let sixteen = self.b.iconst(Type::I64, 16);
        let one = self.b.iconst(Type::I64, 1);
        let zero = self.b.iconst(Type::I64, 0);
        let new_ctrl_bytes = self.b.binary(BinaryOp::Iadd, new_n, sixteen);
        let empty_b = self.b.iconst(Type::I8, 0xff);
        self.b.memset(new_ctrl, empty_b, new_ctrl_bytes);
        let new_mask = self.b.binary(BinaryOp::Isub, new_n, one);
        let old_mask = self.b.load(Type::I64, MemFlags::aligned(8), map_ptr, mask_off as i32);
        let old_ctrl = self.b.load(Type::Ptr, MemFlags::aligned(8), map_ptr, ctrl_off as i32);
        let has_old = self.b.icmp(IntCC::Ne, old_mask, zero);
        let copy_bb = self.b.create_block();
        let hdr = self.b.create_block();
        let body = self.b.create_block();
        let move_bb = self.b.create_block();
        let ins_hdr = self.b.create_block();
        let ins_put = self.b.create_block();
        let step = self.b.create_block();
        let free_bb = self.b.create_block();
        let done_bb = self.b.create_block();
        self.b.brif(has_old, copy_bb, &[], done_bb, &[]);
        self.b.switch_to_block(copy_bb);
        let old_n = self.b.binary(BinaryOp::Iadd, old_mask, one);
        let idx_v = self.b.declare_var(Type::I64);
        self.b.def_var(idx_v, zero);
        self.b.jump(hdr, &[]);
        self.b.switch_to_block(hdr);
        let idx = self.b.use_var(idx_v);
        let more = self.b.icmp(IntCC::Ult, idx, old_n);
        self.b.brif(more, body, &[], free_bb, &[]);
        self.b.switch_to_block(body);
        let idx_p = self.b.cast(CastOp::Bitcast, Type::Ptr, idx);
        let tp = self.b.binary(BinaryOp::Iadd, old_ctrl, idx_p);
        let tag = self.b.load(Type::I8, MemFlags::aligned(1), tp, 0);
        let zero8 = self.b.iconst(Type::I8, 0);
        let is_full = self.b.icmp(IntCC::Sge, tag, zero8);
        self.b.brif(is_full, move_bb, &[], step, &[]);
        self.b.switch_to_block(move_bb);
        let old_bptr = self.emit_ext_bptr(old_ctrl, idx, kv_size);
        let old_kptr = if k_off == 0 {
            old_bptr
        } else {
            let ko = self.b.iconst(Type::Ptr, k_off as u128);
            self.b.binary(BinaryOp::Iadd, old_bptr, ko)
        };
        let k_ref = self.world.tys.reference(k_ty, false);
        let Some(hash) = self.emit_ext_hash_key(h_ty, V::Scalar(old_kptr), k_ref, expr)? else {
            return Ok(false);
        };
        let s57 = self.b.iconst(Type::I64, 57);
        let h2_64 = self.b.binary(BinaryOp::Ushr, hash, s57);
        let h2 = self.b.cast(CastOp::Trunc, Type::I8, h2_64);
        let slot_v = self.b.declare_var(Type::I64);
        let init_slot = self.b.binary(BinaryOp::Band, hash, new_mask);
        self.b.def_var(slot_v, init_slot);
        self.b.jump(ins_hdr, &[]);
        self.b.switch_to_block(ins_hdr);
        let sl = self.b.use_var(slot_v);
        let sl_p = self.b.cast(CastOp::Bitcast, Type::Ptr, sl);
        let ntp = self.b.binary(BinaryOp::Iadd, new_ctrl, sl_p);
        let ntag = self.b.load(Type::I8, MemFlags::aligned(1), ntp, 0);
        let is_free = self.b.icmp(IntCC::Slt, ntag, zero8);
        let ins_next = self.b.create_block();
        self.b.brif(is_free, ins_put, &[], ins_next, &[]);
        self.b.switch_to_block(ins_next);
        let sl1 = self.b.binary(BinaryOp::Iadd, sl, one);
        let sl_w = self.b.binary(BinaryOp::Band, sl1, new_mask);
        self.b.def_var(slot_v, sl_w);
        self.b.jump(ins_hdr, &[]);
        self.b.switch_to_block(ins_put);
        let dst_sl = self.b.use_var(slot_v);
        self.emit_ext_set_ctrl(new_ctrl, new_mask, dst_sl, h2);
        if kv_size > 0 {
            let new_bptr = self.emit_ext_bptr(new_ctrl, dst_sl, kv_size);
            let kvs = self.b.iconst(Type::I64, kv_size as u128);
            self.b.memcpy(new_bptr, old_bptr, kvs);
        }
        self.b.jump(step, &[]);
        self.b.switch_to_block(step);
        let cur_i = self.b.use_var(idx_v);
        let next_i = self.b.binary(BinaryOp::Iadd, cur_i, one);
        self.b.def_var(idx_v, next_i);
        self.b.jump(hdr, &[]);
        self.b.switch_to_block(free_bb);
        let (old_ctrl_off, old_alloc_size) = self.emit_ext_table_sizes(old_n, kv_size, table_align);
        let old_ctrl_off_p = self.b.cast(CastOp::Bitcast, Type::Ptr, old_ctrl_off);
        let old_base = self.b.binary(BinaryOp::Isub, old_ctrl, old_ctrl_off_p);
        self.b.call(dealloc_fn, &[old_base, old_alloc_size, align_v], &[]);
        self.b.jump(done_bb, &[]);
        self.b.switch_to_block(done_bb);
        self.b.store(MemFlags::aligned(8), new_ctrl, map_ptr, ctrl_off as i32);
        self.b.store(MemFlags::aligned(8), new_mask, map_ptr, mask_off as i32);
        let cap = self.emit_ext_cap_from_mask(new_mask);
        let cur_items = self.b.load(Type::I64, MemFlags::aligned(8), map_ptr, items_off as i32);
        let growth = self.b.binary(BinaryOp::Isub, cap, cur_items);
        self.b.store(MemFlags::aligned(8), growth, map_ptr, growth_off as i32);
        Ok(true)
    }

    #[allow(clippy::too_many_arguments)]
    fn emit_ext_probe_find(
        &mut self,
        ctrl: Value,
        mask: Value,
        hash: Value,
        k_ty: Ty,
        k_off: u64,
        kv_size: u64,
        q_val: V,
        q_ty: Ty,
        expr: u32,
    ) -> R<Option<(Value, Value, Value)>> {
        if !self.can_ext_key_eq(k_ty, q_ty, expr) {
            return Ok(None);
        }
        let found_v = self.b.declare_var(Type::I8);
        let idx_v = self.b.declare_var(Type::I64);
        let bptr_v = self.b.declare_var(Type::Ptr);
        let zero8 = self.b.iconst(Type::I8, 0);
        let one8 = self.b.iconst(Type::I8, 1);
        let zero64 = self.b.iconst(Type::I64, 0);
        let one64 = self.b.iconst(Type::I64, 1);
        let sixteen = self.b.iconst(Type::I64, 16);
        let null_p = self.b.iconst(Type::Ptr, 0);
        self.b.def_var(found_v, zero8);
        self.b.def_var(idx_v, zero64);
        self.b.def_var(bptr_v, null_p);
        let s57 = self.b.iconst(Type::I64, 57);
        let h2_64 = self.b.binary(BinaryOp::Ushr, hash, s57);
        let h2 = self.b.cast(CastOp::Trunc, Type::I8, h2_64);
        let empty_tag = self.b.iconst(Type::I8, 0xff);
        let has_tbl = self.b.icmp(IntCC::Ne, mask, zero64);
        let start_bb = self.b.create_block();
        let outer_bb = self.b.create_block();
        let inner_hdr = self.b.create_block();
        let inner_body = self.b.create_block();
        let tag_match = self.b.create_block();
        let chk_empty = self.b.create_block();
        let inner_step = self.b.create_block();
        let after_grp = self.b.create_block();
        let hit_bb = self.b.create_block();
        let done_bb = self.b.create_block();
        self.b.brif(has_tbl, start_bb, &[], done_bb, &[]);
        self.b.switch_to_block(start_bb);
        let pos_v = self.b.declare_var(Type::I64);
        let stride_v = self.b.declare_var(Type::I64);
        let init_pos = self.b.binary(BinaryOp::Band, hash, mask);
        self.b.def_var(pos_v, init_pos);
        self.b.def_var(stride_v, zero64);
        self.b.jump(outer_bb, &[]);
        self.b.switch_to_block(outer_bb);
        let j_v = self.b.declare_var(Type::I64);
        let saw_e = self.b.declare_var(Type::I8);
        self.b.def_var(j_v, zero64);
        self.b.def_var(saw_e, zero8);
        self.b.jump(inner_hdr, &[]);
        self.b.switch_to_block(inner_hdr);
        let j = self.b.use_var(j_v);
        let more_j = self.b.icmp(IntCC::Ult, j, sixteen);
        self.b.brif(more_j, inner_body, &[], after_grp, &[]);
        self.b.switch_to_block(inner_body);
        let pos = self.b.use_var(pos_v);
        let pj = self.b.binary(BinaryOp::Iadd, pos, j);
        let idx = self.b.binary(BinaryOp::Band, pj, mask);
        let idx_p = self.b.cast(CastOp::Bitcast, Type::Ptr, idx);
        let tp = self.b.binary(BinaryOp::Iadd, ctrl, idx_p);
        let tag = self.b.load(Type::I8, MemFlags::aligned(1), tp, 0);
        let is_h2 = self.b.icmp(IntCC::Eq, tag, h2);
        self.b.brif(is_h2, tag_match, &[], chk_empty, &[]);
        self.b.switch_to_block(tag_match);
        let bptr = self.emit_ext_bptr(ctrl, idx, kv_size);
        let k_ptr = if k_off == 0 {
            bptr
        } else {
            let ko = self.b.iconst(Type::Ptr, k_off as u128);
            self.b.binary(BinaryOp::Iadd, bptr, ko)
        };
        let Some(eq_v) = self.emit_ext_key_eq(k_ptr, k_ty, q_val, q_ty, expr)? else {
            return Ok(None);
        };
        self.b.def_var(idx_v, idx);
        self.b.def_var(bptr_v, bptr);
        self.b.brif(eq_v, hit_bb, &[], inner_step, &[]);
        self.b.switch_to_block(chk_empty);
        let is_e = self.b.icmp(IntCC::Eq, tag, empty_tag);
        let cur_e = self.b.use_var(saw_e);
        let next_e = self.b.binary(BinaryOp::Bor, cur_e, is_e);
        self.b.def_var(saw_e, next_e);
        self.b.jump(inner_step, &[]);
        self.b.switch_to_block(inner_step);
        let cj = self.b.use_var(j_v);
        let nj = self.b.binary(BinaryOp::Iadd, cj, one64);
        self.b.def_var(j_v, nj);
        self.b.jump(inner_hdr, &[]);
        self.b.switch_to_block(after_grp);
        let any_e = self.b.use_var(saw_e);
        let next_grp = self.b.create_block();
        self.b.brif(any_e, done_bb, &[], next_grp, &[]);
        self.b.switch_to_block(next_grp);
        let cur_st = self.b.use_var(stride_v);
        let nst = self.b.binary(BinaryOp::Iadd, cur_st, sixteen);
        self.b.def_var(stride_v, nst);
        let cur_p = self.b.use_var(pos_v);
        let np = self.b.binary(BinaryOp::Iadd, cur_p, nst);
        let np_w = self.b.binary(BinaryOp::Band, np, mask);
        self.b.def_var(pos_v, np_w);
        self.b.jump(outer_bb, &[]);
        self.b.switch_to_block(hit_bb);
        self.b.def_var(found_v, one8);
        self.b.jump(done_bb, &[]);
        self.b.switch_to_block(done_bb);
        Ok(Some((self.b.use_var(found_v), self.b.use_var(idx_v), self.b.use_var(bptr_v))))
    }

    fn ext_hasher_map_layout(&mut self, map_ty: Ty) -> R<Option<ExtHasherMapLayout>> {
        if let Some(&cached) = self.ctx.ext_hasher_map_cache.get(&map_ty) {
            return Ok(cached);
        }
        let info = if self.world.tys.kind(map_ty) != K::Adt
            || self.world.tys.args_of(map_ty).len() < 3
            || self.world.path_small(self.world.tys.a(map_ty)) != "std::collections::hash::map::HashMap"
        {
            None
        } else {
            let k_ty = self.world.tys.arg(map_ty, 0);
            let v_ty = self.world.tys.arg(map_ty, 1);
            let s_ty = self.world.tys.arg(map_ty, 2);
            if self.world.tys.kind(s_ty) != K::Adt
                || self.world.tys.args_of(s_ty).is_empty()
                || self.world.path_small(self.world.tys.a(s_ty)) != "core::hash::BuildHasherDefault"
            {
                None
            } else {
                let h_ty = self.world.tys.arg(s_ty, 0);
                let mut res = None;
                if let Some((base_off, hb_map_ty)) = self.field_offset_by_name(map_ty, "base")?
                    && let Some((tbl_rel, raw_tbl_ty)) = self.field_offset_by_name(hb_map_ty, "table")?
                    && let Some((rt_rel, rt_inner_ty)) = self.field_offset_by_name(raw_tbl_ty, "table")?
                    && let Some((ctrl_rel, _)) = self.field_offset_by_name(rt_inner_ty, "ctrl")?
                    && let Some((mask_rel, _)) = self.field_offset_by_name(rt_inner_ty, "bucket_mask")?
                    && let Some((growth_rel, _)) = self.field_offset_by_name(rt_inner_ty, "growth_left")?
                    && let Some((items_rel, _)) = self.field_offset_by_name(rt_inner_ty, "items")?
                    && let Some(&kv_ty) = self.world.tys.args_of(raw_tbl_ty).first()
                    && self.world.tys.kind(kv_ty) == K::Tuple
                    && self.world.tys.args_of(kv_ty).len() == 2
                {
                    let (kv_lay, _) = self.field_layout(kv_ty, NONE)?;
                    let base_rt = base_off + tbl_rel + rt_rel;
                    res = Some(ExtHasherMapLayout {
                        k_ty,
                        v_ty,
                        h_ty,
                        k_off: kv_lay.offsets[0],
                        v_off: kv_lay.offsets[1],
                        kv_size: kv_lay.size,
                        kv_align: kv_lay.align.max(1) as u64,
                        ctrl_off: base_rt + ctrl_rel,
                        mask_off: base_rt + mask_rel,
                        growth_off: base_rt + growth_rel,
                        items_off: base_rt + items_rel,
                    });
                }
                res
            }
        };
        self.ctx.ext_hasher_map_cache.insert(map_ty, info);
        Ok(info)
    }

    fn try_lower_ext_hasher_map_method(&mut self, def: u32, values: &[(V, Ty)], ret_ty: Ty, expr: u32) -> R<Option<V>> {
        if values.len() < 2 || values.len() > 3 || !self.world.ext.def_src.contains_key(&def) {
            return Ok(None);
        }
        let m_kind: u8 = match self.world.name(def) {
            "get" | "get_mut" if values.len() == 2 => 1,
            "contains_key" if values.len() == 2 => 2,
            "reserve" | "reserve_exact" if values.len() == 2 => 3,
            "insert" if values.len() == 3 => 4,
            _ => return Ok(None),
        };
        let recv_ty = self.world.normalize_deep(values[0].1);
        if !self.world.tys.kind(recv_ty).is_ref() {
            return Ok(None);
        }
        let map_ty = self.world.normalize_deep(self.world.tys.inner(recv_ty));
        let Some(info) = self.ext_hasher_map_layout(map_ty)? else {
            return Ok(None);
        };
        let ExtHasherMapLayout {
            k_ty,
            v_ty,
            h_ty,
            k_off,
            v_off,
            kv_size,
            kv_align,
            ctrl_off,
            mask_off,
            growth_off,
            items_off,
        } = info;
        let map_ptr = self.scalar(values[0].0, values[0].1)?;
        let ret_ty = self.world.normalize_deep(ret_ty);
        match m_kind {
            1 | 2 => {
                let Some(hash) = self.emit_ext_hash_key(h_ty, values[1].0, values[1].1, expr)? else {
                    return Ok(None);
                };
                let ctrl = self.b.load(Type::Ptr, MemFlags::aligned(8), map_ptr, ctrl_off as i32);
                let mask = self.b.load(Type::I64, MemFlags::aligned(8), map_ptr, mask_off as i32);
                let Some((found, _, bptr)) =
                    self.emit_ext_probe_find(ctrl, mask, hash, k_ty, k_off, kv_size, values[1].0, values[1].1, expr)?
                else {
                    return Ok(None);
                };
                if m_kind == 2 && ret_ty == Tys::BOOL {
                    return Ok(Some(V::Scalar(found)));
                }
                let Some(opt_def) = self.world.prelude_def("Option", true) else {
                    return Ok(None);
                };
                let Some(some_v) = self.adt_variant_by_name(opt_def, "Some") else {
                    return Ok(None);
                };
                let Some(none_v) = self.adt_variant_by_name(opt_def, "None") else {
                    return Ok(None);
                };
                let dest = self.dest(ret_ty)?;
                let hit_bb = self.b.create_block();
                let miss_bb = self.b.create_block();
                let done_bb = self.b.create_block();
                self.b.brif(found, hit_bb, &[], miss_bb, &[]);
                self.b.switch_to_block(hit_bb);
                let v_ptr = if v_off == 0 {
                    bptr
                } else {
                    let vo = self.b.iconst(Type::Ptr, v_off as u128);
                    self.b.binary(BinaryOp::Iadd, bptr, vo)
                };
                let sv = self.construct(ret_ty, some_v, &[V::Scalar(v_ptr)])?;
                if let Some(d) = dest {
                    self.store(d, sv, ret_ty)?;
                }
                self.b.jump(done_bb, &[]);
                self.b.switch_to_block(miss_bb);
                let nv = self.construct(ret_ty, none_v, &[])?;
                if let Some(d) = dest {
                    self.store(d, nv, ret_ty)?;
                }
                self.b.jump(done_bb, &[]);
                self.b.switch_to_block(done_bb);
                match dest {
                    Some(d) => self.read(d, ret_ty).map(Some),
                    None => Ok(Some(V::Zst)),
                }
            }
            3 if values[1].1 == Tys::USIZE && ret_ty == Tys::UNIT => {
                let Some(alloc_fn) = self.alloc_import("__rust_alloc") else {
                    return Ok(None);
                };
                let Some(dealloc_fn) = self.alloc_import("__rust_dealloc") else {
                    return Ok(None);
                };
                let add_v = self.scalar(values[1].0, Tys::USIZE)?;
                let growth = self.b.load(Type::I64, MemFlags::aligned(8), map_ptr, growth_off as i32);
                let need = self.b.icmp(IntCC::Ugt, add_v, growth);
                let grow_bb = self.b.create_block();
                let loop_bb = self.b.create_block();
                let rehash_bb = self.b.create_block();
                let done_bb = self.b.create_block();
                self.b.brif(need, grow_bb, &[], done_bb, &[]);
                self.b.switch_to_block(grow_bb);
                let items = self.b.load(Type::I64, MemFlags::aligned(8), map_ptr, items_off as i32);
                let req = self.b.binary(BinaryOp::Iadd, items, add_v);
                let eight = self.b.iconst(Type::I64, 8);
                let seven = self.b.iconst(Type::I64, 7);
                let six = self.b.iconst(Type::I64, 6);
                let req8 = self.b.binary(BinaryOp::Imul, req, eight);
                let req8p = self.b.binary(BinaryOp::Iadd, req8, six);
                let target_n = self.b.binary(BinaryOp::Udiv, req8p, seven);
                let n_v = self.b.declare_var(Type::I64);
                let four = self.b.iconst(Type::I64, 4);
                self.b.def_var(n_v, four);
                self.b.jump(loop_bb, &[]);
                self.b.switch_to_block(loop_bb);
                let cur_n = self.b.use_var(n_v);
                let too_small = self.b.icmp(IntCC::Ult, cur_n, target_n);
                let dbl_bb = self.b.create_block();
                self.b.brif(too_small, dbl_bb, &[], rehash_bb, &[]);
                self.b.switch_to_block(dbl_bb);
                let one = self.b.iconst(Type::I64, 1);
                let next_n = self.b.binary(BinaryOp::Ishl, cur_n, one);
                self.b.def_var(n_v, next_n);
                self.b.jump(loop_bb, &[]);
                self.b.switch_to_block(rehash_bb);
                let final_n = self.b.use_var(n_v);
                if !self.emit_ext_rehash(
                    map_ptr, h_ty, k_ty, k_off, kv_size, kv_align, ctrl_off, mask_off, growth_off, items_off, final_n, alloc_fn,
                    dealloc_fn, expr,
                )? {
                    return Ok(None);
                }
                self.b.jump(done_bb, &[]);
                self.b.switch_to_block(done_bb);
                Ok(Some(V::Zst))
            }
            4 if values[1].1 == k_ty && values[2].1 == v_ty => {
                let Some(alloc_fn) = self.alloc_import("__rust_alloc") else {
                    return Ok(None);
                };
                let Some(dealloc_fn) = self.alloc_import("__rust_dealloc") else {
                    return Ok(None);
                };
                let Some(opt_def) = self.world.prelude_def("Option", true) else {
                    return Ok(None);
                };
                let Some(some_v) = self.adt_variant_by_name(opt_def, "Some") else {
                    return Ok(None);
                };
                let Some(none_v) = self.adt_variant_by_name(opt_def, "None") else {
                    return Ok(None);
                };
                let k_lay = self.lay(k_ty)?;
                let k_slot = self.slot(k_lay.size.max(1), k_lay.align)?;
                self.store(Place::Mem(k_slot, None), values[1].0, k_ty)?;
                let k_ref = self.world.tys.reference(k_ty, false);
                let Some(hash) = self.emit_ext_hash_key(h_ty, V::Scalar(k_slot), k_ref, expr)? else {
                    return Ok(None);
                };
                let ctrl0 = self.b.load(Type::Ptr, MemFlags::aligned(8), map_ptr, ctrl_off as i32);
                let mask0 = self.b.load(Type::I64, MemFlags::aligned(8), map_ptr, mask_off as i32);
                let Some((found, _, bptr)) =
                    self.emit_ext_probe_find(ctrl0, mask0, hash, k_ty, k_off, kv_size, V::Scalar(k_slot), k_ref, expr)?
                else {
                    return Ok(None);
                };
                let dest = self.dest(ret_ty)?;
                let hit_bb = self.b.create_block();
                let miss_bb = self.b.create_block();
                let grow_bb = self.b.create_block();
                let ins_bb = self.b.create_block();
                let probe_hdr = self.b.create_block();
                let probe_next = self.b.create_block();
                let put_bb = self.b.create_block();
                let done_bb = self.b.create_block();
                self.b.brif(found, hit_bb, &[], miss_bb, &[]);
                self.b.switch_to_block(hit_bb);
                let v_ptr = if v_off == 0 {
                    bptr
                } else {
                    let vo = self.b.iconst(Type::Ptr, v_off as u128);
                    self.b.binary(BinaryOp::Iadd, bptr, vo)
                };
                let old_v = self.read(Place::Mem(v_ptr, None), v_ty)?;
                self.store(Place::Mem(v_ptr, None), values[2].0, v_ty)?;
                if self.needs_drop(k_ty)? {
                    let pad = self.cleanup_pad()?;
                    self.drop_glue(k_slot, k_ty, pad)?;
                }
                if !self.dead() {
                    let sv = self.construct(ret_ty, some_v, &[old_v])?;
                    if let Some(d) = dest {
                        self.store(d, sv, ret_ty)?;
                    }
                    self.b.jump(done_bb, &[]);
                }
                self.b.switch_to_block(miss_bb);
                let zero = self.b.iconst(Type::I64, 0);
                let one = self.b.iconst(Type::I64, 1);
                let growth = self.b.load(Type::I64, MemFlags::aligned(8), map_ptr, growth_off as i32);
                let need_grow = self.b.icmp(IntCC::Eq, growth, zero);
                self.b.brif(need_grow, grow_bb, &[], ins_bb, &[]);
                self.b.switch_to_block(grow_bb);
                let cur_mask = self.b.load(Type::I64, MemFlags::aligned(8), map_ptr, mask_off as i32);
                let cur_n = self.b.binary(BinaryOp::Iadd, cur_mask, one);
                let dbl = self.b.binary(BinaryOp::Ishl, cur_n, one);
                let four = self.b.iconst(Type::I64, 4);
                let is_z = self.b.icmp(IntCC::Eq, cur_mask, zero);
                let new_n = self.b.select(is_z, four, dbl);
                if !self.emit_ext_rehash(
                    map_ptr, h_ty, k_ty, k_off, kv_size, kv_align, ctrl_off, mask_off, growth_off, items_off, new_n, alloc_fn, dealloc_fn,
                    expr,
                )? {
                    return Ok(None);
                }
                self.b.jump(ins_bb, &[]);
                self.b.switch_to_block(ins_bb);
                let ctrl = self.b.load(Type::Ptr, MemFlags::aligned(8), map_ptr, ctrl_off as i32);
                let mask = self.b.load(Type::I64, MemFlags::aligned(8), map_ptr, mask_off as i32);
                let s57 = self.b.iconst(Type::I64, 57);
                let h2_64 = self.b.binary(BinaryOp::Ushr, hash, s57);
                let h2 = self.b.cast(CastOp::Trunc, Type::I8, h2_64);
                let zero8 = self.b.iconst(Type::I8, 0);
                let empty_tag = self.b.iconst(Type::I8, 0xff);
                let sl_v = self.b.declare_var(Type::I64);
                let init_sl = self.b.binary(BinaryOp::Band, hash, mask);
                self.b.def_var(sl_v, init_sl);
                self.b.jump(probe_hdr, &[]);
                self.b.switch_to_block(probe_hdr);
                let sl = self.b.use_var(sl_v);
                let sl_p = self.b.cast(CastOp::Bitcast, Type::Ptr, sl);
                let tp = self.b.binary(BinaryOp::Iadd, ctrl, sl_p);
                let tag = self.b.load(Type::I8, MemFlags::aligned(1), tp, 0);
                let is_free = self.b.icmp(IntCC::Slt, tag, zero8);
                self.b.brif(is_free, put_bb, &[], probe_next, &[]);
                self.b.switch_to_block(probe_next);
                let sl1 = self.b.binary(BinaryOp::Iadd, sl, one);
                let sl_w = self.b.binary(BinaryOp::Band, sl1, mask);
                self.b.def_var(sl_v, sl_w);
                self.b.jump(probe_hdr, &[]);
                self.b.switch_to_block(put_bb);
                let dst_sl = self.b.use_var(sl_v);
                let dst_p = self.b.cast(CastOp::Bitcast, Type::Ptr, dst_sl);
                let dst_tp = self.b.binary(BinaryOp::Iadd, ctrl, dst_p);
                let old_tag = self.b.load(Type::I8, MemFlags::aligned(1), dst_tp, 0);
                let was_empty = self.b.icmp(IntCC::Eq, old_tag, empty_tag);
                let dec = self.b.cast(CastOp::Zext, Type::I64, was_empty);
                let cur_g = self.b.load(Type::I64, MemFlags::aligned(8), map_ptr, growth_off as i32);
                let next_g = self.b.binary(BinaryOp::Isub, cur_g, dec);
                self.b.store(MemFlags::aligned(8), next_g, map_ptr, growth_off as i32);
                let cur_it = self.b.load(Type::I64, MemFlags::aligned(8), map_ptr, items_off as i32);
                let next_it = self.b.binary(BinaryOp::Iadd, cur_it, one);
                self.b.store(MemFlags::aligned(8), next_it, map_ptr, items_off as i32);
                self.emit_ext_set_ctrl(ctrl, mask, dst_sl, h2);
                let nbptr = self.emit_ext_bptr(ctrl, dst_sl, kv_size);
                let nkptr = if k_off == 0 {
                    nbptr
                } else {
                    let ko = self.b.iconst(Type::Ptr, k_off as u128);
                    self.b.binary(BinaryOp::Iadd, nbptr, ko)
                };
                let nvptr = if v_off == 0 {
                    nbptr
                } else {
                    let vo = self.b.iconst(Type::Ptr, v_off as u128);
                    self.b.binary(BinaryOp::Iadd, nbptr, vo)
                };
                if k_lay.size > 0 {
                    let ks = self.b.iconst(Type::I64, k_lay.size as u128);
                    self.b.memcpy(nkptr, k_slot, ks);
                }
                self.store(Place::Mem(nvptr, None), values[2].0, v_ty)?;
                let nv = self.construct(ret_ty, none_v, &[])?;
                if let Some(d) = dest {
                    self.store(d, nv, ret_ty)?;
                }
                self.b.jump(done_bb, &[]);
                self.b.switch_to_block(done_bb);
                match dest {
                    Some(d) => self.read(d, ret_ty).map(Some),
                    None => Ok(Some(V::Zst)),
                }
            }
            _ => Ok(None),
        }
    }

    fn try_num_intrinsic(&mut self, def: u32, values: &[(V, Ty)], ret_ty: Ty) -> R<Option<V>> {
        if values.len() > 2 {
            return Ok(None);
        }
        let name_str = self.world.name(def);
        if !matches!(
            name_str,
            "spin_loop"
                | "from"
                | "to_bits"
                | "wrapping_neg"
                | "is_power_of_two"
                | "trailing_zeros"
                | "leading_zeros"
                | "trailing_ones"
                | "leading_ones"
                | "count_ones"
                | "swap_bytes"
                | "from_le"
                | "to_le"
                | "from_ne"
                | "to_ne"
                | "from_be"
                | "to_be"
                | "wrapping_shl"
                | "wrapping_shr"
                | "wrapping_add"
                | "wrapping_sub"
                | "wrapping_mul"
                | "saturating_add"
                | "saturating_sub"
                | "min"
                | "max"
        ) {
            return Ok(None);
        }
        let Some(&(rec_id, _)) = self.world.ext.def_src.get(&def) else {
            return Ok(None);
        };
        if self.world.ext.recs[rec_id as usize].krate() != "core" {
            return Ok(None);
        }
        let name = self.world.name(def).to_string();
        {
            {
                if values.is_empty() && name == "spin_loop" && ret_ty == Tys::UNIT {
                    return Ok(Some(V::Zst));
                }
                if values.len() == 1 {
                    let rk = self.world.tys.kind(values[0].1);
                    let dk = self.world.tys.kind(ret_ty);
                    match name.as_str() {
                        "from" if (rk.is_int() || rk == K::Bool) && dk.is_int() => {
                            let a = self.scalar(values[0].0, values[0].1)?;
                            let dst_ir = match dk {
                                K::I8 | K::U8 => Type::I8,
                                K::I16 | K::U16 => Type::I16,
                                K::I32 | K::U32 => Type::I32,
                                K::I128 | K::U128 => Type::I128,
                                _ => Type::I64,
                            };
                            let src_ir = self.b.body.value_type(a);
                            if src_ir == dst_ir {
                                return Ok(Some(V::Scalar(a)));
                            }
                            if src_ir.bytes() < dst_ir.bytes() {
                                let op = if rk.is_signed() { CastOp::Sext } else { CastOp::Zext };
                                return Ok(Some(V::Scalar(self.b.cast(op, dst_ir, a))));
                            }
                        }
                        "to_bits"
                            if (rk == K::F32 || (rk.is_ref() && self.world.tys.kind(self.world.tys.inner(values[0].1)) == K::F32))
                                && dk == K::U32 =>
                        {
                            let a = if rk.is_ref() {
                                let p = self.scalar(values[0].0, values[0].1)?;
                                self.b.load(Type::F32, MemFlags::aligned(4), p, 0)
                            } else {
                                self.scalar(values[0].0, values[0].1)?
                            };
                            return Ok(Some(V::Scalar(self.b.cast(CastOp::Bitcast, Type::I32, a))));
                        }
                        "to_bits"
                            if (rk == K::F64 || (rk.is_ref() && self.world.tys.kind(self.world.tys.inner(values[0].1)) == K::F64))
                                && dk == K::U64 =>
                        {
                            let a = if rk.is_ref() {
                                let p = self.scalar(values[0].0, values[0].1)?;
                                self.b.load(Type::F64, MemFlags::aligned(8), p, 0)
                            } else {
                                self.scalar(values[0].0, values[0].1)?
                            };
                            return Ok(Some(V::Scalar(self.b.cast(CastOp::Bitcast, Type::I64, a))));
                        }
                        "wrapping_neg" if rk.is_int() && dk == rk => {
                            let a = self.scalar(values[0].0, values[0].1)?;
                            let ir = self.b.body.value_type(a);
                            let zero = self.b.iconst(ir, 0);
                            return Ok(Some(V::Scalar(self.b.binary(BinaryOp::Isub, zero, a))));
                        }
                        "is_power_of_two" if rk.is_int() && !rk.is_signed() && dk == K::Bool => {
                            let a = self.scalar(values[0].0, values[0].1)?;
                            let ir = self.b.body.value_type(a);
                            let zero = self.b.iconst(ir, 0);
                            let one = self.b.iconst(ir, 1);
                            let nz = self.b.icmp(IntCC::Ne, a, zero);
                            let am1 = self.b.binary(BinaryOp::Isub, a, one);
                            let masked = self.b.binary(BinaryOp::Band, a, am1);
                            let is_z = self.b.icmp(IntCC::Eq, masked, zero);
                            return Ok(Some(V::Scalar(self.b.binary(BinaryOp::Band, nz, is_z))));
                        }
                        "trailing_zeros" | "leading_zeros" | "trailing_ones" | "leading_ones" | "count_ones"
                            if rk.is_int() && dk == K::U32 =>
                        {
                            let mut a = self.scalar(values[0].0, values[0].1)?;
                            let ir = self.b.body.value_type(a);
                            if matches!(name.as_str(), "trailing_ones" | "leading_ones") {
                                let all_ones = self.b.iconst(ir, u128::MAX);
                                a = self.b.binary(BinaryOp::Bxor, a, all_ones);
                            }
                            if matches!(ir, Type::I8 | Type::I16 | Type::I32 | Type::I64) {
                                let uop = match name.as_str() {
                                    "trailing_zeros" | "trailing_ones" => UnaryOp::Ctz,
                                    "leading_zeros" | "leading_ones" => UnaryOp::Clz,
                                    _ => UnaryOp::Popcnt,
                                };
                                let raw = self.b.unary(uop, a);
                                let res = match ir {
                                    Type::I8 | Type::I16 => self.b.cast(CastOp::Zext, Type::I32, raw),
                                    Type::I32 => raw,
                                    _ => self.b.cast(CastOp::Trunc, Type::I32, raw),
                                };
                                return Ok(Some(V::Scalar(res)));
                            }
                            if ir == Type::I128 {
                                let lo = self.b.cast(CastOp::Trunc, Type::I64, a);
                                let s64 = self.b.iconst(Type::I128, 64);
                                let hi128 = self.b.binary(BinaryOp::Ushr, a, s64);
                                let hi = self.b.cast(CastOp::Trunc, Type::I64, hi128);
                                let z64 = self.b.iconst(Type::I64, 0);
                                let c64 = self.b.iconst(Type::I32, 64);
                                let res = match name.as_str() {
                                    "trailing_zeros" | "trailing_ones" => {
                                        let lo_z = self.b.icmp(IntCC::Eq, lo, z64);
                                        let lo_u = self.b.unary(UnaryOp::Ctz, lo);
                                        let hi_u = self.b.unary(UnaryOp::Ctz, hi);
                                        let lo_c = self.b.cast(CastOp::Trunc, Type::I32, lo_u);
                                        let hi_c = self.b.cast(CastOp::Trunc, Type::I32, hi_u);
                                        let hi_p = self.b.binary(BinaryOp::Iadd, hi_c, c64);
                                        self.b.select(lo_z, hi_p, lo_c)
                                    }
                                    "leading_zeros" | "leading_ones" => {
                                        let hi_z = self.b.icmp(IntCC::Eq, hi, z64);
                                        let hi_u = self.b.unary(UnaryOp::Clz, hi);
                                        let lo_u = self.b.unary(UnaryOp::Clz, lo);
                                        let hi_c = self.b.cast(CastOp::Trunc, Type::I32, hi_u);
                                        let lo_c = self.b.cast(CastOp::Trunc, Type::I32, lo_u);
                                        let lo_p = self.b.binary(BinaryOp::Iadd, lo_c, c64);
                                        self.b.select(hi_z, lo_p, hi_c)
                                    }
                                    _ => {
                                        let lo_u = self.b.unary(UnaryOp::Popcnt, lo);
                                        let hi_u = self.b.unary(UnaryOp::Popcnt, hi);
                                        let lo_p = self.b.cast(CastOp::Trunc, Type::I32, lo_u);
                                        let hi_p = self.b.cast(CastOp::Trunc, Type::I32, hi_u);
                                        self.b.binary(BinaryOp::Iadd, lo_p, hi_p)
                                    }
                                };
                                return Ok(Some(V::Scalar(res)));
                            }
                        }
                        "swap_bytes" if rk.is_int() && dk == rk => {
                            let a = self.scalar(values[0].0, values[0].1)?;
                            let ir = self.b.body.value_type(a);
                            if ir == Type::I8 {
                                return Ok(Some(V::Scalar(a)));
                            }
                            if matches!(ir, Type::I16 | Type::I32 | Type::I64) {
                                return Ok(Some(V::Scalar(self.b.unary(UnaryOp::Bswap, a))));
                            }
                        }
                        "from_le" | "to_le" | "from_ne" | "to_ne" if rk.is_int() && dk == rk => {
                            return Ok(Some(values[0].0));
                        }
                        "from_be" | "to_be" if rk.is_int() && dk == rk => {
                            let a = self.scalar(values[0].0, values[0].1)?;
                            let ir = self.b.body.value_type(a);
                            if ir == Type::I8 {
                                return Ok(Some(V::Scalar(a)));
                            }
                            if matches!(ir, Type::I16 | Type::I32 | Type::I64) {
                                return Ok(Some(V::Scalar(self.b.unary(UnaryOp::Bswap, a))));
                            }
                        }
                        _ => {}
                    }
                }
                if values.len() == 2 && matches!(name.as_str(), "wrapping_shl" | "wrapping_shr") {
                    let rk = self.world.tys.kind(values[0].1);
                    let dk = self.world.tys.kind(ret_ty);
                    let sk = self.world.tys.kind(values[1].1);
                    if rk.is_int() && dk == rk && sk == K::U32 {
                        let a = self.scalar(values[0].0, values[0].1)?;
                        let s = self.scalar(values[1].0, values[1].1)?;
                        let ir = self.b.body.value_type(a);
                        let bits = (ir.bytes() * 8) as u128;
                        let mask = self.b.iconst(Type::I32, bits - 1);
                        let sm = self.b.binary(BinaryOp::Band, s, mask);
                        let shift = match ir {
                            Type::I8 | Type::I16 => self.b.cast(CastOp::Trunc, ir, sm),
                            Type::I32 => sm,
                            _ => self.b.cast(CastOp::Zext, ir, sm),
                        };
                        let bop = if name == "wrapping_shl" {
                            BinaryOp::Ishl
                        } else if rk.is_signed() {
                            BinaryOp::Sshr
                        } else {
                            BinaryOp::Ushr
                        };
                        return Ok(Some(V::Scalar(self.b.binary(bop, a, shift))));
                    }
                }
            }
        }
        let op_kind = match name.as_str() {
            "wrapping_add" => 0u8,
            "wrapping_sub" => 1u8,
            "wrapping_mul" => 2u8,
            "saturating_add" => 3u8,
            "saturating_sub" => 4u8,
            "min" => 5u8,
            "max" => 6u8,
            _ => return Ok(None),
        };
        if values.len() != 2 {
            return Ok(None);
        }
        let kind = self.world.tys.kind(ret_ty);
        if !kind.is_int() || self.world.tys.kind(values[0].1) != kind || self.world.tys.kind(values[1].1) != kind {
            return Ok(None);
        }
        if !self.world.ext.def_src.contains_key(&def) {
            return Ok(None);
        }
        let &(rec_id, _) = self.world.ext.def_src.get(&def).expect("ext");
        if self.world.ext.recs[rec_id as usize].krate() != "core" {
            return Ok(None);
        }
        let a = self.scalar(values[0].0, values[0].1)?;
        let b = self.scalar(values[1].0, values[1].1)?;
        let ir = self.b.body.value_type(a);
        let signed = kind.is_signed();
        let res = match op_kind {
            0 => self.b.binary(BinaryOp::Iadd, a, b),
            1 => self.b.binary(BinaryOp::Isub, a, b),
            2 => self.b.binary(BinaryOp::Imul, a, b),
            3 | 4 => {
                let ov = match (op_kind, signed) {
                    (3, false) => OverflowOp::Uadd,
                    (3, true) => OverflowOp::Sadd,
                    (4, false) => OverflowOp::Usub,
                    _ => OverflowOp::Ssub,
                };
                let (val, flag) = self.b.overflow(ov, a, b);
                let sat = if !signed {
                    if op_kind == 3 {
                        self.b.iconst(ir, ir.mask())
                    } else {
                        self.b.iconst(ir, 0)
                    }
                } else {
                    let zero = self.b.iconst(ir, 0);
                    let sign_bit = self.b.iconst(ir, 1u128 << (ir.bits() - 1));
                    let max_val = self.b.iconst(ir, (1u128 << (ir.bits() - 1)) - 1);
                    let neg = self.b.icmp(IntCC::Slt, val, zero);
                    let sat_v = self.b.declare_var(ir);
                    let b_neg = self.b.create_block();
                    let b_pos = self.b.create_block();
                    let b_join = self.b.create_block();
                    self.b.brif(neg, b_neg, &[], b_pos, &[]);
                    self.b.switch_to_block(b_neg);
                    self.b.def_var(sat_v, max_val);
                    self.b.jump(b_join, &[]);
                    self.b.switch_to_block(b_pos);
                    self.b.def_var(sat_v, sign_bit);
                    self.b.jump(b_join, &[]);
                    self.b.switch_to_block(b_join);
                    self.b.use_var(sat_v)
                };
                let out_v = self.b.declare_var(ir);
                let b_ov = self.b.create_block();
                let b_ok = self.b.create_block();
                let b_done = self.b.create_block();
                self.b.brif(flag, b_ov, &[], b_ok, &[]);
                self.b.switch_to_block(b_ov);
                self.b.def_var(out_v, sat);
                self.b.jump(b_done, &[]);
                self.b.switch_to_block(b_ok);
                self.b.def_var(out_v, val);
                self.b.jump(b_done, &[]);
                self.b.switch_to_block(b_done);
                self.b.use_var(out_v)
            }
            5 | 6 => {
                let cc = match (op_kind, signed) {
                    (5, false) => IntCC::Ult,
                    (5, true) => IntCC::Slt,
                    (6, false) => IntCC::Ugt,
                    _ => IntCC::Sgt,
                };
                let cond = self.b.icmp(cc, a, b);
                self.b.select(cond, a, b)
            }
            _ => return Ok(None),
        };
        Ok(Some(V::Scalar(res)))
    }

    fn try_option_result_intrinsic(&mut self, def: u32, values: &[(V, Ty)], expr: u32) -> R<Option<V>> {
        if values.len() != 1 || !self.world.ext.def_src.contains_key(&def) {
            return Ok(None);
        }
        let (is_option, want_first) = match self.world.name(def) {
            "is_some" => (true, true),
            "is_none" => (true, false),
            "is_ok" => (false, true),
            "is_err" => (false, false),
            _ => return Ok(None),
        };
        let recv_ty = values[0].1;
        if !self.world.tys.kind(recv_ty).is_ref() {
            return Ok(None);
        }
        let adt_ty = self.world.tys.inner(recv_ty);
        if self.world.tys.kind(adt_ty) != K::Adt {
            return Ok(None);
        }
        let adt_def = self.world.tys.a(adt_ty);
        let expected_adt = self.world.prelude_def(if is_option { "Option" } else { "Result" }, true);
        if expected_adt != Some(adt_def) {
            return Ok(None);
        }
        let variant_name = match (is_option, want_first) {
            (true, true) => "Some",
            (true, false) => "None",
            (false, true) => "Ok",
            (false, false) => "Err",
        };
        let Some(variant) = self.world.prelude_def(variant_name, false) else {
            return Ok(None);
        };
        let addr = self.scalar(values[0].0, recv_ty)?;
        let Some(test) = self.variant_test(Place::Mem(addr, None), adt_ty, variant)? else {
            return unsupported("Option/Result layout without a tag", expr);
        };
        Ok(Some(V::Scalar(test)))
    }

    fn vec_field_offsets(&mut self, ty: Ty) -> R<Option<(u64, u64, u64, Ty)>> {
        let mut cur = ty;
        let mut base = 0u64;
        if self.world.tys.kind(cur) != K::Adt {
            return Ok(None);
        }
        for _ in 0..6 {
            if self.world.tys.kind(cur) != K::Adt {
                return Ok(None);
            }
            let adt = self.world.tys.a(cur);
            if self.world.prelude_def("Vec", true) == Some(adt) {
                break;
            }
            let apath = self.world.path_small(adt);
            let fname = if self.world.prelude_def("String", true) == Some(adt) {
                "vec"
            } else if matches!(
                apath.as_str(),
                "std::path::PathBuf"
                    | "std::ffi::os_str::OsString"
                    | "std::sys::os_str::bytes::Buf"
                    | "std::sys::os_str::wtf8::Buf"
                    | "std::sys_common::wtf8::Wtf8Buf"
            ) {
                "inner"
            } else if apath == "alloc::wtf8::Wtf8Buf" {
                "bytes"
            } else {
                break;
            };
            self.world.load_adt(adt);
            let (lay, ftys) = self.field_layout(cur, NONE)?;
            let fields = self.world.def_fields[adt as usize].clone();
            let idx = if let Some(i) = fields.iter().position(|f| self.world.syms.str(f.name) == fname) {
                i
            } else if ftys.len() == 1 {
                0
            } else {
                return Ok(None);
            };
            base += lay.offsets[idx];
            cur = ftys[idx];
        }
        if self.world.tys.kind(cur) != K::Adt {
            return Ok(None);
        }
        let vec_def = self.world.tys.a(cur);
        if self.world.prelude_def("Vec", true) != Some(vec_def) {
            return Ok(None);
        }
        let vec_args = self.world.tys.args_of(cur);
        let Some(&elem_ty) = vec_args.first() else {
            return Ok(None);
        };
        self.world.load_adt(vec_def);
        let (vlay, vftys) = self.field_layout(cur, NONE)?;
        if vlay.size != 24 {
            return Ok(None);
        }
        let vfields = self.world.def_fields[vec_def as usize].clone();
        let Some(len_idx) = vfields.iter().position(|f| self.world.syms.str(f.name) == "len") else {
            return Ok(None);
        };
        let Some(buf_idx) = vfields.iter().position(|f| self.world.syms.str(f.name) == "buf") else {
            return Ok(None);
        };
        let len_off = base + vlay.offsets[len_idx];
        let mut buf_ty = vftys[buf_idx];
        let mut buf_off = base + vlay.offsets[buf_idx];
        let mut ptr_off = None;
        let mut cap_off = None;
        for _ in 0..4 {
            if self.world.tys.kind(buf_ty) != K::Adt {
                break;
            }
            let bdef = self.world.tys.a(buf_ty);
            self.world.load_adt(bdef);
            let (blay, bftys) = self.field_layout(buf_ty, NONE)?;
            let bfields = self.world.def_fields[bdef as usize].clone();
            if let Some(inner_idx) = bfields.iter().position(|f| self.world.syms.str(f.name) == "inner") {
                buf_off += blay.offsets[inner_idx];
                buf_ty = bftys[inner_idx];
                continue;
            }
            if let Some(p_idx) = bfields.iter().position(|f| self.world.syms.str(f.name) == "ptr") {
                ptr_off = Some(buf_off + blay.offsets[p_idx]);
            }
            if let Some(c_idx) = bfields.iter().position(|f| self.world.syms.str(f.name) == "cap") {
                cap_off = Some(buf_off + blay.offsets[c_idx]);
            }
            break;
        }
        let (Some(ptr_off), Some(cap_off)) = (ptr_off, cap_off) else {
            return Ok(None);
        };
        if ptr_off + 8 > base + vlay.size || cap_off + 8 > base + vlay.size || len_off + 8 > base + vlay.size {
            return Ok(None);
        }
        Ok(Some((ptr_off, cap_off, len_off, elem_ty)))
    }

    #[allow(clippy::type_complexity)]
    pub(super) fn vec_deque_field_offsets(&mut self, ty: Ty) -> R<Option<(u64, u64, u64, u64, Ty)>> {
        if self.world.tys.kind(ty) != K::Adt {
            return Ok(None);
        }
        let adt = self.world.tys.a(ty);
        if self.world.path_small(adt) != "alloc::collections::vec_deque::VecDeque" {
            return Ok(None);
        }
        let Some(&elem_ty) = self.world.tys.args_of(ty).first() else {
            return Ok(None);
        };
        self.world.load_adt(adt);
        let (vlay, vftys) = self.field_layout(ty, NONE)?;
        if vlay.size != 32 {
            return Ok(None);
        }
        let vfields = self.world.def_fields[adt as usize].clone();
        let Some(head_idx) = vfields.iter().position(|f| self.world.syms.str(f.name) == "head") else {
            return Ok(None);
        };
        let Some(len_idx) = vfields.iter().position(|f| self.world.syms.str(f.name) == "len") else {
            return Ok(None);
        };
        let Some(buf_idx) = vfields.iter().position(|f| self.world.syms.str(f.name) == "buf") else {
            return Ok(None);
        };
        let head_off = vlay.offsets[head_idx];
        let len_off = vlay.offsets[len_idx];
        let mut buf_ty = vftys[buf_idx];
        let mut buf_off = vlay.offsets[buf_idx];
        let mut ptr_off = None;
        let mut cap_off = None;
        for _ in 0..4 {
            if self.world.tys.kind(buf_ty) != K::Adt {
                break;
            }
            let bdef = self.world.tys.a(buf_ty);
            self.world.load_adt(bdef);
            let (blay, bftys) = self.field_layout(buf_ty, NONE)?;
            let bfields = self.world.def_fields[bdef as usize].clone();
            if let Some(inner_idx) = bfields.iter().position(|f| self.world.syms.str(f.name) == "inner") {
                buf_off += blay.offsets[inner_idx];
                buf_ty = bftys[inner_idx];
                continue;
            }
            if let Some(p_idx) = bfields.iter().position(|f| self.world.syms.str(f.name) == "ptr") {
                ptr_off = Some(buf_off + blay.offsets[p_idx]);
            }
            if let Some(c_idx) = bfields.iter().position(|f| self.world.syms.str(f.name) == "cap") {
                cap_off = Some(buf_off + blay.offsets[c_idx]);
            }
            break;
        }
        let (Some(ptr_off), Some(cap_off)) = (ptr_off, cap_off) else {
            return Ok(None);
        };
        if head_off + 8 > vlay.size || len_off + 8 > vlay.size || ptr_off + 8 > vlay.size || cap_off + 8 > vlay.size {
            return Ok(None);
        }
        Ok(Some((head_off, len_off, ptr_off, cap_off, elem_ty)))
    }

    fn try_inline_deref(&mut self, addr: Value, cur_ty: Ty, target: Ty) -> R<Option<V>> {
        let target_kind = self.world.tys.kind(target);
        if self.world.tys.kind(cur_ty).is_ref() && self.world.tys.inner(cur_ty) == target {
            if matches!(target_kind, K::Slice | K::Str | K::Dyn) {
                let ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, 0);
                let meta = self.b.load(Type::I64, MemFlags::aligned(8), addr, 8);
                return Ok(Some(V::Pair(ptr, meta)));
            }
            let ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, 0);
            return Ok(Some(V::Scalar(ptr)));
        }
        if matches!(target_kind, K::Slice | K::Str)
            && let Some((ptr_off, _, len_off, _)) = self.vec_field_offsets(cur_ty)?
        {
            let ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, ptr_off as i32);
            let len = self.b.load(Type::I64, MemFlags::aligned(8), addr, len_off as i32);
            return Ok(Some(V::Pair(ptr, len)));
        }
        if self.world.tys.kind(cur_ty) == K::Adt && self.world.prelude_def("Box", true) == Some(self.world.tys.a(cur_ty)) {
            let lay = self.lay(cur_ty)?;
            if matches!(lay.repr, Repr::Scalar(_)) {
                let ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, 0);
                return Ok(Some(V::Scalar(ptr)));
            }
            if let Repr::Pair(a, b) = lay.repr {
                let ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, 0);
                let off = second_offset(a, b) as i32;
                let meta = self
                    .b
                    .load(ir_scalar(b), MemFlags::aligned(b.prim.bytes().min(lay.align)), addr, off);
                return Ok(Some(V::Pair(ptr, meta)));
            }
            if matches!(target_kind, K::Slice | K::Str | K::Dyn) && lay.size == 16 {
                let ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, 0);
                let meta_ir = if target_kind == K::Dyn { Type::Ptr } else { Type::I64 };
                let meta = self.b.load(meta_ir, MemFlags::aligned(8), addr, 8);
                return Ok(Some(V::Pair(ptr, meta)));
            }
        }
        if self.world.tys.kind(cur_ty) == K::Adt
            && self.world.name(self.world.tys.a(cur_ty)) == "ManuallyDrop"
            && self.world.path_small(self.world.tys.a(cur_ty)) == "core::mem::manually_drop::ManuallyDrop"
        {
            return Ok(Some(V::Scalar(addr)));
        }
        if self.world.tys.kind(cur_ty) == K::Adt
            && self.world.path_small(self.world.tys.a(cur_ty)).ends_with("::Pin")
            && let Some(&inner_ptr) = self.world.tys.args_of(cur_ty).first()
        {
            let inner_ptr = self.world.normalize_deep(inner_ptr);
            if let Some(v) = self.try_inline_deref(addr, inner_ptr, target)? {
                return Ok(Some(v));
            }
        }
        if let Some((v_off, _, _, _)) = self.ref_guard_offsets(cur_ty)? {
            let v_addr = if v_off == 0 {
                addr
            } else {
                let off_p = self.b.iconst(Type::Ptr, v_off as u128);
                self.b.binary(BinaryOp::Iadd, addr, off_p)
            };
            if matches!(target_kind, K::Slice | K::Str | K::Dyn) {
                let ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), v_addr, 0);
                let meta = self.b.load(Type::I64, MemFlags::aligned(8), v_addr, 8);
                return Ok(Some(V::Pair(ptr, meta)));
            }
            let ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), v_addr, 0);
            return Ok(Some(V::Scalar(ptr)));
        }
        if matches!(target_kind, K::Slice | K::Str)
            && self.world.tys.kind(cur_ty) == K::Adt
            && self.world.name(self.world.tys.a(cur_ty)) == "Cow"
            && self.world.path_small(self.world.tys.a(cur_ty)) == "alloc::borrow::Cow"
        {
            let cow_ref_ty = self.world.tys.reference(cur_ty, false);
            if let Some((ptr, len, _)) = self.extract_slice_pair(V::Scalar(addr), cow_ref_ty, cur_ty)? {
                return Ok(Some(V::Pair(ptr, len)));
            }
        }
        if let Some(v) = self.try_inline_sync_guard_deref(addr, cur_ty, target)? {
            return Ok(Some(v));
        }
        Ok(None)
    }

    fn try_vec_or_string_ctor(&mut self, def: u32, values: &[(V, Ty)], ret_ty: Ty, _expr: u32) -> R<Option<V>> {
        if !self.world.ext.def_src.contains_key(&def) {
            return Ok(None);
        }
        let is_new = match self.world.name(def) {
            "new" if values.is_empty() => true,
            "with_capacity" if values.len() == 1 && values[0].1 == Tys::USIZE => false,
            _ => return Ok(None),
        };
        if is_new {
            let Some((ptr_off, cap_off, len_off, elem_ty)) = self.vec_field_offsets(ret_ty)? else {
                return Ok(None);
            };
            let elem_lay = self.lay(elem_ty)?;
            let lay = self.lay(ret_ty)?;
            let slot = self.slot(lay.size, lay.align)?;
            let dangling = self.b.iconst(Type::Ptr, elem_lay.align.max(1) as u128);
            let zero = self.b.iconst(Type::I64, 0);
            self.b.store(MemFlags::aligned(8), dangling, slot, ptr_off as i32);
            self.b.store(MemFlags::aligned(8), zero, slot, cap_off as i32);
            self.b.store(MemFlags::aligned(8), zero, slot, len_off as i32);
            return self.canonical_owned(slot, ret_ty).map(Some);
        }
        if !is_new {
            let Some((ptr_off, cap_off, len_off, elem_ty)) = self.vec_field_offsets(ret_ty)? else {
                return Ok(None);
            };
            let elem_lay = self.lay(elem_ty)?;
            if elem_lay.size == 0 || (self.alloc_import("__rust_alloc").is_some() && self.alloc_import("__rust_realloc").is_some()) {
                let lay = self.lay(ret_ty)?;
                let slot = self.slot(lay.size, lay.align)?;
                let dangling = self.b.iconst(Type::Ptr, elem_lay.align.max(1) as u128);
                let zero = self.b.iconst(Type::I64, 0);
                self.b.store(MemFlags::aligned(8), dangling, slot, ptr_off as i32);
                self.b.store(MemFlags::aligned(8), zero, slot, cap_off as i32);
                self.b.store(MemFlags::aligned(8), zero, slot, len_off as i32);
                let cap_val = self.scalar(values[0].0, Tys::USIZE)?;
                if self.emit_vec_grow(slot, ptr_off, cap_off, len_off, elem_ty, cap_val)? {
                    return self.canonical_owned(slot, ret_ty).map(Some);
                }
            }
        }
        Ok(None)
    }

    fn try_vec_or_string_method(&mut self, def: u32, values: &[(V, Ty)], ret_ty: Ty) -> R<Option<V>> {
        if values.len() != 1 || !self.world.ext.def_src.contains_key(&def) {
            return Ok(None);
        }
        let mkind = match self.world.name(def) {
            "len" if ret_ty == Tys::USIZE => 0u8,
            "capacity" if ret_ty == Tys::USIZE => 1u8,
            "is_empty" if ret_ty == Tys::BOOL => 2u8,
            "clear" if ret_ty == Tys::UNIT => 3u8,
            "as_ptr" | "as_mut_ptr" if self.world.tys.kind(ret_ty).is_ptr() => 4u8,
            "as_slice" | "as_mut_slice" | "as_str" | "as_bytes" | "deref" | "deref_mut" if self.world.tys.kind(ret_ty).is_ref() => 5u8,
            _ => return Ok(None),
        };
        let recv_ty = values[0].1;
        if !self.world.tys.kind(recv_ty).is_ref() {
            return Ok(None);
        }
        let inner_ty = self.world.tys.inner(recv_ty);
        let Some((ptr_off, cap_off, len_off, elem_ty)) = self.vec_field_offsets(inner_ty)? else {
            return Ok(None);
        };
        let addr = self.scalar(values[0].0, recv_ty)?;
        match mkind {
            0 => {
                let len = self.b.load(Type::I64, MemFlags::aligned(8), addr, len_off as i32);
                Ok(Some(V::Scalar(len)))
            }
            1 => {
                let cap = self.b.load(Type::I64, MemFlags::aligned(8), addr, cap_off as i32);
                Ok(Some(V::Scalar(cap)))
            }
            2 => {
                let len = self.b.load(Type::I64, MemFlags::aligned(8), addr, len_off as i32);
                let zero = self.b.iconst(Type::I64, 0);
                Ok(Some(V::Scalar(self.b.icmp(IntCC::Eq, len, zero))))
            }
            3 if !self.needs_drop(elem_ty)? => {
                let zero = self.b.iconst(Type::I64, 0);
                self.b.store(MemFlags::aligned(8), zero, addr, len_off as i32);
                Ok(Some(V::Zst))
            }
            4 => {
                let ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, ptr_off as i32);
                Ok(Some(V::Scalar(ptr)))
            }
            5 => {
                let ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, ptr_off as i32);
                let len = self.b.load(Type::I64, MemFlags::aligned(8), addr, len_off as i32);
                Ok(Some(V::Pair(ptr, len)))
            }
            _ => Ok(None),
        }
    }

    fn abi_for(&mut self, def: u32, args: Ty, node: u32) -> R<std::sync::Arc<FnAbi>> {
        let orig_def = def;
        let orig_args = if args.is_none() { Tys::UNIT } else { args };
        if orig_args == Tys::UNIT
            && let Some(abi) = self.ctx.fns.get(&orig_def)
        {
            return Ok(std::sync::Arc::clone(abi));
        }
        if let Some(abi) = self.ctx.mono_fns.get(&(orig_def, orig_args)) {
            return Ok(std::sync::Arc::clone(abi));
        }
        let parent = self.world.def_parent[orig_def as usize];
        let is_trait_method = parent != NONE && self.world.kind(parent) == DefKind::Trait;
        let (def, list, args) = if is_trait_method {
            let raw_list = self.world.tys.args_small(orig_args);
            let mut orig_list: Vec<Ty> = raw_list.iter().map(|&t| self.world.normalize_deep(t)).collect();
            for t in &mut orig_list {
                if self.world.tys.kind(*t) == K::Alias
                    && self.world.name(self.world.tys.a(*t)) == "Item"
                    && !self.world.tys.args_of(*t).is_empty()
                {
                    let subj = self.world.tys.arg(*t, 0);
                    let sk = self.world.tys.kind(subj);
                    if sk == K::Adt
                        && matches!(self.world.name(self.world.tys.a(subj)), "Vec" | "IntoIter" | "VecDeque")
                        && !self.world.tys.args_of(subj).is_empty()
                    {
                        *t = self.world.tys.arg(subj, 0);
                    } else if sk == K::Array {
                        *t = self.world.tys.inner(subj);
                    } else if sk.is_ref() && self.world.tys.kind(self.world.tys.inner(subj)) == K::Slice {
                        let elem = self.world.tys.inner(self.world.tys.inner(subj));
                        *t = self.world.tys.reference(elem, sk == K::RefMut);
                    }
                }
            }
            if let Some((rdef, rlist)) = self.world.resolve_trait_call(orig_def, &orig_list) {
                let rlist: Vec<Ty> = rlist.into_iter().map(|t| self.world.normalize_deep(t)).collect();
                let rargs = self.world.tys.tuple(&rlist);
                (rdef, rlist, rargs)
            } else {
                let norm_tuple = self.world.tys.tuple(&orig_list);
                if self.world.ext_mono(orig_def, norm_tuple).is_some() {
                    (orig_def, orig_list, norm_tuple)
                } else if self.world.ext_mono(orig_def, orig_args).is_some() {
                    let raw = self.world.tys.args_of(orig_args).to_vec();
                    (orig_def, raw, orig_args)
                } else {
                    return unsupported("trait impl for the instance not found", node);
                }
            }
        } else if !self.world.tys.has_alias_or_opaque(orig_args) {
            let list = self.world.tys.args_of(orig_args).to_vec();
            (orig_def, list, orig_args)
        } else {
            let raw_list = self.world.tys.args_small(orig_args);
            let list: Vec<Ty> = raw_list.iter().map(|&t| self.world.normalize_deep(t)).collect();
            let norm_args = self.world.tys.tuple(&list);
            (orig_def, list, norm_args)
        };
        if args == Tys::UNIT
            && let Some(abi) = self.ctx.fns.get(&def)
        {
            let rc = std::sync::Arc::clone(abi);
            if orig_def != def || orig_args != args {
                self.ctx.mono_fns.insert((orig_def, orig_args), std::sync::Arc::clone(&rc));
            }
            return Ok(rc);
        }
        if let Some(abi) = self.ctx.mono_fns.get(&(def, args)) {
            let rc = std::sync::Arc::clone(abi);
            if orig_def != def || orig_args != args {
                self.ctx.mono_fns.insert((orig_def, orig_args), std::sync::Arc::clone(&rc));
            }
            return Ok(rc);
        }
        if self.ctx.allow_cold_mono && !self.world.ext.def_src.contains_key(&def) {
            let raw_sig = self.world.def_ty[def as usize];
            if !raw_sig.is_none() && raw_sig != Tys::ERROR && self.world.tys.kind(raw_sig) == K::FnPtr {
                let sig_ty = self.world.subst_ty(raw_sig, &list);
                let sig_ty = self.world.normalize_deep(sig_ty);
                if !self.world.tys.has_param(sig_ty) {
                    let (sig, arg_passes, ret) = fn_abi(self.world, sig_ty)?;
                    let symbol = cold_fn_symbol(&self.ctx.crate_name, self.world, def, &list);
                    let func = self
                        .ctx
                        .get_or_declare_func(self.module, &symbol, sig.clone(), Linkage::Import, Visibility::Default);
                    let abi = std::sync::Arc::new(FnAbi {
                        can_unwind: true,
                        func,
                        args: arg_passes,
                        ret,
                        sig,
                        arg_casts: Vec::new(),
                        ret_cast: Vec::new(),
                    });
                    self.ctx.mono_fns.insert((def, args), std::sync::Arc::clone(&abi));
                    if orig_def != def || orig_args != args {
                        self.ctx.mono_fns.insert((orig_def, orig_args), std::sync::Arc::clone(&abi));
                    }
                    self.ctx.mono_queue.push((def, list, std::sync::Arc::clone(&abi)));
                    return Ok(abi);
                }
            }
        }
        let Some(mono) = self.world.ext_mono(def, args) else {
            if self.ctx.allow_cold_mono && self.world.ext.def_src.contains_key(&def) && self.world.def_node[def as usize] != NONE {
                let ext_sig = self.world.ext_def_ty(def);
                if !ext_sig.is_none() && ext_sig != Tys::ERROR && self.world.tys.kind(ext_sig) == K::FnPtr {
                    let sig_ty = self.world.subst_ty(ext_sig, &list);
                    let sig_ty = self.world.normalize_deep(sig_ty);
                    if !self.world.tys.has_param(sig_ty) {
                        let (sig, arg_passes, ret) = fn_abi(self.world, sig_ty)?;
                        let symbol = cold_fn_symbol(&self.ctx.crate_name, self.world, def, &list);
                        let func = self
                            .ctx
                            .get_or_declare_func(self.module, &symbol, sig.clone(), Linkage::Import, Visibility::Default);
                        let abi = std::sync::Arc::new(FnAbi {
                            can_unwind: true,
                            func,
                            args: arg_passes,
                            ret,
                            sig,
                            arg_casts: Vec::new(),
                            ret_cast: Vec::new(),
                        });
                        self.ctx.mono_fns.insert((def, args), std::sync::Arc::clone(&abi));
                        if orig_def != def || orig_args != args {
                            self.ctx.mono_fns.insert((orig_def, orig_args), std::sync::Arc::clone(&abi));
                        }
                        self.ctx.mono_queue.push((def, list, std::sync::Arc::clone(&abi)));
                        return Ok(abi);
                    }
                }
            }
            if self.ctx.allow_extern_import && self.world.ext.def_src.contains_key(&def) {
                let ext_sig = self.world.ext_def_ty(def);
                if !ext_sig.is_none() && ext_sig != Tys::ERROR && self.world.tys.kind(ext_sig) == K::FnPtr {
                    let sig_ty = self.world.subst_ty(ext_sig, &list);
                    let sig_ty = self.world.normalize_deep(sig_ty);
                    if !self.world.tys.has_param(sig_ty) {
                        let (sig, arg_passes, ret) = fn_abi(self.world, sig_ty)?;
                        let symbol = cold_fn_symbol("", self.world, def, &list);
                        let func = self
                            .ctx
                            .get_or_declare_func(self.module, &symbol, sig.clone(), Linkage::Import, Visibility::Default);
                        let abi = std::sync::Arc::new(FnAbi {
                            can_unwind: true,
                            func,
                            args: arg_passes,
                            ret,
                            sig,
                            arg_casts: Vec::new(),
                            ret_cast: Vec::new(),
                        });
                        self.ctx.mono_fns.insert((def, args), std::sync::Arc::clone(&abi));
                        if orig_def != def || orig_args != args {
                            self.ctx.mono_fns.insert((orig_def, orig_args), std::sync::Arc::clone(&abi));
                        }
                        self.ctx.unresolved_extern_calls += 1;
                        let path = self.world.path(def);
                        let ext_key = if path == "core::ptr::drop_glue" || path == "core::ptr::drop_in_place" {
                            format!("{path}{}", self.format_missing_ty(args))
                        } else if path.contains("::::") {
                            self.format_missing_callee(def, args, orig_def, orig_args)
                        } else {
                            path
                        };
                        *self.ctx.unresolved_extern_counts.entry(ext_key).or_default() += 1;
                        return Ok(abi);
                    }
                }
            }
            let _ = node;
            return Err(Error::Missing(format!(
                "callee instance missing from the previous build and its dependencies: {}",
                self.format_missing_callee(def, args, orig_def, orig_args)
            )));
        };
        let mono = self.world.mono[mono as usize].clone();
        let func = self
            .ctx
            .get_or_declare_func(self.module, &mono.symbol, mono.sig.clone(), Linkage::Import, Visibility::Default);
        let abi = std::sync::Arc::new(FnAbi {
            can_unwind: mono.can_unwind,
            func,
            args: mono.args.clone(),
            ret: mono.ret,
            sig: mono.sig.clone(),
            arg_casts: mono.arg_casts.clone(),
            ret_cast: mono.ret_cast.clone(),
        });
        self.ctx.mono_fns.insert((def, args), std::sync::Arc::clone(&abi));
        if orig_def != def || orig_args != args {
            self.ctx.mono_fns.insert((orig_def, orig_args), std::sync::Arc::clone(&abi));
        }
        Ok(abi)
    }

    fn format_missing_ty(&self, ty: Ty) -> String {
        match self.world.tys.kind(ty) {
            K::Dyn => {
                let idx = self.world.tys.a(ty) as usize;
                if let Some(preds) = self.world.ext.dyn_preds.get(idx) {
                    let mut parts: Vec<String> = Vec::new();
                    for pred in preds {
                        if let Some(&trait_def) = self.world.ext.def_of_hash.get(&pred.1) {
                            let path = self.world.path(trait_def);
                            if !path.is_empty() && !parts.contains(&path) {
                                parts.push(path);
                            }
                        }
                    }
                    if !parts.is_empty() {
                        return format!("dyn {}", parts.join(" + "));
                    }
                }
                "Dyn".to_string()
            }
            K::Tuple => {
                let items: Vec<String> = self
                    .world
                    .tys
                    .args_of(ty)
                    .iter()
                    .map(|&item| self.format_missing_ty(item))
                    .collect();
                format!("({})", items.join(", "))
            }
            K::Adt => {
                let path = self.world.path(self.world.tys.a(ty));
                let args = self.world.tys.args_of(ty);
                if args.is_empty() {
                    path
                } else {
                    let items: Vec<String> = args.iter().map(|&item| self.format_missing_ty(item)).collect();
                    format!("{path}<{}>", items.join(", "))
                }
            }
            K::Ref => {
                let m = if self.world.tys.b(ty) != 0 { "mut " } else { "" };
                format!("&{m}{}", self.format_missing_ty(self.world.tys.inner(ty)))
            }
            K::Ptr => {
                let m = if self.world.tys.b(ty) != 0 { "mut " } else { "const " };
                format!("*{m}{}", self.format_missing_ty(self.world.tys.inner(ty)))
            }
            K::Slice => format!("[{}]", self.format_missing_ty(self.world.tys.inner(ty))),
            K::Array => format!("[{}; {}]", self.format_missing_ty(self.world.tys.inner(ty)), self.world.tys.b(ty)),
            _ => self.world.ty_name(ty),
        }
    }

    fn format_missing_callee(&self, def: u32, args: Ty, orig_def: u32, orig_args: Ty) -> String {
        let path = self.world.path(def);
        if path.contains("::::") && orig_def != def {
            let orig_path = self.world.path(orig_def);
            let method = path.rsplit("::").next().unwrap_or("");
            let trait_path = orig_path.rsplit_once("::").map_or(orig_path.as_str(), |(t, _)| t);
            let orig_list = self.world.tys.args_of(orig_args);
            if let Some(&self_ty) = orig_list.first() {
                let self_name = self.format_missing_ty(self_ty);
                let args_name = self.format_missing_ty(args);
                return format!("<{self_name} as {trait_path}>::{method}{args_name}");
            }
        }
        format!("{path}{}", self.format_missing_ty(args))
    }

    fn cond(&mut self, cond: u32, fail: Block) -> R<()> {
        self.no_temps += 1;
        let result = self.cond_inner(cond, fail);
        self.no_temps -= 1;
        result
    }

    fn cond_inner(&mut self, cond: u32, fail: Block) -> R<()> {
        match self.src.kind(cond) {
            N::ExprLet => {
                let children = self.src.children(cond);
                let (pat, init) = (children[0], children[1]);
                let init_ty = self.node_ty(init);
                let saved_no = self.no_temps;
                let saved_temps = std::mem::take(&mut self.temps);
                self.no_temps = 0;
                let place = self.place_or_temp(init)?;
                let mut init_temps = std::mem::replace(&mut self.temps, saved_temps);
                self.no_temps = saved_no;
                if self.dead() {
                    return Ok(());
                }
                let needs_drop = self.needs_drop(init_ty)?;
                let mut moved_all = false;
                let mut drop_wild = false;
                let mut scrut_temp_addr = None;
                if needs_drop
                    && let Place::Mem(addr, _) = place
                    && let Some(pos) = init_temps
                        .iter()
                        .rposition(|item| matches!(*item, Owned::Temp { addr: a, .. } if a == addr))
                    && let Some((true, wild)) = self.pat_moves_or_drops_all(pat, init_ty, true)?
                {
                    init_temps.remove(pos);
                    moved_all = true;
                    drop_wild = wild;
                    scrut_temp_addr = Some(addr);
                }
                if moved_all {
                    let fail_drop = self.b.create_block();
                    self.scopes.push_empty();
                    self.test_pat_two_phase(pat, place, init_ty, fail_drop, true, drop_wild)?;
                    let pat_items = self.scopes.pop_vec();
                    let cont = self.b.current_block();
                    let cont_dead = self.dead();
                    self.b.switch_to_block(fail_drop);
                    if let Some(addr) = scrut_temp_addr {
                        let pad = self.cleanup_pad()?;
                        self.drop_glue(addr, init_ty, pad)?;
                    }
                    if !self.dead() {
                        for item in init_temps.iter().rev() {
                            if self.dead() {
                                break;
                            }
                            let pad = self.cleanup_pad()?;
                            match *item {
                                Owned::Temp { addr, ty } => self.drop_glue(addr, ty, pad)?,
                                Owned::Local { addr, flag, ty, local } => self.drop_local(addr, flag, ty, local, pad)?,
                            }
                        }
                        if !self.dead() {
                            self.b.jump(fail, &[]);
                        }
                    }
                    if !self.scopes.is_empty() {
                        self.scopes.extend_top(init_temps);
                        self.scopes.extend_top(pat_items);
                    } else {
                        self.temps.extend(init_temps);
                    }
                    if let Some(cont) = cont {
                        self.b.switch_to_block(cont);
                        if cont_dead && !self.dead() {
                            self.b.unreachable();
                        }
                    }
                    Ok(())
                } else if !init_temps.is_empty() {
                    let fail_drop = self.b.create_block();
                    self.scopes.push_empty();
                    self.test_pat(pat, place, init_ty, fail_drop)?;
                    let pat_items = self.scopes.pop_vec();
                    let cont = self.b.current_block();
                    let cont_dead = self.dead();
                    self.b.switch_to_block(fail_drop);
                    for item in init_temps.iter().rev() {
                        if self.dead() {
                            break;
                        }
                        let pad = self.cleanup_pad()?;
                        match *item {
                            Owned::Temp { addr, ty } => self.drop_glue(addr, ty, pad)?,
                            Owned::Local { addr, flag, ty, local } => self.drop_local(addr, flag, ty, local, pad)?,
                        }
                    }
                    if !self.dead() {
                        self.b.jump(fail, &[]);
                    }
                    if !self.scopes.is_empty() {
                        self.scopes.extend_top(init_temps);
                        self.scopes.extend_top(pat_items);
                    } else {
                        self.temps.extend(init_temps);
                    }
                    if let Some(cont) = cont {
                        self.b.switch_to_block(cont);
                        if cont_dead && !self.dead() {
                            self.b.unreachable();
                        }
                    }
                    Ok(())
                } else {
                    self.test_pat(pat, place, init_ty, fail)
                }
            }
            N::ExprBinary if self.t.res(cond) == Res::Builtin && self.src.children(cond).iter().any(|child| self.has_let(*child)) => {
                let children = self.src.children(cond);
                let lhs_scope = self.scopes.len();
                self.scopes.push_empty();
                self.cond(children[0], fail)?;
                let has_lhs_items = self.scopes.scope_len(lhs_scope) > 0;
                if self.dead() {
                    let items = self.scopes.pop_vec();
                    if !self.scopes.is_empty() {
                        self.scopes.extend_top(items);
                    }
                    return Ok(());
                }
                if has_lhs_items {
                    let rhs_fail = self.b.create_block();
                    let snap = self.moves.clone();
                    self.cond(children[1], rhs_fail)?;
                    let cont = self.b.current_block();
                    let cont_dead = self.dead();
                    let cont_moves = self.moves.clone();
                    let rhs_and_lhs = self.scopes.pop_vec();
                    self.moves = snap;
                    self.b.switch_to_block(rhs_fail);
                    self.scopes.push_vec(rhs_and_lhs.clone());
                    self.drop_to(lhs_scope)?;
                    self.scopes.pop_discard();
                    if !self.dead() {
                        self.b.jump(fail, &[]);
                    }
                    if !self.scopes.is_empty() {
                        self.scopes.extend_top(rhs_and_lhs);
                    }
                    self.moves = cont_moves;
                    if let Some(cont) = cont {
                        self.b.switch_to_block(cont);
                        if cont_dead && !self.dead() {
                            self.b.unreachable();
                        }
                    }
                    Ok(())
                } else {
                    self.scopes.pop_discard();
                    self.cond(children[1], fail)
                }
            }
            _ => {
                let temp_mark = self.temps.len();
                let prev_no = self.no_temps;
                self.no_temps = 0;
                let res = self.operand(cond);
                self.no_temps = prev_no;
                let value = res?;
                if self.dead() {
                    self.temps.truncate(temp_mark);
                    return Ok(());
                }
                let value = self.scalar(value, Tys::BOOL)?;
                while self.temps.len() > temp_mark {
                    let owned = self.temps.pop().expect("temp");
                    let pad = self.cleanup_pad()?;
                    if let Owned::Temp { addr, ty } = owned {
                        self.drop_glue(addr, ty, pad)?;
                    }
                }
                let next = self.b.create_block();
                self.b.brif(value, next, &[], fail, &[]);
                self.b.switch_to_block(next);
                Ok(())
            }
        }
    }

    fn has_let(&self, node: u32) -> bool {
        match self.src.kind(node) {
            N::ExprLet => true,
            N::ExprBinary => self.src.children(node).iter().any(|child| self.has_let(*child)),
            _ => false,
        }
    }

    fn flatten_and_chain(&self, node: u32, out: &mut Vec<u32>) {
        if self.src.kind(node) == N::ExprBinary && self.t.res(node) == Res::Builtin {
            let parts = self.src.children(node);
            let op_lo = self.src.hi(parts[0]);
            let op_hi = self.src.lo(parts[1]);
            let is_and = (op_hi == op_lo + 1 && self.src.text(op_lo) == "&&")
                || (op_hi == op_lo + 2 && self.src.text(op_lo) == "&" && self.src.text(op_lo + 1) == "&");
            if is_and {
                self.flatten_and_chain(parts[0], out);
                self.flatten_and_chain(parts[1], out);
                return;
            }
        }
        out.push(node);
    }

    fn place_or_temp(&mut self, expr: u32) -> R<Place> {
        let (place, _) = self.adjusted_place(expr)?;
        Ok(place)
    }

    fn pat_moves_or_drops_all(&mut self, pat: u32, ty: Ty, allow_top_variant: bool) -> R<Option<(bool, bool)>> {
        if !self.needs_drop(ty)? {
            return Ok(Some((false, false)));
        }
        if self.t.adj(pat).derefs > 0 {
            return Ok(None);
        }
        match self.src.kind(pat) {
            N::PatWild | N::PatRest => Ok(Some((false, self.needs_drop(ty)?))),
            N::PatParen => {
                let inner = self.src.children(pat)[0];
                self.pat_moves_or_drops_all(inner, ty, allow_top_variant)
            }
            N::PatIdent => {
                if let Res::Local(local) = self.t.res(pat) {
                    if self.t.locals[local as usize].by_ref == 0 {
                        return Ok(Some((self.needs_drop(ty)?, false)));
                    }
                    return if !self.needs_drop(ty)? && self.src.children(pat).is_empty() {
                        Ok(Some((false, false)))
                    } else {
                        Ok(None)
                    };
                }
                if allow_top_variant
                    && let Res::Def(def) = self.t.res(pat)
                    && self.world.kind(def) == DefKind::Variant
                    && self.world.def_fields[def as usize].is_empty()
                    && self.world.tys.kind(ty) == K::Adt
                    && !self.world.has_drop_impl(self.world.tys.a(ty))
                {
                    return Ok(Some((false, false)));
                }
                if allow_top_variant && !self.needs_drop(ty)? {
                    return Ok(Some((false, false)));
                }
                Ok(None)
            }
            N::PatPath => {
                if allow_top_variant
                    && let Res::Def(def) = self.t.res(pat)
                    && self.world.kind(def) == DefKind::Variant
                    && self.world.def_fields[def as usize].is_empty()
                    && self.world.tys.kind(ty) == K::Adt
                    && !self.world.has_drop_impl(self.world.tys.a(ty))
                {
                    return Ok(Some((false, false)));
                }
                Ok(None)
            }
            N::PatOr => {
                let mut any_moved = false;
                let mut any_wild = false;
                for alt in self.src.children(pat) {
                    let Some((m, w)) = self.pat_moves_or_drops_all(alt, ty, allow_top_variant)? else {
                        return Ok(None);
                    };
                    any_moved |= m;
                    any_wild |= w;
                }
                Ok(Some((any_moved, any_wild)))
            }
            N::PatTuple => {
                if self.world.tys.kind(ty) != K::Tuple {
                    return Ok(None);
                }
                let elems_ty = self.world.tys.args_of(ty).to_vec();
                let children = self.src.children(pat);
                let mut covered = vec![false; elems_ty.len()];
                let mut any_moved = false;
                let mut any_wild = false;
                for (position, elem) in children.iter().copied().enumerate() {
                    if self.src.kind(elem) == N::PatRest {
                        continue;
                    }
                    let index = seq_index(&self.src, &children, position, elems_ty.len()) as usize;
                    if index >= elems_ty.len() {
                        return Ok(None);
                    }
                    covered[index] = true;
                    let ety = elems_ty[index];
                    let Some((m, w)) = self.pat_moves_or_drops_all(elem, ety, allow_top_variant)? else {
                        return Ok(None);
                    };
                    any_moved |= m;
                    any_wild |= w;
                }
                for (index, &ety) in elems_ty.iter().enumerate() {
                    if !covered[index] && self.needs_drop(ety)? {
                        any_wild = true;
                    }
                }
                Ok(Some((any_moved, any_wild)))
            }
            N::PatStruct | N::PatTupleStruct => {
                let Res::Def(def) = self.t.res(pat) else {
                    return Ok(None);
                };
                if self.world.tys.kind(ty) != K::Adt {
                    return Ok(None);
                }
                let adt = self.world.tys.a(ty);
                if self.world.has_drop_impl(adt) {
                    return Ok(None);
                }
                let is_variant = self.world.kind(def) == DefKind::Variant;
                if is_variant && !allow_top_variant {
                    return Ok(None);
                }
                if !is_variant && self.world.kind(def) != DefKind::Struct {
                    return Ok(None);
                }
                let args = self.world.tys.args_small(ty);
                let fields = self.world.def_fields[def as usize].clone();
                let mut covered = vec![false; fields.len()];
                let mut any_moved = false;
                let mut any_wild = false;
                let children = self.src.children(pat);
                let elems = &children[1..];
                let allow_nested_variant = allow_top_variant;
                for (position, &child) in elems.iter().enumerate() {
                    let (index, sub) = match self.src.kind(child) {
                        N::PatRest | N::FieldsRest => continue,
                        N::FieldPat => {
                            let Res::Field(index) = self.t.res(child) else {
                                return Ok(None);
                            };
                            (index as usize, self.src.children(child)[0])
                        }
                        _ => (seq_index(&self.src, elems, position, fields.len()) as usize, child),
                    };
                    if index >= fields.len() {
                        return Ok(None);
                    }
                    covered[index] = true;
                    let fty = self.world.subst_ty(fields[index].ty, &args);
                    let Some((m, w)) = self.pat_moves_or_drops_all(sub, fty, allow_nested_variant)? else {
                        return Ok(None);
                    };
                    any_moved |= m;
                    any_wild |= w;
                }
                for (index, field) in fields.iter().enumerate() {
                    if !covered[index] {
                        let fty = self.world.subst_ty(field.ty, &args);
                        if self.needs_drop(fty)? {
                            any_wild = true;
                        }
                    }
                }
                Ok(Some((any_moved, any_wild)))
            }
            N::PatSlice => {
                if self.world.tys.kind(ty) != K::Array {
                    return Ok(None);
                }
                let arr_len = self.world.tys.b(ty) as usize;
                let elem_ty = self.world.tys.inner(ty);
                let elems = self.src.children(pat);
                if elems.iter().any(|&e| {
                    let k = self.src.kind(e);
                    k == N::PatRest || (k == N::PatIdent && self.src.children(e).first().is_some_and(|c| self.src.kind(*c) == N::PatRest))
                }) {
                    return Ok(None);
                }
                if elems.len() != arr_len {
                    return Ok(None);
                }
                let mut any_moved = false;
                let mut any_wild = false;
                for &elem in &elems {
                    let Some((m, w)) = self.pat_moves_or_drops_all(elem, elem_ty, allow_top_variant)? else {
                        return Ok(None);
                    };
                    any_moved |= m;
                    any_wild |= w;
                }
                Ok(Some((any_moved, any_wild)))
            }
            _ => Ok(None),
        }
    }

    fn lower_while_let(&mut self, expr_let: u32, body: u32) -> R<V> {
        let parts = self.src.children(expr_let);
        let (pat, init) = (parts[0], parts[1]);
        let init_ty = self.node_ty(init);
        let needs_drop = self.needs_drop(init_ty)?;
        let header = self.b.create_block();
        let exit = self.b.create_block();
        self.b.jump(header, &[]);
        self.b.switch_to_block(header);
        let loop_depth = self.scopes.len();
        self.loops.push(LoopTarget {
            depth: loop_depth,
            brk: exit,
            cont: header,
            dest: None,
        });
        let saved_temps = std::mem::take(&mut self.temps);
        let prev_no = self.no_temps;
        self.no_temps = 0;
        let init_res = self.operand(init);
        self.no_temps = prev_no;
        let init_temps = std::mem::take(&mut self.temps);
        self.temps = saved_temps;
        let value = init_res?;
        if self.dead() {
            self.loops.pop();
            self.b.switch_to_block(exit);
            return Ok(V::Zst);
        }
        let place = self.spill(value, init_ty)?;
        let place_addr = match place {
            Place::Mem(addr, _) => Some(addr),
            _ => None,
        };
        let (moved_all, drop_wild) = if needs_drop {
            match self.pat_moves_or_drops_all(pat, init_ty, true)? {
                Some((moved, wild)) if moved => (true, wild),
                _ => (false, false),
            }
        } else {
            (false, false)
        };
        let fail = self.b.create_block();
        let init_temps_len = init_temps.len();
        self.scopes.push_vec(init_temps);
        self.test_pat_two_phase(pat, place, init_ty, fail, moved_all, drop_wild)?;
        if !self.dead() {
            if needs_drop
                && !moved_all
                && let Some(addr) = place_addr
            {
                let flag = self.alloc_flag(1);
                self.scopes.push_item(Owned::Local {
                    addr,
                    flag,
                    ty: init_ty,
                    local: NONE,
                });
            }
            self.lower_block(body)?;
            if !self.dead() {
                self.flush_temps()?;
                self.drop_to(loop_depth)?;
                if !self.dead() {
                    self.b.jump(header, &[]);
                }
            }
        }
        let mut fail_temps = self.scopes.pop_vec();
        fail_temps.truncate(init_temps_len);
        self.b.switch_to_block(fail);
        if needs_drop && let Some(addr) = place_addr {
            let pad = self.cleanup_pad()?;
            self.drop_glue(addr, init_ty, pad)?;
        }
        if !self.dead() {
            for item in fail_temps.into_iter().rev() {
                if self.dead() {
                    break;
                }
                let pad = self.cleanup_pad()?;
                match item {
                    Owned::Temp { addr, ty } => self.drop_glue(addr, ty, pad)?,
                    Owned::Local { addr, flag, ty, local } => self.drop_local(addr, flag, ty, local, pad)?,
                }
            }
            if !self.dead() {
                self.b.jump(exit, &[]);
            }
        }
        self.loops.pop();
        self.b.switch_to_block(exit);
        Ok(V::Zst)
    }

    fn lower_if(&mut self, expr: u32, ty: Ty) -> R<V> {
        let children = self.src.children(expr);
        let (cond, then, els) = (children[0], children[1], children.get(2).copied());
        let (pre_cond, let_node, chain_rhs) = if self.src.kind(cond) == N::ExprLet {
            (None, Some(cond), None)
        } else if self.src.kind(cond) == N::ExprBinary && self.t.res(cond) == Res::Builtin {
            let parts = self.src.children(cond);
            if self.src.kind(parts[0]) == N::ExprLet && !self.has_let(parts[1]) {
                (None, Some(parts[0]), Some(parts[1]))
            } else if !self.has_let(parts[0]) && self.src.kind(parts[1]) == N::ExprLet {
                (Some(parts[0]), Some(parts[1]), None)
            } else {
                (None, None, None)
            }
        } else {
            (None, None, None)
        };
        let mut chain_clauses = Vec::new();
        self.flatten_and_chain(cond, &mut chain_clauses);
        let let_count = chain_clauses.iter().filter(|&&c| self.src.kind(c) == N::ExprLet).count();
        let chain_supported = let_count >= 1
            && (let_count >= 2
                || (let_count == 1
                    && let_node.is_none_or(|le| {
                        let init = self.src.children(le)[1];
                        self.src.kind(init) == N::ExprField
                    })))
            && chain_clauses.iter().all(|&clause| {
                if self.src.kind(clause) != N::ExprLet {
                    return true;
                }
                let parts = self.src.children(clause);
                let (pat, init) = (parts[0], parts[1]);
                let init_ty = self.node_ty(init);
                let is_rvalue = !matches!(
                    self.src.kind(init),
                    N::ExprPath | N::ExprField | N::ExprIndex | N::ExprParen | N::ExprUnary
                );
                let init_needs_drop = self.needs_drop(init_ty).unwrap_or(true);
                if is_rvalue || !init_needs_drop {
                    return true;
                }
                let init_local = if self.src.kind(init) == N::ExprPath
                    && let Res::Local(local) = self.t.res(init)
                {
                    Some(local)
                } else {
                    None
                };
                let init_field = self.src.kind(init) == N::ExprField
                    && self.t.adj(init).derefs == 0
                    && self.t.adj(init).autoref == 0
                    && matches!(self.t.res(init), Res::Field(_))
                    && {
                        if let Some((local, path)) = self.local_field_path(init) {
                            self.field_flags.contains_key(&(local, path)) || self.partial_locals.contains(&local)
                        } else {
                            false
                        }
                    };
                if let Some((moves_any, _)) = self.pat_moves_or_drops_all(pat, init_ty, true).ok().flatten() {
                    !moves_any || init_local.is_some() || init_field
                } else {
                    false
                }
            });
        if chain_supported {
            let else_body = self.b.create_block();
            let join = self.b.create_block();
            let dest = self.dest(ty)?;
            let scope_depth = self.scopes.len();
            self.scopes.push_empty();
            type ChainFail = (Block, FastMap<u32, u8>, Option<(Value, Ty)>, usize);
            let mut fail_entries: Vec<ChainFail> = Vec::new();
            let mut ok = true;
            for &clause in &chain_clauses {
                if self.dead() {
                    break;
                }
                if self.src.kind(clause) != N::ExprLet {
                    let fblk = self.b.create_block();
                    let snap = self.moves.clone();
                    let cur_len = self.scopes.scope_len(scope_depth);
                    self.cond(clause, fblk)?;
                    fail_entries.push((fblk, snap, None, cur_len));
                    continue;
                }
                let parts = self.src.children(clause);
                let (pat, init) = (parts[0], parts[1]);
                let init_ty = self.node_ty(init);
                let init_needs_drop = self.needs_drop(init_ty)?;
                let move_plan = if init_needs_drop {
                    self.pat_moves_or_drops_all(pat, init_ty, true)?
                } else {
                    Some((false, false))
                };
                let is_rvalue = !matches!(
                    self.src.kind(init),
                    N::ExprPath | N::ExprField | N::ExprIndex | N::ExprParen | N::ExprUnary
                );
                let init_local = if self.src.kind(init) == N::ExprPath
                    && self.t.adj(init).derefs == 0
                    && self.t.adj(init).autoref == 0
                    && let Res::Local(local) = self.t.res(init)
                {
                    Some(local)
                } else {
                    None
                };
                let init_field = if self.src.kind(init) == N::ExprField
                    && self.t.adj(init).derefs == 0
                    && self.t.adj(init).autoref == 0
                    && let Some((local, path)) = self.local_field_path(init)
                {
                    self.field_flags.get(&(local, path)).copied()
                } else {
                    None
                };
                if is_rvalue && let Some((moved_all, drop_wild)) = move_plan {
                    let saved_temps = std::mem::take(&mut self.temps);
                    let prev_no = self.no_temps;
                    self.no_temps = 0;
                    let val_res = self.operand(init);
                    self.no_temps = prev_no;
                    let init_temps = std::mem::take(&mut self.temps);
                    self.temps = saved_temps;
                    let value = val_res?;
                    if self.dead() {
                        break;
                    }
                    let place = self.spill(value, init_ty)?;
                    let place_addr = match place {
                        Place::Mem(addr, _) => Some(addr),
                        _ if init_needs_drop => return unsupported("if let temp address", init),
                        _ => None,
                    };
                    self.scopes.extend_top(init_temps);
                    let fblk = self.b.create_block();
                    let snap = self.moves.clone();
                    let cur_len = self.scopes.scope_len(scope_depth);
                    self.test_pat_two_phase(
                        pat,
                        place,
                        init_ty,
                        fblk,
                        init_needs_drop && moved_all,
                        init_needs_drop && moved_all && drop_wild,
                    )?;
                    let drop_scrut = if init_needs_drop { place_addr.map(|a| (a, init_ty)) } else { None };
                    fail_entries.push((fblk, snap, drop_scrut, cur_len));
                    if init_needs_drop
                        && !moved_all
                        && let Some(addr) = place_addr
                    {
                        self.scopes.push_item(Owned::Temp { addr, ty: init_ty });
                    }
                } else if let Some(local) = init_local
                    && init_needs_drop
                    && let Some((true, drop_wild)) = move_plan
                {
                    let place = self.locals[local as usize];
                    let fblk = self.b.create_block();
                    let snap = self.moves.clone();
                    let cur_len = self.scopes.scope_len(scope_depth);
                    self.test_pat_two_phase(pat, place, init_ty, fblk, true, drop_wild)?;
                    if !self.dead() {
                        self.mark_moved_local(local);
                    }
                    fail_entries.push((fblk, snap, None, cur_len));
                } else if let Some((flag, key)) = init_field
                    && init_needs_drop
                    && let Some((true, drop_wild)) = move_plan
                {
                    let place = self.place(init)?;
                    if self.dead() {
                        break;
                    }
                    let fblk = self.b.create_block();
                    let snap = self.moves.clone();
                    let cur_len = self.scopes.scope_len(scope_depth);
                    self.test_pat_two_phase(pat, place, init_ty, fblk, true, drop_wild)?;
                    if !self.dead() {
                        self.set_flag(flag, 0);
                        self.moves.insert(key, 1);
                    }
                    fail_entries.push((fblk, snap, None, cur_len));
                } else if !init_needs_drop {
                    let fblk = self.b.create_block();
                    let snap = self.moves.clone();
                    let cur_len = self.scopes.scope_len(scope_depth);
                    self.cond(clause, fblk)?;
                    fail_entries.push((fblk, snap, None, cur_len));
                } else if let Some((false, _)) = move_plan {
                    let place = self.place(init)?;
                    if self.dead() {
                        break;
                    }
                    let fblk = self.b.create_block();
                    let snap = self.moves.clone();
                    let cur_len = self.scopes.scope_len(scope_depth);
                    self.test_pat_two_phase(pat, place, init_ty, fblk, false, false)?;
                    fail_entries.push((fblk, snap, None, cur_len));
                } else {
                    ok = false;
                    break;
                }
            }
            if ok {
                let mut reached = Vec::new();
                if !self.dead() {
                    let saved_temps = std::mem::take(&mut self.temps);
                    let value = self.lower_block(then)?;
                    if !self.dead() {
                        let then_ty = self.node_ty(then);
                        let value = self.apply_value_adj(then, value, then_ty)?;
                        if let Some(dest) = dest {
                            self.store(dest, value, ty)?;
                        }
                        self.flush_temps()?;
                        self.drop_to(scope_depth)?;
                        if !self.dead() {
                            self.b.jump(join, &[]);
                            reached.push(self.moves.clone());
                        }
                    }
                    self.temps = saved_temps;
                }
                let full_scope = self.scopes.pop_vec();
                let mut fail_moves = Vec::with_capacity(fail_entries.len());
                for (fblk, snap, drop_scrut, scope_prefix_len) in fail_entries {
                    self.moves = snap;
                    self.b.switch_to_block(fblk);
                    if let Some((addr, sty)) = drop_scrut {
                        let pad = self.cleanup_pad()?;
                        self.drop_glue(addr, sty, pad)?;
                    }
                    if !self.dead() && scope_prefix_len > 0 {
                        let prefix: Vec<Owned> = full_scope[..scope_prefix_len].to_vec();
                        self.scopes.push_vec(prefix);
                        self.drop_to(scope_depth)?;
                        self.scopes.pop_discard();
                    }
                    if !self.dead() {
                        fail_moves.push(self.moves.clone());
                        self.b.jump(else_body, &[]);
                    }
                }
                self.b.switch_to_block(else_body);
                if !fail_moves.is_empty() {
                    self.moves = self.merge_moves(&fail_moves);
                }
                if let Some(els) = els {
                    let saved_temps = std::mem::take(&mut self.temps);
                    let value = self.operand(els)?;
                    if !self.dead() {
                        if let Some(dest) = dest {
                            self.store(dest, value, ty)?;
                        }
                        self.flush_temps()?;
                        self.b.jump(join, &[]);
                        reached.push(self.moves.clone());
                    }
                    self.temps = saved_temps;
                } else {
                    self.b.jump(join, &[]);
                    reached.push(self.moves.clone());
                }
                if !reached.is_empty() {
                    self.moves = self.merge_moves(&reached);
                }
                self.b.switch_to_block(join);
                if self.world.tys.kind(ty) == K::Never || reached.is_empty() {
                    self.b.unreachable();
                    return Ok(V::Zst);
                }
                return match dest {
                    Some(dest) => self.read(dest, ty),
                    None => Ok(V::Zst),
                };
            }
            self.scopes.pop_discard();
        }
        if let Some(let_expr) = let_node {
            let parts = self.src.children(let_expr);
            let (pat, init) = (parts[0], parts[1]);
            let init_ty = self.node_ty(init);
            let is_rvalue = !matches!(
                self.src.kind(init),
                N::ExprPath | N::ExprField | N::ExprIndex | N::ExprParen | N::ExprUnary
            );
            let init_local = if self.src.kind(init) == N::ExprPath
                && self.t.adj(init).derefs == 0
                && self.t.adj(init).autoref == 0
                && let Res::Local(local) = self.t.res(init)
            {
                Some(local)
            } else {
                None
            };
            let init_needs_drop = self.needs_drop(init_ty)?;
            let move_plan = if init_needs_drop {
                self.pat_moves_or_drops_all(pat, init_ty, true)?
            } else {
                Some((false, false))
            };
            if is_rvalue && let Some((moved_all, drop_wild)) = move_plan {
                let else_body = self.b.create_block();
                let join = self.b.create_block();
                let dest = self.dest(ty)?;
                let pre_moves = self.moves.clone();
                if let Some(pre) = pre_cond {
                    self.cond(pre, else_body)?;
                    if self.dead() {
                        self.moves = pre_moves;
                        self.b.switch_to_block(else_body);
                        if let Some(els) = els {
                            let saved_temps = std::mem::take(&mut self.temps);
                            let value = self.operand(els)?;
                            if !self.dead() {
                                if let Some(dest) = dest {
                                    self.store(dest, value, ty)?;
                                }
                                self.flush_temps()?;
                                self.b.jump(join, &[]);
                            }
                            self.temps = saved_temps;
                        } else {
                            self.b.jump(join, &[]);
                        }
                        self.b.switch_to_block(join);
                        if self.world.tys.kind(ty) == K::Never {
                            self.b.unreachable();
                            return Ok(V::Zst);
                        }
                        return match dest {
                            Some(dest) => self.read(dest, ty),
                            None => Ok(V::Zst),
                        };
                    }
                }
                let saved_temps = std::mem::take(&mut self.temps);
                let prev_no = self.no_temps;
                self.no_temps = 0;
                let val_res = self.operand(init);
                self.no_temps = prev_no;
                let init_temps = std::mem::take(&mut self.temps);
                self.temps = saved_temps;
                let value = val_res?;
                if self.dead() {
                    self.moves = pre_moves;
                    self.b.switch_to_block(else_body);
                    if let Some(els) = els {
                        let saved_temps = std::mem::take(&mut self.temps);
                        let value = self.operand(els)?;
                        if !self.dead() {
                            if let Some(dest) = dest {
                                self.store(dest, value, ty)?;
                            }
                            self.flush_temps()?;
                            self.b.jump(join, &[]);
                        }
                        self.temps = saved_temps;
                    } else {
                        self.b.jump(join, &[]);
                    }
                    self.b.switch_to_block(join);
                    if self.world.tys.kind(ty) == K::Never {
                        self.b.unreachable();
                        return Ok(V::Zst);
                    }
                    return match dest {
                        Some(dest) => self.read(dest, ty),
                        None => Ok(V::Zst),
                    };
                }
                let place = self.spill(value, init_ty)?;
                let place_addr = match place {
                    Place::Mem(addr, _) => Some(addr),
                    _ if init_needs_drop => return unsupported("if let temp address", init),
                    _ => None,
                };
                let else_block = self.b.create_block();
                let chain_fail = chain_rhs.map(|_| self.b.create_block());
                let scope_depth = self.scopes.len();
                let init_temps_len = init_temps.len();
                self.scopes.push_vec(init_temps);
                self.test_pat_two_phase(
                    pat,
                    place,
                    init_ty,
                    else_block,
                    init_needs_drop && moved_all,
                    init_needs_drop && moved_all && drop_wild,
                )?;
                let start = self.moves.clone();
                if let (Some(rhs), Some(cfail)) = (chain_rhs, chain_fail)
                    && !self.dead()
                {
                    self.cond(rhs, cfail)?;
                }
                let mut reached = Vec::new();
                if !self.dead() {
                    let saved_temps = std::mem::take(&mut self.temps);
                    let value = self.lower_block(then)?;
                    if !self.dead() {
                        let then_ty = self.node_ty(then);
                        let value = self.apply_value_adj(then, value, then_ty)?;
                        if let Some(dest) = dest {
                            self.store(dest, value, ty)?;
                        }
                        self.flush_temps()?;
                        self.drop_to(scope_depth)?;
                        if init_needs_drop
                            && !moved_all
                            && !self.dead()
                            && let Some(addr) = place_addr
                        {
                            let pad = self.cleanup_pad()?;
                            self.drop_glue(addr, init_ty, pad)?;
                        }
                        if !self.dead() {
                            self.b.jump(join, &[]);
                            reached.push(self.moves.clone());
                        }
                    }
                    self.temps = saved_temps;
                }
                if let Some(cfail) = chain_fail {
                    self.moves = start.clone();
                    self.b.switch_to_block(cfail);
                    self.drop_to(scope_depth)?;
                    if init_needs_drop
                        && !moved_all
                        && !self.dead()
                        && let Some(addr) = place_addr
                    {
                        let pad = self.cleanup_pad()?;
                        self.drop_glue(addr, init_ty, pad)?;
                    }
                    if !self.dead() {
                        self.b.jump(else_body, &[]);
                    }
                }
                let mut else_temps = self.scopes.pop_vec();
                else_temps.truncate(init_temps_len);
                self.moves = start.clone();
                self.b.switch_to_block(else_block);
                if init_needs_drop && let Some(addr) = place_addr {
                    let pad = self.cleanup_pad()?;
                    self.drop_glue(addr, init_ty, pad)?;
                }
                for item in else_temps.into_iter().rev() {
                    if self.dead() {
                        break;
                    }
                    let pad = self.cleanup_pad()?;
                    match item {
                        Owned::Temp { addr, ty: ity } => self.drop_glue(addr, ity, pad)?,
                        Owned::Local {
                            addr,
                            flag,
                            ty: ity,
                            local,
                        } => self.drop_local(addr, flag, ity, local, pad)?,
                    }
                }
                if !self.dead() {
                    self.b.jump(else_body, &[]);
                }
                self.moves = start.clone();
                self.b.switch_to_block(else_body);
                if let Some(els) = els {
                    let saved_temps = std::mem::take(&mut self.temps);
                    let value = self.operand(els)?;
                    if !self.dead() {
                        if let Some(dest) = dest {
                            self.store(dest, value, ty)?;
                        }
                        self.flush_temps()?;
                        self.b.jump(join, &[]);
                        reached.push(self.moves.clone());
                    }
                    self.temps = saved_temps;
                } else {
                    self.b.jump(join, &[]);
                    reached.push(self.moves.clone());
                }
                self.moves = if reached.is_empty() { start } else { self.merge_moves(&reached) };
                self.b.switch_to_block(join);
                if self.world.tys.kind(ty) == K::Never || reached.is_empty() {
                    self.b.unreachable();
                    return Ok(V::Zst);
                }
                return match dest {
                    Some(dest) => self.read(dest, ty),
                    None => Ok(V::Zst),
                };
            }
            if let Some(local) = init_local
                && init_needs_drop
                && let Some((true, drop_wild)) = move_plan
            {
                let place = self.locals[local as usize];
                let else_block = self.b.create_block();
                let chain_fail = chain_rhs.map(|_| self.b.create_block());
                let join = self.b.create_block();
                let dest = self.dest(ty)?;
                let start = self.moves.clone();
                if let Some(pre) = pre_cond {
                    self.cond(pre, else_block)?;
                }
                let scope_depth = self.scopes.len();
                self.scopes.push_empty();
                if !self.dead() {
                    self.test_pat_two_phase(pat, place, init_ty, else_block, true, drop_wild)?;
                }
                let mut reached = Vec::new();
                if !self.dead() {
                    self.mark_moved_local(local);
                }
                let moved_state = self.moves.clone();
                if let (Some(rhs), Some(cfail)) = (chain_rhs, chain_fail)
                    && !self.dead()
                {
                    self.cond(rhs, cfail)?;
                }
                if !self.dead() {
                    let saved_temps = std::mem::take(&mut self.temps);
                    let value = self.lower_block(then)?;
                    if !self.dead() {
                        let then_ty = self.node_ty(then);
                        let value = self.apply_value_adj(then, value, then_ty)?;
                        if let Some(dest) = dest {
                            self.store(dest, value, ty)?;
                        }
                        self.flush_temps()?;
                        self.drop_to(scope_depth)?;
                        if !self.dead() {
                            self.b.jump(join, &[]);
                            reached.push(self.moves.clone());
                        }
                    }
                    self.temps = saved_temps;
                }
                let else_body = if let Some(cfail) = chain_fail {
                    let body_blk = self.b.create_block();
                    self.moves = moved_state.clone();
                    self.b.switch_to_block(cfail);
                    self.drop_to(scope_depth)?;
                    if !self.dead() {
                        self.b.jump(body_blk, &[]);
                    }
                    self.scopes.pop_discard();
                    self.b.switch_to_block(else_block);
                    self.b.jump(body_blk, &[]);
                    self.moves = self.merge_moves(&[start.clone(), moved_state]);
                    body_blk
                } else {
                    self.scopes.pop_discard();
                    self.moves = start.clone();
                    else_block
                };
                self.b.switch_to_block(else_body);
                if let Some(els) = els {
                    let saved_temps = std::mem::take(&mut self.temps);
                    let value = self.operand(els)?;
                    if !self.dead() {
                        if let Some(dest) = dest {
                            self.store(dest, value, ty)?;
                        }
                        self.flush_temps()?;
                        self.b.jump(join, &[]);
                        reached.push(self.moves.clone());
                    }
                    self.temps = saved_temps;
                } else {
                    self.b.jump(join, &[]);
                    reached.push(self.moves.clone());
                }
                self.moves = if reached.is_empty() { start } else { self.merge_moves(&reached) };
                self.b.switch_to_block(join);
                if self.world.tys.kind(ty) == K::Never || reached.is_empty() {
                    self.b.unreachable();
                    return Ok(V::Zst);
                }
                return match dest {
                    Some(dest) => self.read(dest, ty),
                    None => Ok(V::Zst),
                };
            }
        }
        let else_block = self.b.create_block();
        let join = self.b.create_block();
        let dest = self.dest(ty)?;
        let cond_scope = self.scopes.len();
        self.scopes.push_empty();
        self.cond(cond, else_block)?;
        let start = self.moves.clone();
        let mut reached = Vec::new();
        if !self.dead() {
            let saved_temps = std::mem::take(&mut self.temps);
            let value = self.lower_block(then)?;
            if !self.dead() {
                let then_ty = self.node_ty(then);
                let value = self.apply_value_adj(then, value, then_ty)?;
                if let Some(dest) = dest {
                    self.store(dest, value, ty)?;
                }
                self.flush_temps()?;
                self.drop_to(cond_scope)?;
                if !self.dead() {
                    self.b.jump(join, &[]);
                    reached.push(self.moves.clone());
                }
            }
            self.temps = saved_temps;
        }
        self.scopes.pop_discard();
        self.moves = start.clone();
        self.b.switch_to_block(else_block);
        if let Some(els) = els {
            let saved_temps = std::mem::take(&mut self.temps);
            let value = self.operand(els)?;
            if !self.dead() {
                if let Some(dest) = dest {
                    self.store(dest, value, ty)?;
                }
                self.flush_temps()?;
                self.b.jump(join, &[]);
                reached.push(self.moves.clone());
            }
            self.temps = saved_temps;
        } else {
            self.b.jump(join, &[]);
            reached.push(self.moves.clone());
        }
        self.moves = if reached.is_empty() { start } else { self.merge_moves(&reached) };
        self.b.switch_to_block(join);
        if self.world.tys.kind(ty) == K::Never {
            self.b.unreachable();
            return Ok(V::Zst);
        }
        match dest {
            Some(dest) => self.read(dest, ty),
            None => Ok(V::Zst),
        }
    }

    fn pat_is_irrefutable(&self, pat: u32) -> bool {
        match self.src.kind(pat) {
            N::PatWild | N::PatRest => true,
            N::PatParen | N::PatRef => self.src.children(pat).first().is_some_and(|&c| self.pat_is_irrefutable(c)),
            N::PatIdent => matches!(self.t.res(pat), Res::Local(_)) && self.src.children(pat).iter().all(|&c| self.pat_is_irrefutable(c)),
            N::PatTuple => self.src.children(pat).iter().all(|&c| self.pat_is_irrefutable(c)),
            N::PatStruct => {
                if let Res::Def(d) = self.t.res(pat)
                    && self.world.kind(d) == DefKind::Struct
                {
                    return self.src.children(pat).iter().all(|&c| match self.src.kind(c) {
                        N::FieldPat => self.src.children(c).iter().all(|&fc| self.pat_is_irrefutable(fc)),
                        N::PatRest | N::Path => true,
                        _ => self.pat_is_irrefutable(c),
                    });
                }
                false
            }
            N::PatTupleStruct => {
                if let Res::Def(d) = self.t.res(pat)
                    && self.world.kind(d) == DefKind::Struct
                {
                    return self.src.children(pat).iter().skip(1).all(|&c| self.pat_is_irrefutable(c));
                }
                false
            }
            _ => false,
        }
    }

    fn collect_switch_enum_pat(&self, pat: u32, enum_def: u32, mask: u128, discrs: &mut Vec<u128>, allow_bind: bool) -> Option<bool> {
        match self.src.kind(pat) {
            N::PatParen => {
                let c = *self.src.children(pat).first()?;
                self.collect_switch_enum_pat(c, enum_def, mask, discrs, allow_bind)
            }
            N::PatOr => {
                for c in self.src.children(pat) {
                    let binds = self.collect_switch_enum_pat(c, enum_def, mask, discrs, false)?;
                    if binds {
                        return None;
                    }
                }
                Some(false)
            }
            N::PatIdent | N::PatPath => {
                if let Res::Def(v) = self.t.res(pat)
                    && self.world.kind(v) == DefKind::Variant
                    && self.world.def_parent[v as usize] == enum_def
                {
                    discrs.push(self.world.def_discr[v as usize] & mask);
                    return Some(false);
                }
                None
            }
            N::PatTupleStruct => {
                if let Res::Def(v) = self.t.res(pat)
                    && self.world.kind(v) == DefKind::Variant
                    && self.world.def_parent[v as usize] == enum_def
                {
                    let ch = self.src.children(pat);
                    let mut has_bind = false;
                    for &c in &ch[1..] {
                        if !self.pat_is_irrefutable(c) {
                            return None;
                        }
                        if self.src.kind(c) != N::PatWild && self.src.kind(c) != N::PatRest {
                            has_bind = true;
                        }
                    }
                    if has_bind && !allow_bind {
                        return None;
                    }
                    discrs.push(self.world.def_discr[v as usize] & mask);
                    return Some(has_bind);
                }
                None
            }
            N::PatStruct => {
                if let Res::Def(v) = self.t.res(pat)
                    && self.world.kind(v) == DefKind::Variant
                    && self.world.def_parent[v as usize] == enum_def
                {
                    let ch = self.src.children(pat);
                    let mut has_bind = false;
                    for &c in &ch[1..] {
                        match self.src.kind(c) {
                            N::PatRest => {}
                            N::FieldPat => {
                                let fch = self.src.children(c);
                                if fch.is_empty() {
                                    has_bind = true;
                                } else {
                                    for &fc in &fch {
                                        if !self.pat_is_irrefutable(fc) {
                                            return None;
                                        }
                                        if self.src.kind(fc) != N::PatWild {
                                            has_bind = true;
                                        }
                                    }
                                }
                            }
                            _ => return None,
                        }
                    }
                    if has_bind && !allow_bind {
                        return None;
                    }
                    discrs.push(self.world.def_discr[v as usize] & mask);
                    return Some(has_bind);
                }
                None
            }
            _ => None,
        }
    }

    fn collect_switch_int_pat(&self, pat: u32, kind: K, mask: u128, vals: &mut Vec<u128>) -> bool {
        match self.src.kind(pat) {
            N::PatParen => self
                .src
                .children(pat)
                .first()
                .is_some_and(|&c| self.collect_switch_int_pat(c, kind, mask, vals)),
            N::PatOr => self
                .src
                .children(pat)
                .iter()
                .all(|&c| self.collect_switch_int_pat(c, kind, mask, vals)),
            N::PatLit => {
                let Some(&expr) = self.src.children(pat).first() else {
                    return false;
                };
                if self.src.kind(expr) == N::ExprLit {
                    let tok = self.src.tok(self.src.lo(expr));
                    let text = self.src.text(self.src.lo(expr));
                    if tok == T::Int {
                        if let Some(v) = crate::check::parse_int(text) {
                            vals.push(v & mask);
                            return true;
                        }
                    } else if tok == T::Byte
                        && kind == K::U8
                        && let Some(bs) = unescape_bytes(text)
                        && bs.len() == 1
                    {
                        vals.push(u128::from(bs[0]) & mask);
                        return true;
                    }
                }
                false
            }
            N::PatIdent | N::PatPath => {
                if let Res::Def(d) = self.t.res(pat)
                    && matches!(self.world.kind(d), DefKind::Const | DefKind::AssocConst)
                    && let Some(ConstVal::Int(v)) = self.world.const_values.get(&d)
                {
                    vals.push(*v & mask);
                    return true;
                }
                false
            }
            _ => false,
        }
    }

    fn arm_parts(&self, arm: u32) -> crate::syn::SmallChildren {
        let mut out = crate::syn::SmallChildren::new();
        for c in self.src.children(arm) {
            if self.src.kind(c) != N::Attr {
                out.push(c);
            }
        }
        out
    }

    fn try_lower_match_switch(&mut self, arms: &[u32], place: Place, scrut_ty: Ty, ty: Ty, match_scope: usize) -> R<Option<V>> {
        for &arm in arms {
            let parts = self.arm_parts(arm);
            if parts.len() != 2 || self.src.kind(parts[1]) == N::Guard {
                return Ok(None);
            }
        }
        let mut inner_ty = scrut_ty;
        let mut ref_depth = 0u8;
        while matches!(self.world.tys.kind(inner_ty), K::Ref | K::RefMut) {
            inner_ty = self.world.tys.inner(inner_ty);
            ref_depth += 1;
        }
        let inner_kind = self.world.tys.kind(inner_ty);
        let mut arm_discrs: Vec<Vec<u128>> = Vec::with_capacity(arms.len());
        let mut arm_binds: Vec<bool> = Vec::with_capacity(arms.len());
        let mut default_arm: Option<usize> = None;
        let mut seen: FastSet<u128> = FastSet::default();
        let enum_tag: Option<(Scalar, u64, Type)> = if inner_kind == K::Adt {
            let def = self.world.tys.a(inner_ty);
            if self.world.kind(def) != DefKind::Enum {
                return Ok(None);
            }
            let lay = self.lay(inner_ty)?;
            let Some((tag, offset, Encoding::Direct)) = lay.tag else {
                return Ok(None);
            };
            let tag_ty = ir_scalar(tag);
            let mask = tag_ty.mask();
            for (idx, &arm) in arms.iter().enumerate() {
                let pat = self.arm_parts(arm)[0];
                let mut discrs = Vec::new();
                if idx + 1 == arms.len() && self.pat_is_irrefutable(pat) {
                    default_arm = Some(idx);
                    arm_discrs.push(discrs);
                    arm_binds.push(self.src.kind(pat) != N::PatWild);
                    continue;
                }
                let Some(has_bind) = self.collect_switch_enum_pat(pat, def, mask, &mut discrs, true) else {
                    return Ok(None);
                };
                if discrs.is_empty() {
                    return Ok(None);
                }
                for &d in &discrs {
                    if !seen.insert(d) {
                        return Ok(None);
                    }
                }
                arm_discrs.push(discrs);
                arm_binds.push(has_bind);
            }
            Some((tag, offset, tag_ty))
        } else if ref_depth == 0 && (inner_kind.is_int() || inner_kind == K::Char) {
            let tag_ty = if inner_kind == K::Char { Type::I32 } else { int_ir(inner_kind) };
            let mask = tag_ty.mask();
            for (idx, &arm) in arms.iter().enumerate() {
                let pat = self.arm_parts(arm)[0];
                let mut vals = Vec::new();
                if idx + 1 == arms.len() && self.pat_is_irrefutable(pat) {
                    default_arm = Some(idx);
                    arm_discrs.push(vals);
                    arm_binds.push(self.src.kind(pat) != N::PatWild);
                    continue;
                }
                if !self.collect_switch_int_pat(pat, inner_kind, mask, &mut vals) || vals.is_empty() {
                    return Ok(None);
                }
                for &v in &vals {
                    if !seen.insert(v) {
                        return Ok(None);
                    }
                }
                arm_discrs.push(vals);
                arm_binds.push(false);
            }
            None
        } else {
            return Ok(None);
        };
        let raw = if let Some((tag, offset, tag_ty)) = enum_tag {
            let mut p = place;
            let mut cur_ty = scrut_ty;
            for _ in 0..ref_depth {
                let v = self.read(p, cur_ty)?;
                let ptr = self.scalar(v, cur_ty)?;
                cur_ty = self.world.tys.inner(cur_ty);
                p = Place::Mem(ptr, None);
            }
            match p {
                Place::Var(var) => self.b.use_var(var),
                Place::Imm(val) => val,
                Place::ImmPair(a, b) => {
                    let cur_lay = self.lay(cur_ty)?;
                    if let Repr::Pair(sa, _sb) = cur_lay.repr
                        && offset == 0
                        && ir_scalar(sa) == tag_ty
                    {
                        a
                    } else if let Repr::Pair(sa, sb) = cur_lay.repr
                        && offset == second_offset(sa, sb)
                        && ir_scalar(sb) == tag_ty
                    {
                        b
                    } else {
                        let spilled = self.spill(V::Pair(a, b), cur_ty)?;
                        let Place::Mem(addr, _) = spilled else {
                            return Ok(None);
                        };
                        self.b.load(tag_ty, MemFlags::aligned(tag.prim.bytes()), addr, offset as i32)
                    }
                }
                Place::Mem(addr, _) => self.b.load(tag_ty, MemFlags::aligned(tag.prim.bytes()), addr, offset as i32),
                Place::Zst => return Ok(None),
            }
        } else {
            let v = self.read(place, scrut_ty)?;
            self.scalar(v, scrut_ty)?
        };
        let join = self.b.create_block();
        let dest = self.dest(ty)?;
        let arm_blocks: Vec<Block> = (0..arms.len()).map(|_| self.b.create_block()).collect();
        let unreach_blk = if default_arm.is_none() { Some(self.b.create_block()) } else { None };
        let default_blk = match default_arm {
            Some(i) => arm_blocks[i],
            None => unreach_blk.expect("unreach"),
        };
        let mut cases: Vec<(u128, Block)> = Vec::with_capacity(seen.len());
        for (i, discrs) in arm_discrs.iter().enumerate() {
            let blk = arm_blocks[i];
            for &d in discrs {
                cases.push((d, blk));
            }
        }
        self.b.switch(raw, &cases, default_blk);
        let start = if self.moves.is_empty() {
            FastMap::default()
        } else {
            self.moves.clone()
        };
        let mut reached: Vec<FastMap<u32, u8>> = Vec::new();
        let mut any_reached = false;
        let mut any_moved = !start.is_empty();
        for (i, &arm) in arms.iter().enumerate() {
            self.b.switch_to_block(arm_blocks[i]);
            if start.is_empty() {
                self.moves.clear();
            } else {
                self.moves = start.clone();
            }
            let parts = self.src.children(arm);
            let arm_scope = self.scopes.len();
            self.scopes.push_empty();
            let saved_temps = std::mem::take(&mut self.temps);
            if arm_binds[i] {
                if default_arm != Some(i) && enum_tag.is_some() {
                    self.skip_variant_test = true;
                }
                let fail_dummy = default_blk;
                let res = self.test_pat(parts[0], place, scrut_ty, fail_dummy);
                self.skip_variant_test = false;
                res?;
            }
            if !self.dead() {
                let body = parts[1];
                let value = self.expr(body)?;
                if !self.dead() {
                    let bty = self.node_ty(body);
                    let value = self.apply_value_adj(body, value, bty)?;
                    if let Some(dest) = dest {
                        self.store(dest, value, ty)?;
                    }
                    self.flush_temps()?;
                    self.drop_to(arm_scope)?;
                    if !self.dead() {
                        self.b.jump(join, &[]);
                        any_reached = true;
                        if !self.moves.is_empty() {
                            any_moved = true;
                            reached.push(self.moves.clone());
                        } else if any_moved {
                            reached.push(FastMap::default());
                        }
                    }
                }
            }
            self.scopes.pop_discard();
            self.temps = saved_temps;
        }
        if let Some(ub) = unreach_blk {
            self.b.switch_to_block(ub);
            self.b.unreachable();
        }
        self.moves = if !any_reached {
            start
        } else if !any_moved {
            FastMap::default()
        } else {
            self.merge_moves(&reached)
        };
        self.b.switch_to_block(join);
        if !any_reached {
            self.b.unreachable();
        }
        if !self.dead() {
            self.drop_to(match_scope)?;
        }
        self.scopes.pop_discard();
        if self.world.tys.kind(ty) == K::Never || !any_reached {
            if !self.dead() {
                self.b.unreachable();
            }
            return Ok(Some(V::Zst));
        }
        Ok(Some(match dest {
            Some(dest) => self.read(dest, ty)?,
            None => V::Zst,
        }))
    }

    fn pat_moves_any(&mut self, pat: u32) -> R<bool> {
        if self.src.kind(pat) == N::PatIdent
            && let Res::Local(local) = self.t.res(pat)
            && self.t.locals[local as usize].by_ref == 0
            && self.needs_drop(self.t.locals[local as usize].ty)?
        {
            return Ok(true);
        }
        for child in self.src.children(pat) {
            if self.pat_moves_any(child)? {
                return Ok(true);
            }
        }
        Ok(false)
    }

    fn lower_match(&mut self, expr: u32, ty: Ty) -> R<V> {
        let children = self.src.children(expr);
        let scrutinee = children[0];
        let mut scrut_inner = scrutinee;
        while self.src.kind(scrut_inner) == N::ExprParen {
            scrut_inner = self.src.children(scrut_inner)[0];
        }
        let scrut_ty = self.node_ty(scrutinee);
        let scrut_is_local = self.src.kind(scrut_inner) == N::ExprPath && matches!(self.t.res(scrut_inner), Res::Local(_));
        let scrut_is_place = matches!(self.src.kind(scrut_inner), N::ExprField | N::ExprIndex)
            || (self.src.kind(scrut_inner) == N::ExprUnary && self.src.tok(self.src.lo(scrut_inner)) == T::Star);
        let scrut_needs_drop = self.needs_drop(scrut_ty)?;
        let active_arms: Vec<u32> = children[1..]
            .iter()
            .copied()
            .filter(|&arm| self.arm_parts(arm).last().is_some_and(|&body| !self.t.ty(body).is_none()))
            .collect();
        let scrut_place_nonmoving = if scrut_needs_drop && scrut_is_place {
            let mut any_moves = false;
            for &arm in &active_arms {
                let arm_pat = self.arm_parts(arm)[0];
                if self.pat_moves_any(arm_pat)? {
                    any_moves = true;
                    break;
                }
            }
            !any_moves
        } else {
            false
        };
        let match_scope = self.scopes.len();
        let saved_outer_temps = std::mem::take(&mut self.temps);
        let prev_no = self.no_temps;
        self.no_temps = 0;
        let scrut_res = if scrut_needs_drop && !scrut_is_local && !scrut_place_nonmoving {
            self.operand(scrutinee).and_then(|val| {
                if self.dead() {
                    return Ok((Place::Zst, None));
                }
                let p = self.spill(val, scrut_ty)?;
                let a = match p {
                    Place::Mem(addr, _) => Some(addr),
                    _ => None,
                };
                Ok((p, a))
            })
        } else {
            self.place_or_temp(scrutinee).map(|p| (p, None))
        };
        self.no_temps = prev_no;
        let scrut_temps = std::mem::take(&mut self.temps);
        self.temps = saved_outer_temps;
        let (place, scrut_temp_addr) = scrut_res?;
        if self.dead() {
            return Ok(V::Zst);
        }
        self.scopes.push_vec(scrut_temps);
        if !scrut_needs_drop
            && active_arms.len() >= 4
            && let Some(val) = self.try_lower_match_switch(&active_arms, place, scrut_ty, ty, match_scope)?
        {
            return Ok(val);
        }
        let join = self.b.create_block();
        let dest = self.dest(ty)?;
        let start = if self.moves.is_empty() {
            FastMap::default()
        } else {
            self.moves.clone()
        };
        let mut reached: Vec<FastMap<u32, u8>> = Vec::new();
        let mut any_reached = false;
        let mut any_moved = !start.is_empty();
        for &arm in &active_arms {
            if start.is_empty() {
                self.moves.clear();
            } else {
                self.moves = start.clone();
            }
            let parts = self.arm_parts(arm);
            let has_guard = self.src.kind(parts[1]) == N::Guard;
            let next = self.b.create_block();
            let arm_scope = self.scopes.len();
            self.scopes.push_empty();
            let saved_temps = std::mem::take(&mut self.temps);
            let (moved_all, drop_wild) = if scrut_needs_drop {
                match self.pat_moves_or_drops_all(parts[0], scrut_ty, true)? {
                    Some((moved, wild)) if moved => (true, wild),
                    _ => (false, false),
                }
            } else {
                (false, false)
            };
            let arm_items_start = self.scopes.items.len();
            let prev_defer = self.defer_wild_drops;
            let saved_wilds = std::mem::take(&mut self.deferred_wilds);
            self.defer_wild_drops = has_guard && drop_wild;
            let pat_res = self.test_pat_two_phase(parts[0], place, scrut_ty, next, moved_all, drop_wild);
            self.defer_wild_drops = prev_defer;
            let arm_wilds = std::mem::replace(&mut self.deferred_wilds, saved_wilds);
            pat_res?;
            let mut guard_flags: Vec<StackSlot> = Vec::new();
            let mut body = parts[1];
            if self.src.kind(body) == N::Guard {
                if moved_all && !self.dead() {
                    for item in &self.scopes.items[arm_items_start..] {
                        if let Owned::Local { flag, .. } = *item {
                            guard_flags.push(flag);
                        }
                    }
                    for &flag in &guard_flags {
                        self.set_flag(flag, 0);
                    }
                }
                let guard = self.src.children(body)[0];
                if !self.dead() {
                    if self.has_let(guard) {
                        let mut clauses = Vec::new();
                        self.flatten_and_chain(guard, &mut clauses);
                        let guard_scope_mark = self.scopes.scope_len(arm_scope);
                        let mut guard_fails: Vec<(Block, usize)> = Vec::new();
                        for &clause in &clauses {
                            if self.dead() {
                                break;
                            }
                            let cur_len = self.scopes.scope_len(arm_scope);
                            let fail_blk = if cur_len > guard_scope_mark {
                                let fb = self.b.create_block();
                                guard_fails.push((fb, cur_len));
                                fb
                            } else {
                                next
                            };
                            if self.src.kind(clause) == N::ExprLet {
                                let cparts = self.src.children(clause);
                                let (cpat, cinit) = (cparts[0], cparts[1]);
                                let cty = self.node_ty(cinit);
                                let cval = self.operand(cinit)?;
                                if self.dead() {
                                    break;
                                }
                                let cplace = self.spill(cval, cty)?;
                                self.flush_temps()?;
                                if self.dead() {
                                    break;
                                }
                                self.test_pat(cpat, cplace, cty, fail_blk)?;
                            } else {
                                let value = self.operand(clause)?;
                                if !self.dead() {
                                    let value = self.scalar(value, Tys::BOOL)?;
                                    self.flush_temps()?;
                                    if !self.dead() {
                                        let pass = self.b.create_block();
                                        self.b.brif(value, pass, &[], fail_blk, &[]);
                                        self.b.switch_to_block(pass);
                                    }
                                }
                            }
                        }
                        if !guard_fails.is_empty() {
                            let pass_after = self.b.current_block();
                            let arm_owned: Vec<Owned> = self.scopes.items[self.scopes.marks[arm_scope]..].to_vec();
                            for (fb, flen) in guard_fails {
                                self.b.switch_to_block(fb);
                                if flen > guard_scope_mark {
                                    let slice = &arm_owned[guard_scope_mark..flen];
                                    self.drop_list(slice, false)?;
                                }
                                if !self.dead() {
                                    self.b.jump(next, &[]);
                                }
                            }
                            if let Some(pb) = pass_after {
                                self.b.switch_to_block(pb);
                            }
                        }
                    } else {
                        let value = self.operand(guard)?;
                        if !self.dead() {
                            let value = self.scalar(value, Tys::BOOL)?;
                            self.flush_temps()?;
                            if !self.dead() {
                                let pass = self.b.create_block();
                                self.b.brif(value, pass, &[], next, &[]);
                                self.b.switch_to_block(pass);
                            }
                        }
                    }
                }
                body = parts[2];
            }
            if !self.dead() {
                for &flag in &guard_flags {
                    self.set_flag(flag, 1);
                }
                if !arm_wilds.is_empty() {
                    self.drop_list(&arm_wilds, false)?;
                }
                if moved_all
                    && scrut_is_local
                    && let Res::Local(local) = self.t.res(scrut_inner)
                {
                    self.mark_moved_local(local);
                }
                let value = self.operand(body)?;
                if !self.dead() {
                    if let Some(dest) = dest {
                        self.store(dest, value, ty)?;
                    }
                    self.flush_temps()?;
                    self.drop_to(arm_scope)?;
                    if !moved_all && let Some(addr) = scrut_temp_addr {
                        let pad = self.cleanup_pad()?;
                        self.drop_glue(addr, scrut_ty, pad)?;
                    }
                    self.b.jump(join, &[]);
                    any_reached = true;
                    if !self.moves.is_empty() {
                        any_moved = true;
                        reached.push(self.moves.clone());
                    } else if any_moved {
                        reached.push(FastMap::default());
                    }
                }
            }
            self.temps = saved_temps;
            self.scopes.pop_discard();
            self.b.switch_to_block(next);
        }
        self.moves = if !any_reached {
            start
        } else if !any_moved {
            FastMap::default()
        } else {
            self.merge_moves(&reached)
        };
        self.b.unreachable();
        self.b.switch_to_block(join);
        if !any_reached {
            self.scopes.pop_discard();
            self.b.unreachable();
            return Ok(V::Zst);
        }
        if !self.dead() {
            self.drop_to(match_scope)?;
        }
        self.scopes.pop_discard();
        if self.world.tys.kind(ty) == K::Never {
            self.b.unreachable();
            return Ok(V::Zst);
        }
        match dest {
            Some(dest) => self.read(dest, ty),
            None => Ok(V::Zst),
        }
    }

    fn pat_value_scalar(&mut self, place: Place, ty: Ty) -> R<Value> {
        let value = self.read(place, ty)?;
        self.scalar(value, ty)
    }

    fn collect_pat_locals(&self, pat: u32, out: &mut Vec<u32>) {
        if self.src.kind(pat) == N::PatIdent
            && let Res::Local(local) = self.t.res(pat)
            && !out.contains(&local)
        {
            out.push(local);
        }
        if self.src.kind(pat) == N::PatOr {
            if let Some(&first) = self.src.children(pat).first() {
                self.collect_pat_locals(first, out);
            }
            return;
        }
        for child in self.src.children(pat) {
            if self.src.kind(child).category() == nanorust_syntax::Category::Pat || self.src.kind(child) == N::FieldPat {
                self.collect_pat_locals(child, out);
            }
        }
    }

    fn test_pat_two_phase(&mut self, pat: u32, place: Place, ty: Ty, fail: Block, allow_move: bool, drop_wild: bool) -> R<()> {
        if !allow_move {
            let prev_move = self.allow_pat_move;
            let prev_wild = self.drop_wild_in_pat;
            self.allow_pat_move = false;
            self.drop_wild_in_pat = false;
            let res = self.test_pat(pat, place, ty, fail);
            self.allow_pat_move = prev_move;
            self.drop_wild_in_pat = prev_wild;
            return res;
        }
        if self.src.kind(pat) == N::PatOr {
            let alts = self.src.children(pat);
            if let Some(&first_alt) = alts.first() {
                let mut bound = Vec::new();
                self.collect_pat_locals(first_alt, &mut bound);
                for local in bound {
                    if !self.local_init[local as usize] {
                        let local_ty = self.sub(self.t.locals[local as usize].ty);
                        if self.needs_drop(local_ty)? {
                            self.addr_taken[local as usize] = true;
                        }
                        let local_place = self.new_local_place(local, local_ty)?;
                        self.locals[local as usize] = local_place;
                        self.local_init[local as usize] = true;
                        if self.needs_drop(local_ty)?
                            && let Place::Mem(addr, _) = local_place
                        {
                            let flag = self.alloc_flag(0);
                            if (local as usize) >= self.flags.len() {
                                self.flags.resize(local as usize + 1, None);
                            }
                            self.flags[local as usize] = Some(flag);
                            self.moves.insert(local, 1);
                            self.scopes.push_item(Owned::Local {
                                local,
                                addr,
                                ty: local_ty,
                                flag,
                            });
                        }
                    }
                }
            }
            let ok = self.b.create_block();
            for (index, &alt) in alts.iter().enumerate() {
                let next_fail = if index + 1 == alts.len() { fail } else { self.b.create_block() };
                self.test_pat_two_phase(alt, place, ty, next_fail, true, drop_wild)?;
                if !self.dead() {
                    self.b.jump(ok, &[]);
                }
                if index + 1 < alts.len() {
                    self.b.switch_to_block(next_fail);
                }
            }
            self.b.switch_to_block(ok);
            return Ok(());
        }
        let prev_test = self.pat_test_only;
        let prev_move = self.allow_pat_move;
        let prev_wild = self.drop_wild_in_pat;
        self.pat_test_only = true;
        self.allow_pat_move = false;
        self.drop_wild_in_pat = false;
        let test_res = self.test_pat(pat, place, ty, fail);
        self.pat_test_only = prev_test;
        if let Err(err) = test_res {
            self.allow_pat_move = prev_move;
            self.drop_wild_in_pat = prev_wild;
            return Err(err);
        }
        if self.dead() {
            self.allow_pat_move = prev_move;
            self.drop_wild_in_pat = prev_wild;
            return Ok(());
        }
        let impossible = self.b.create_block();
        self.allow_pat_move = true;
        self.drop_wild_in_pat = drop_wild;
        let bind_res = self.test_pat(pat, place, ty, impossible);
        self.allow_pat_move = prev_move;
        self.drop_wild_in_pat = prev_wild;
        let saved = self.b.current_block();
        let saved_dead = self.dead();
        self.b.switch_to_block(impossible);
        self.b.unreachable();
        if !saved_dead && let Some(saved) = saved {
            self.b.switch_to_block(saved);
        }
        bind_res
    }

    fn test_pat(&mut self, pat: u32, place: Place, ty: Ty, fail: Block) -> R<()> {
        if self.dead() {
            return Ok(());
        }
        let adj = self.t.adj(pat);
        if adj.derefs > 0 {
            let mut place = place;
            let mut ty = ty;
            for _ in 0..adj.derefs {
                let value = self.read(place, ty)?;
                let pointee = self.world.tys.inner(ty);
                place = match value {
                    V::Scalar(ptr) => Place::Mem(ptr, None),
                    V::Pair(ptr, meta) => Place::Mem(ptr, Some(meta)),
                    _ => return unsupported("pattern deref", pat),
                };
                let lay = self.lay(pointee)?;
                if lay.size == 0 && lay.repr != Repr::Unsized {
                    place = Place::Zst;
                }
                ty = pointee;
            }
            let prev_move = self.allow_pat_move;
            let prev_wild = self.drop_wild_in_pat;
            self.allow_pat_move = false;
            self.drop_wild_in_pat = false;
            let res = self.test_pat_inner(pat, place, ty, fail);
            self.allow_pat_move = prev_move;
            self.drop_wild_in_pat = prev_wild;
            return res;
        }
        self.test_pat_inner(pat, place, ty, fail)
    }

    fn test_pat_inner(&mut self, pat: u32, place: Place, ty: Ty, fail: Block) -> R<()> {
        match self.src.kind(pat) {
            N::PatWild | N::PatRest => {
                if !self.pat_test_only
                    && self.drop_wild_in_pat
                    && self.needs_drop(ty)?
                    && let Place::Mem(addr, _) = place
                {
                    if self.defer_wild_drops {
                        self.deferred_wilds.push(Owned::Temp { addr, ty });
                    } else {
                        let pad = self.cleanup_pad()?;
                        self.drop_glue(addr, ty, pad)?;
                    }
                }
                Ok(())
            }
            N::PatParen => {
                let inner = self.src.children(pat)[0];
                self.test_pat(inner, place, ty, fail)
            }
            N::PatIdent => {
                if let Res::Def(def) = self.t.res(pat) {
                    if matches!(self.world.kind(def), DefKind::Const | DefKind::AssocConst) {
                        return self.test_const_pat(def, place, ty, fail, pat);
                    }
                    return self.test_variant(def, place, ty, fail);
                }
                if let Some(sub) = self.src.children(pat).first().copied() {
                    let prev_wild = self.drop_wild_in_pat;
                    self.drop_wild_in_pat = false;
                    let sub_res = self.test_pat(sub, place, ty, fail);
                    self.drop_wild_in_pat = prev_wild;
                    sub_res?;
                }
                if self.pat_test_only {
                    return Ok(());
                }
                let Res::Local(local) = self.t.res(pat) else {
                    return unsupported("binding", pat);
                };
                let info = self.t.locals[local as usize];
                if info.by_ref != 0 {
                    let addr = self.place_addr(place, ty, pat)?;
                    let value = match place {
                        Place::Mem(_, Some(meta)) => V::Pair(addr, meta),
                        _ => V::Scalar(addr),
                    };
                    {
                        let local_ty = self.sub(info.ty);
                        self.bind_local(local, value, local_ty, false)
                    }
                } else {
                    if self.needs_drop(ty)? {
                        if !self.allow_pat_move {
                            return unsupported("pattern binding that moves a droppable value", pat);
                        }
                        let value = self.read(place, ty)?;
                        let local_ty = self.sub(info.ty);
                        let owned = matches!(place, Place::Mem(_, _)) && local_ty == ty;
                        return self.bind_local(local, value, local_ty, owned);
                    }
                    let value = self.read(place, ty)?;
                    {
                        let local_ty = self.sub(info.ty);
                        let owned = matches!(place, Place::Mem(_, _)) && local_ty == ty;
                        self.bind_local(local, value, local_ty, owned)
                    }
                }
            }
            N::PatLit => {
                let expr = self.src.children(pat)[0];
                let kind = self.world.tys.kind(ty);
                if kind == K::Str || kind.is_ref() {
                    let inner_kind = if kind.is_ref() {
                        self.world.tys.kind(self.world.tys.inner(ty))
                    } else {
                        kind
                    };
                    let is_bytes_or_str = kind == K::Str || matches!(inner_kind, K::Str | K::Slice | K::Array);
                    if !is_bytes_or_str {
                        return unsupported("string literal pattern", pat);
                    }
                    let token = self.src.lo(expr);
                    let Some(expected_bytes) = unescape_bytes(self.src.text(token)) else {
                        return unsupported("string literal pattern", pat);
                    };
                    let (actual_ptr, actual_len) = if kind == K::Str {
                        match place {
                            Place::Mem(ptr, Some(len)) => (ptr, len),
                            _ => return unsupported("string literal pattern", pat),
                        }
                    } else if inner_kind == K::Array {
                        let v = self.read(place, ty)?;
                        let len = self.world.tys.b(self.world.tys.inner(ty)) as u128;
                        match v {
                            V::Scalar(ptr) => (ptr, self.b.iconst(Type::I64, len)),
                            _ => return unsupported("string literal pattern", pat),
                        }
                    } else {
                        let v = self.read(place, ty)?;
                        match v {
                            V::Pair(ptr, len) => (ptr, len),
                            _ => return unsupported("string literal pattern", pat),
                        }
                    };
                    let exp_len = self.b.iconst(Type::I64, expected_bytes.len() as u128);
                    let same_len = self.b.icmp(IntCC::Eq, actual_len, exp_len);
                    let check_bytes = self.b.create_block();
                    self.b.brif(same_len, check_bytes, &[], fail, &[]);
                    self.b.switch_to_block(check_bytes);
                    if !expected_bytes.is_empty() {
                        let exp_data = self.data(expected_bytes);
                        let exp_ptr = self.b.data_addr(exp_data, 0);
                        let loop_head = self.b.create_block();
                        let loop_body = self.b.create_block();
                        let done = self.b.create_block();
                        let idx = self.b.append_block_param(loop_head, Type::I64);
                        let zero = self.b.iconst(Type::I64, 0);
                        self.b.jump(loop_head, &[zero]);
                        self.b.switch_to_block(loop_head);
                        let more = self.b.icmp(IntCC::Ult, idx, exp_len);
                        self.b.brif(more, loop_body, &[], done, &[]);
                        self.b.switch_to_block(loop_body);
                        let off = self.b.cast(CastOp::Bitcast, Type::Ptr, idx);
                        let p1 = self.b.binary(BinaryOp::Iadd, actual_ptr, off);
                        let p2 = self.b.binary(BinaryOp::Iadd, exp_ptr, off);
                        let b1 = self.b.load(Type::I8, MemFlags::aligned(1), p1, 0);
                        let b2 = self.b.load(Type::I8, MemFlags::aligned(1), p2, 0);
                        let eq = self.b.icmp(IntCC::Eq, b1, b2);
                        let step = self.b.create_block();
                        self.b.brif(eq, step, &[], fail, &[]);
                        self.b.switch_to_block(step);
                        let one = self.b.iconst(Type::I64, 1);
                        let next_i = self.b.binary(BinaryOp::Iadd, idx, one);
                        self.b.jump(loop_head, &[next_i]);
                        self.b.switch_to_block(done);
                    }
                    return Ok(());
                }
                let value = self.pat_value_scalar(place, ty)?;
                let lit = self.lit_operand(expr, ty)?;
                let equal = if kind.is_float() {
                    self.b.fcmp(FloatCC::Oeq, value, lit)
                } else {
                    self.b.icmp(IntCC::Eq, value, lit)
                };
                let next = self.b.create_block();
                self.b.brif(equal, next, &[], fail, &[]);
                self.b.switch_to_block(next);
                Ok(())
            }
            N::PatRange => {
                let bounds = self.src.children(pat);
                let value = self.pat_value_scalar(place, ty)?;
                let kind = self.world.tys.kind(ty);
                let signed = kind.is_signed();
                let lo_tokens = self.src.lo(pat);
                let has_lo = !bounds.is_empty() && self.src.lo(bounds[0]) == lo_tokens;
                let inclusive =
                    (self.src.lo(pat)..self.src.hi(pat)).any(|token| self.src.tok(token) == T::Eq && self.src.tok(token - 1) == T::Dot);
                let mut index = 0;
                if has_lo {
                    let lo = self.lit_operand(bounds[0], ty)?;
                    let ok = if kind.is_float() {
                        self.b.fcmp(FloatCC::Oge, value, lo)
                    } else {
                        self.b.icmp(if signed { IntCC::Sge } else { IntCC::Uge }, value, lo)
                    };
                    let next = self.b.create_block();
                    self.b.brif(ok, next, &[], fail, &[]);
                    self.b.switch_to_block(next);
                    index = 1;
                }
                if index < bounds.len() {
                    let hi = self.lit_operand(bounds[index], ty)?;
                    let cc = match (inclusive, signed) {
                        (true, true) => IntCC::Sle,
                        (true, false) => IntCC::Ule,
                        (false, true) => IntCC::Slt,
                        (false, false) => IntCC::Ult,
                    };
                    let ok = if kind.is_float() {
                        self.b.fcmp(if inclusive { FloatCC::Ole } else { FloatCC::Olt }, value, hi)
                    } else {
                        self.b.icmp(cc, value, hi)
                    };
                    let next = self.b.create_block();
                    self.b.brif(ok, next, &[], fail, &[]);
                    self.b.switch_to_block(next);
                }
                Ok(())
            }
            N::PatTuple => {
                let elems = self.src.children(pat);
                let elem_tys = self.world.tys.args_small(ty);
                let count = elem_tys.len();
                let mut covered = vec![false; count];
                for (position, elem) in elems.iter().copied().enumerate() {
                    if self.src.kind(elem) == N::PatRest {
                        continue;
                    }
                    let index = seq_index(&self.src, &elems, position, count);
                    covered[index as usize] = true;
                    let field_ty = elem_tys[index as usize];
                    let field_place = self.project_field_any(place, ty, NONE, index, elem)?;
                    self.test_pat(elem, field_place, field_ty, fail)?;
                }
                if !self.pat_test_only && self.drop_wild_in_pat {
                    for (index, field_ty) in elem_tys.into_iter().enumerate() {
                        if !covered[index] && self.needs_drop(field_ty)? {
                            let field_place = self.project_field_any(place, ty, NONE, index as u32, pat)?;
                            if let Place::Mem(addr, _) = field_place {
                                if self.defer_wild_drops {
                                    self.deferred_wilds.push(Owned::Temp { addr, ty: field_ty });
                                } else {
                                    let pad = self.cleanup_pad()?;
                                    self.drop_glue(addr, field_ty, pad)?;
                                }
                            }
                        }
                    }
                }
                Ok(())
            }
            N::PatPath => match self.t.res(pat) {
                Res::Def(def) => {
                    if matches!(self.world.kind(def), DefKind::Const | DefKind::AssocConst) {
                        return self.test_const_pat(def, place, ty, fail, pat);
                    }
                    self.test_variant(def, place, ty, fail)
                }
                Res::PrimConst(kind, sym) => {
                    let name = self.world.syms.str(sym);
                    let Some((_, val)) = crate::collect::prim_assoc_const(kind, name) else {
                        return unsupported("primitive const pattern", pat);
                    };
                    self.test_const_val(&val, place, ty, fail, pat)
                }
                _ => unsupported("path pattern", pat),
            },
            N::PatTupleStruct | N::PatStruct => {
                let Res::Def(def) = self.t.res(pat) else {
                    return unsupported("struct pattern", pat);
                };
                self.test_variant(def, place, ty, fail)?;
                let variant = if self.world.kind(def) == DefKind::Variant { def } else { NONE };
                let (_, fields) = self.field_layout(ty, variant)?;
                let children = self.src.children(pat);
                let elems = children[1..].to_vec();
                let mut covered = vec![false; fields.len()];
                for (position, child) in elems.iter().enumerate() {
                    let (index, sub) = match self.src.kind(*child) {
                        N::PatRest | N::FieldsRest => continue,
                        N::FieldPat => {
                            let Res::Field(index) = self.t.res(*child) else {
                                return unsupported("field pattern", *child);
                            };
                            (index, self.src.children(*child)[0])
                        }
                        _ => (seq_index(&self.src, &elems, position, fields.len()), *child),
                    };
                    covered[index as usize] = true;
                    let field_place = self.project_field_any(place, ty, variant, index, *child)?;
                    self.test_pat(sub, field_place, fields[index as usize], fail)?;
                }
                if !self.pat_test_only && self.drop_wild_in_pat {
                    for (index, field_ty) in fields.into_iter().enumerate() {
                        if !covered[index] && self.needs_drop(field_ty)? {
                            let field_place = self.project_field_any(place, ty, variant, index as u32, pat)?;
                            if let Place::Mem(addr, _) = field_place {
                                if self.defer_wild_drops {
                                    self.deferred_wilds.push(Owned::Temp { addr, ty: field_ty });
                                } else {
                                    let pad = self.cleanup_pad()?;
                                    self.drop_glue(addr, field_ty, pad)?;
                                }
                            }
                        }
                    }
                }
                Ok(())
            }
            N::PatOr => {
                let alts = self.src.children(pat);
                if !self.pat_test_only
                    && let Some(&first_alt) = alts.first()
                {
                    let mut bound = Vec::new();
                    self.collect_pat_locals(first_alt, &mut bound);
                    for local in bound {
                        if !self.local_init[local as usize] {
                            let local_ty = self.sub(self.t.locals[local as usize].ty);
                            if self.needs_drop(local_ty)? {
                                self.addr_taken[local as usize] = true;
                            }
                            let local_place = self.new_local_place(local, local_ty)?;
                            self.locals[local as usize] = local_place;
                            self.local_init[local as usize] = true;
                            if self.needs_drop(local_ty)?
                                && let Place::Mem(addr, _) = local_place
                            {
                                let flag = self.alloc_flag(0);
                                if (local as usize) >= self.flags.len() {
                                    self.flags.resize(local as usize + 1, None);
                                }
                                self.flags[local as usize] = Some(flag);
                                self.moves.insert(local, 1);
                                self.scopes.push_item(Owned::Local {
                                    addr,
                                    flag,
                                    ty: local_ty,
                                    local,
                                });
                            }
                        }
                    }
                }
                let success = self.b.create_block();
                for alt in alts {
                    let next = self.b.create_block();
                    self.test_pat(alt, place, ty, next)?;
                    if !self.dead() {
                        self.b.jump(success, &[]);
                    }
                    self.b.switch_to_block(next);
                }
                self.b.jump(fail, &[]);
                self.b.switch_to_block(success);
                Ok(())
            }
            N::PatRef => {
                let inner = self.src.children(pat)[0];
                if !self.world.tys.kind(ty).is_ref() {
                    return unsupported("reference pattern on non-ref", pat);
                }
                let value = self.read(place, ty)?;
                let pointee = self.world.tys.inner(ty);
                let lay = self.lay(pointee)?;
                let inner_place = match value {
                    V::Scalar(ptr) if lay.size == 0 => {
                        let _ = ptr;
                        Place::Zst
                    }
                    V::Scalar(ptr) => Place::Mem(ptr, None),
                    V::Pair(ptr, meta) => Place::Mem(ptr, Some(meta)),
                    _ => return unsupported("reference pattern", pat),
                };
                let prev_move = self.allow_pat_move;
                let prev_wild = self.drop_wild_in_pat;
                self.allow_pat_move = false;
                self.drop_wild_in_pat = false;
                let res = self.test_pat(inner, inner_place, pointee, fail);
                self.allow_pat_move = prev_move;
                self.drop_wild_in_pat = prev_wild;
                res
            }
            N::PatSlice => {
                let elems = self.src.children(pat);
                let rest = elems.iter().position(|elem| {
                    let k = self.src.kind(*elem);
                    k == N::PatRest
                        || (k == N::PatIdent && self.src.children(*elem).first().is_some_and(|c| self.src.kind(*c) == N::PatRest))
                });
                let kind = self.world.tys.kind(ty);
                let elem_ty = self.world.tys.inner(ty);
                let (base_ptr, len) = match kind {
                    K::Slice => match place {
                        Place::Mem(ptr, Some(len)) => (ptr, len),
                        _ => return unsupported("slice pattern place", pat),
                    },
                    K::Array => {
                        let ptr = self.place_addr(place, ty, pat)?;
                        let len = self.b.iconst(Type::I64, self.world.tys.b(ty) as u128);
                        (ptr, len)
                    }
                    _ => return unsupported("slice pattern type", pat),
                };
                let prefix_count = rest.unwrap_or(elems.len());
                let suffix_count = rest.map_or(0, |r| elems.len() - r - 1);
                let min_len = (prefix_count + suffix_count) as u128;
                let need = self.b.iconst(Type::I64, min_len);
                let ok = if rest.is_some() {
                    self.b.icmp(IntCC::Uge, len, need)
                } else {
                    self.b.icmp(IntCC::Eq, len, need)
                };
                let good = self.b.create_block();
                self.b.brif(ok, good, &[], fail, &[]);
                self.b.switch_to_block(good);
                let elem_lay = self.lay(elem_ty)?;
                let elem_size = self.b.iconst(Type::I64, elem_lay.size as u128);
                for (i, &elem) in elems[..prefix_count].iter().enumerate() {
                    let ep = if elem_lay.size == 0 {
                        Place::Zst
                    } else {
                        let off = self.b.iconst(Type::Ptr, (i as u64 * elem_lay.size) as u128);
                        Place::Mem(self.b.binary(BinaryOp::Iadd, base_ptr, off), None)
                    };
                    self.test_pat(elem, ep, elem_ty, fail)?;
                }
                if let Some(r) = rest
                    && self.src.kind(elems[r]) == N::PatIdent
                {
                    let rest_ty = self.world.tys.slice(elem_ty);
                    let rest_len = self.b.binary(BinaryOp::Isub, len, need);
                    let rest_ptr = if elem_lay.size == 0 {
                        base_ptr
                    } else {
                        let off = self.b.iconst(Type::Ptr, (prefix_count as u64 * elem_lay.size) as u128);
                        self.b.binary(BinaryOp::Iadd, base_ptr, off)
                    };
                    self.test_pat(elems[r], Place::Mem(rest_ptr, Some(rest_len)), rest_ty, fail)?;
                }
                for (j, &elem) in elems[elems.len() - suffix_count..].iter().enumerate() {
                    let ep = if elem_lay.size == 0 {
                        Place::Zst
                    } else {
                        let rem = self.b.iconst(Type::I64, (suffix_count - j) as u128);
                        let idx = self.b.binary(BinaryOp::Isub, len, rem);
                        let off = self.b.binary(BinaryOp::Imul, idx, elem_size);
                        let off = self.b.cast(CastOp::Bitcast, Type::Ptr, off);
                        Place::Mem(self.b.binary(BinaryOp::Iadd, base_ptr, off), None)
                    };
                    self.test_pat(elem, ep, elem_ty, fail)?;
                }
                Ok(())
            }
            _ => unsupported("pattern kind in lowering", pat),
        }
    }

    fn project_field_any(&mut self, place: Place, ty: Ty, variant: u32, index: u32, node: u32) -> R<Place> {
        match place {
            Place::ImmPair(a, b) => {
                let (lay, fields) = self.field_layout(ty, variant)?;
                let fty = fields[index as usize];
                let field_lay = self.lay(fty)?;
                if field_lay.size == 0 {
                    return Ok(Place::Zst);
                }
                let outer_lay = self.lay(ty)?;
                let off = lay.offsets[index as usize];
                if let Repr::Pair(sa, sb) = outer_lay.repr {
                    if off == 0
                        && field_lay.size == outer_lay.size
                        && matches!(field_lay.repr, Repr::Pair(fa, fb) if ir_scalar(fa) == ir_scalar(sa) && ir_scalar(fb) == ir_scalar(sb))
                    {
                        return Ok(Place::ImmPair(a, b));
                    }
                    if off == 0 && matches!(field_lay.repr, Repr::Scalar(fs) if ir_scalar(fs) == ir_scalar(sa)) {
                        return Ok(Place::Imm(a));
                    }
                    if off == second_offset(sa, sb) && matches!(field_lay.repr, Repr::Scalar(fs) if ir_scalar(fs) == ir_scalar(sb)) {
                        return Ok(Place::Imm(b));
                    }
                }
                let spilled = self.spill(V::Pair(a, b), ty)?;
                self.project_field(spilled, ty, variant, index, node)
            }
            Place::Var(_) | Place::Imm(_) => {
                let (lay, fields) = self.field_layout(ty, variant)?;
                let field_lay = self.lay(fields[index as usize])?;
                if field_lay.size == 0 {
                    return Ok(Place::Zst);
                }
                let outer_lay = self.lay(ty)?;
                if lay.offsets[index as usize] == 0
                    && field_lay.size == outer_lay.size
                    && matches!((outer_lay.repr, field_lay.repr), (Repr::Scalar(a), Repr::Scalar(b)) if ir_scalar(a) == ir_scalar(b))
                {
                    return Ok(place);
                }
                unsupported("field of a register value", node)
            }
            _ => self.project_field(place, ty, variant, index, node),
        }
    }

    fn test_variant(&mut self, def: u32, place: Place, ty: Ty, fail: Block) -> R<()> {
        if std::mem::take(&mut self.skip_variant_test) {
            return Ok(());
        }
        if self.world.kind(def) != DefKind::Variant {
            return Ok(());
        }
        let parent = self.world.def_parent[def as usize];
        if self.world.def_variants[parent as usize].len() <= 1 {
            return Ok(());
        }
        if let Some(test) = self.variant_test(place, ty, def)? {
            let next = self.b.create_block();
            self.b.brif(test, next, &[], fail, &[]);
            self.b.switch_to_block(next);
        }
        Ok(())
    }

    fn lit_operand(&mut self, expr: u32, ty: Ty) -> R<Value> {
        let value = match self.src.kind(expr) {
            N::ExprUnary => self.unary(expr, ty)?,
            N::ExprLit => self.lit(expr, ty)?,
            N::ExprPath => self.operand(expr)?,
            _ => return unsupported("pattern bound", expr),
        };
        self.scalar(value, ty)
    }
}

fn seq_index(src: &Src, elems: &[u32], position: usize, count: usize) -> u32 {
    let rest = elems.iter().position(|elem| src.kind(*elem) == N::PatRest);
    match rest {
        Some(at) if position > at => (count - (elems.len() - position)) as u32,
        _ => position as u32,
    }
}

fn second_offset(a: Scalar, b: Scalar) -> u64 {
    let a_bytes = a.prim.bytes() as u64;
    let b_align = b.prim.bytes() as u64;
    a_bytes.div_ceil(b_align) * b_align
}

fn int_ir(kind: K) -> Type {
    match kind.int_bytes() {
        1 => Type::I8,
        2 => Type::I16,
        4 => Type::I32,
        8 => Type::I64,
        _ => Type::I128,
    }
}

pub fn prim_of(ty: Type) -> Prim {
    match ty {
        Type::I8 => Prim::I8,
        Type::I16 => Prim::I16,
        Type::I32 => Prim::I32,
        Type::I64 => Prim::I64,
        Type::I128 => Prim::I128,
        Type::F32 => Prim::F32,
        Type::F64 => Prim::F64,
        _ => Prim::Ptr,
    }
}

fn asm_constraint(reg: &str, expr: u32) -> R<nanorust_asm::Constraint> {
    match reg {
        "reg" => Ok(nanorust_asm::Constraint::Class(nanorust_asm::Class::Reg)),
        "vreg" => Ok(nanorust_asm::Constraint::Class(nanorust_asm::Class::VReg)),
        "vreg_low16" => Ok(nanorust_asm::Constraint::Class(nanorust_asm::Class::VRegLow16)),
        "reg_abcd" => Ok(nanorust_asm::Constraint::Class(nanorust_asm::Class::RegAbcd)),
        "reg_byte" => Ok(nanorust_asm::Constraint::Class(nanorust_asm::Class::RegByte)),
        "xmm_reg" => Ok(nanorust_asm::Constraint::Class(nanorust_asm::Class::Xmm)),
        "ymm_reg" => Ok(nanorust_asm::Constraint::Class(nanorust_asm::Class::Ymm)),
        "" => unsupported("empty asm constraint", expr),
        explicit => Ok(nanorust_asm::Constraint::Explicit(explicit.to_string())),
    }
}

fn asm_reloc_kind(kind: nanorust_asm::RelocKind) -> nanorust_backend::ObjectRelocKind {
    use nanorust_asm::RelocKind as A;
    use nanorust_backend::ObjectRelocKind as O;
    match kind {
        A::X86Pc32 => O::Pc32,
        A::X86Plt32 => O::X86Plt32,
        A::A64Call26 => O::A64Call26,
        A::A64Jump26 => O::A64Jump26,
        A::A64AdrPage21 => O::A64AdrPage21,
        A::A64AddLo12 => O::A64AddLo12,
        A::A64Ldst8Lo12 => O::A64Ldst8Lo12,
        A::A64Ldst16Lo12 => O::A64Ldst16Lo12,
        A::A64Ldst32Lo12 => O::A64Ldst32Lo12,
        A::A64Ldst64Lo12 => O::A64Ldst64Lo12,
        A::A64Ldst128Lo12 => O::A64Ldst128Lo12,
    }
}

fn parse_asm_template(tpl: &str, names: &[String], count: usize, expr: u32) -> R<Vec<nanorust_asm::Piece>> {
    let mut pieces = Vec::new();
    let mut text = String::new();
    let mut chars = tpl.chars().peekable();
    let mut next_pos = 0usize;
    while let Some(c) = chars.next() {
        match c {
            '{' => {
                if chars.peek() == Some(&'{') {
                    chars.next();
                    text.push('{');
                    continue;
                }
                if !text.is_empty() {
                    pieces.push(nanorust_asm::Piece::Text(std::mem::take(&mut text)));
                }
                let mut inner = String::new();
                let mut closed = false;
                for ch in chars.by_ref() {
                    if ch == '}' {
                        closed = true;
                        break;
                    }
                    inner.push(ch);
                }
                if !closed {
                    return unsupported("unclosed asm placeholder", expr);
                }
                let (arg_part, mod_part) = match inner.split_once(':') {
                    Some((a, m)) => (a, Some(m)),
                    None => (inner.as_str(), None),
                };
                let operand = if arg_part.is_empty() {
                    let idx = next_pos;
                    next_pos += 1;
                    idx
                } else if arg_part.bytes().all(|b| b.is_ascii_digit()) {
                    arg_part
                        .parse::<usize>()
                        .map_err(|_| Error::Unsupported("asm placeholder index", expr))?
                } else {
                    names
                        .iter()
                        .position(|n| n == arg_part)
                        .ok_or(Error::Unsupported("asm placeholder name", expr))?
                };
                if operand >= count {
                    return unsupported("asm placeholder out of range", expr);
                }
                let modifier = match mod_part {
                    None | Some("") => None,
                    Some(m) if m.chars().count() == 1 => m.chars().next(),
                    _ => return unsupported("asm placeholder modifier", expr),
                };
                pieces.push(nanorust_asm::Piece::Placeholder { operand, modifier });
            }
            '}' => {
                if chars.peek() == Some(&'}') {
                    chars.next();
                    text.push('}');
                } else {
                    return unsupported("unmatched '}' in asm template", expr);
                }
            }
            other => text.push(other),
        }
    }
    if !text.is_empty() {
        pieces.push(nanorust_asm::Piece::Text(text));
    }
    Ok(pieces)
}
