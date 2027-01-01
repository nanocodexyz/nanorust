use crate::collect::{Items, PathRes, TyCx, seg_generic_args, seg_name, segments};
use crate::lower::FieldPath;
use crate::syn::Src;
use crate::ty::{K, ScratchTys, Ty, Tys};
use crate::world::{CaptureMode, ClosureCapture, ClosureInfo, ClosureKind, DefKind, NONE, World};
use crate::{Error, R, type_error, unsupported};
use nanorust_index::DenseBitSet;
use nanorust_ir::FastMap;
use nanorust_syntax::{Category, N, T};

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Res {
    None,
    Local(u32),
    Def(u32),
    Field(u32),
    Builtin,
    PrimConst(K, u32),
    PrimBytes(u8),
    Mac(u8),
    Combinator(u8),
    FnPtr,
    Closure(u32),
    FnTraitCall,
    BodyConst(u32),
    AsChunks(u32, bool),
    SliceTryInto(u32),
    SliceEq(bool),
    ArrayMap(u32),
    ConstParam(u32),
    MacroIndex(u32, u32),
    Await,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub enum Coerce {
    #[default]
    None,
    NeverToAny,
    Unsize,
    UnsizeDyn(Ty),
    MutToConst,
    RefToPtr,
    ClosureToFnPtr,
    FnItemToFnPtr,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct Adj {
    pub derefs: u8,
    pub autoref: u8,
    pub coerce: Coerce,
    pub overloaded: u8,
}

#[derive(Clone, Copy, Debug)]
pub struct Local {
    pub name: u32,
    pub ty: Ty,
    pub mutable: bool,
    pub by_ref: u8,
    pub node: u32,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Expect {
    None,
    Has(Ty),
    Cast(Ty),
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum PlaceUse {
    Value,
    Shared,
    Mutable,
}

impl Expect {
    fn ty(self) -> Ty {
        match self {
            Expect::Has(ty) => ty,
            _ => Ty::NONE,
        }
    }
}

#[derive(Clone, Debug)]
pub enum IterStage {
    Filter(u32),
    Map(u32, Ty),
    FilterMap(u32, Ty, Ty),
    TakeWhile(u32),
    SkipWhile(u32),
    Inspect(u32),
    Enumerate,
    Take(u32),
    Skip(u32),
    Copied(Ty),
    Cloned(Ty, u32),
}

#[derive(Clone, Debug)]
pub struct IterChain {
    pub base: u32,
    pub base_iter_ty: Ty,
    pub base_item_ty: Ty,
    pub builtin_base: bool,
    pub into_iter_def: u32,
    pub stages: Vec<IterStage>,
    pub out_item_ty: Ty,
}

#[derive(Clone)]
pub struct Typeck {
    pub def: u32,
    pub file: u32,
    pub base: u32,
    pub ty: Vec<Ty>,
    pub res: Vec<Res>,
    pub args: Vec<Ty>,
    pub adj: Vec<Adj>,
    pub locals: Vec<Local>,
    pub params: Vec<u32>,
    pub ret: Ty,
    pub body: u32,
    pub iter_chains: FastMap<u32, IterChain>,
    pub body_consts: FastMap<u32, (Ty, crate::world::ConstVal)>,
    pub batch_arrays: FastMap<u32, Vec<u8>>,
    pub read_defs: Vec<u32>,
}

impl Typeck {
    pub(crate) fn direct_field(&self, src: Src<'_>, mut node: u32) -> Option<(u32, FieldPath)> {
        if src.kind(node) != N::ExprField {
            return None;
        }
        let mut reversed = FieldPath::default();
        while src.kind(node) == N::ExprField {
            let Res::Field(index) = self.res(node) else { return None };
            reversed = reversed.push(index)?;
            node = src.first_child(node)?;
            if self.adj(node).derefs != 0 {
                return None;
            }
        }
        let (N::ExprPath, Res::Local(local)) = (src.kind(node), self.res(node)) else {
            return None;
        };
        let path = reversed
            .as_slice()
            .iter()
            .rev()
            .try_fold(FieldPath::default(), |path, &index| path.push(index))?;
        Some((local, path))
    }

    pub(crate) fn capture_field(&self, src: Src<'_>, local: u32) -> Option<(u32, FieldPath)> {
        self.direct_field(src, self.locals[local as usize].node)
    }

    #[inline(always)]
    pub fn ty(&self, node: u32) -> Ty {
        self.ty[(node - self.base) as usize]
    }

    #[inline(always)]
    pub fn res(&self, node: u32) -> Res {
        self.res[(node - self.base) as usize]
    }

    #[inline(always)]
    pub fn args(&self, node: u32) -> Ty {
        self.args[(node - self.base) as usize]
    }

    #[inline(always)]
    pub fn adj(&self, node: u32) -> Adj {
        self.adj[(node - self.base) as usize]
    }
}

struct LoopCx {
    label: u32,
    ty: Ty,
    breaks: bool,
    is_loop: bool,
    is_block: bool,
}

struct ClosureFrame {
    min_local: u32,
    is_move: bool,
    kind: ClosureKind,
    captures: Vec<(u32, CaptureMode)>,
}

#[derive(Clone, Copy)]
enum DeferredBound {
    Call(u32, Ty),
    Collect { item: Ty, target: Ty },
    From { trait_def: u32, source: Ty, target: Ty },
    Associated { path: u32, trait_def: u32, receiver: Ty },
}

pub struct Cx<'a> {
    pub world: &'a mut World,
    pub items: &'a Items,
    pub src: Src<'a>,
    pub tycx: TyCx<'a>,
    pub t: Typeck,
    var_parent: Vec<u32>,
    var_value: Vec<Ty>,
    var_kind: Vec<K>,
    var_trail: Vec<(u32, u32, Ty, K)>,
    scopes: Vec<(u32, u32)>,
    loops: Vec<LoopCx>,
    diverges: bool,
    closure_stack: Vec<ClosureFrame>,
    closure_start: usize,
    local_consts: Vec<(u32, u32)>,
    local_uses: Vec<(u32, u32, bool)>,
    local_globs: Vec<u32>,
    local_types: Vec<(u32, Ty)>,
    deferred_casts: Vec<(u32, u32)>,
    deferred_cmps: Vec<(u32, &'static str, &'static str, &'static str, Ty, Ty)>,
    deferred_collects: Vec<(u32, Ty, Ty)>,
    deferred_bounds: Vec<DeferredBound>,
    deferred_coercions: Vec<(u32, Ty, Ty)>,
    deferred_projections: Vec<(u32, Ty, Ty)>,
    borrowed_vec_extends: Vec<(u32, Ty, Ty)>,
    try_err_defaults: Vec<(Ty, Ty)>,
    try_ok_defaults: Vec<Ty>,
    deferred_poll_tries: Vec<(u32, Ty, Ty)>,
    opaque_ret_fn: Option<(Vec<Ty>, Ty)>,
    probe_args: Vec<Ty>,
    probe_inherent: Vec<u32>,
    pending_batch_arrays: Vec<u32>,
}

pub const BATCH_ARRAY_ELEMS_MIN: usize = 64;
const ARRAY_LEN_EVAL_STEPS_MAX: u32 = 50_000;

#[inline]
fn is_batch_array_prim(kind: K) -> bool {
    matches!(kind, K::U8 | K::U16 | K::U32 | K::U64 | K::I32 | K::I64 | K::F32 | K::F64)
}

#[inline]
fn float_suffix(text: &str) -> Option<K> {
    if text.ends_with("f32") {
        Some(K::F32)
    } else if text.ends_with("f64") {
        Some(K::F64)
    } else {
        None
    }
}

fn parse_float_lit<T: std::str::FromStr>(text: &str) -> Option<T> {
    let owned;
    let s = if text.contains('_') {
        owned = text.replace('_', "");
        owned.as_str()
    } else {
        text
    };
    let s = s.trim_end_matches("f32").trim_end_matches("f64");
    if s.starts_with("0x") || s.starts_with("0b") || s.starts_with("0o") {
        return None;
    }
    s.parse().ok()
}

fn encode_batch_elem(src: &Src<'_>, elem: u32, kind: K, out: &mut Vec<u8>) -> bool {
    match src.kind(elem) {
        N::ExprLit => {
            let token = src.lo(elem);
            let tok = src.tok(token);
            let text = src.text(token);
            match tok {
                T::Byte if kind == K::U8 => {
                    let Some(bytes) = crate::lower::unescape_bytes(text) else {
                        return false;
                    };
                    if bytes.len() != 1 {
                        return false;
                    }
                    out.push(bytes[0]);
                    true
                }
                T::Int if kind.is_int() => {
                    if let Some(suf) = int_suffix(text)
                        && suf != kind
                    {
                        return false;
                    }
                    let Some(v) = parse_int(text) else {
                        return false;
                    };
                    match kind {
                        K::U8 if v <= u8::MAX as u128 => out.push(v as u8),
                        K::U16 if v <= u16::MAX as u128 => out.extend_from_slice(&(v as u16).to_le_bytes()),
                        K::U32 if v <= u32::MAX as u128 => out.extend_from_slice(&(v as u32).to_le_bytes()),
                        K::U64 if v <= u64::MAX as u128 => out.extend_from_slice(&(v as u64).to_le_bytes()),
                        K::I32 if v <= i32::MAX as u128 => out.extend_from_slice(&(v as i32).to_le_bytes()),
                        K::I64 if v <= i64::MAX as u128 => out.extend_from_slice(&(v as i64).to_le_bytes()),
                        _ => return false,
                    }
                    true
                }
                T::Float if kind.is_float() => {
                    if let Some(suf) = float_suffix(text)
                        && suf != kind
                    {
                        return false;
                    }
                    if kind == K::F32 {
                        let Some(v) = parse_float_lit::<f32>(text) else {
                            return false;
                        };
                        out.extend_from_slice(&v.to_le_bytes());
                    } else {
                        let Some(v) = parse_float_lit::<f64>(text) else {
                            return false;
                        };
                        out.extend_from_slice(&v.to_le_bytes());
                    }
                    true
                }
                T::Int if kind.is_float() => {
                    if float_suffix(text) != Some(kind) {
                        return false;
                    }
                    if kind == K::F32 {
                        let Some(v) = parse_float_lit::<f32>(text) else {
                            return false;
                        };
                        out.extend_from_slice(&v.to_le_bytes());
                    } else {
                        let Some(v) = parse_float_lit::<f64>(text) else {
                            return false;
                        };
                        out.extend_from_slice(&v.to_le_bytes());
                    }
                    true
                }
                _ => false,
            }
        }
        N::ExprUnary if matches!(kind, K::I32 | K::I64 | K::F32 | K::F64) => {
            if src.tok(src.lo(elem)) != T::Minus {
                return false;
            }
            let children = src.children(elem);
            if children.len() != 1 || src.kind(children[0]) != N::ExprLit {
                return false;
            }
            let inner = children[0];
            let token = src.lo(inner);
            let tok = src.tok(token);
            let text = src.text(token);
            match tok {
                T::Int if matches!(kind, K::I32 | K::I64) => {
                    if let Some(suf) = int_suffix(text)
                        && suf != kind
                    {
                        return false;
                    }
                    let Some(v) = parse_int(text) else {
                        return false;
                    };
                    if kind == K::I32 {
                        if v > (i32::MAX as u128) + 1 {
                            return false;
                        }
                        let neg = 0i32.wrapping_sub(v as i32);
                        out.extend_from_slice(&neg.to_le_bytes());
                    } else {
                        if v > (i64::MAX as u128) + 1 {
                            return false;
                        }
                        let neg = 0i64.wrapping_sub(v as i64);
                        out.extend_from_slice(&neg.to_le_bytes());
                    }
                    true
                }
                T::Float if kind.is_float() => {
                    if let Some(suf) = float_suffix(text)
                        && suf != kind
                    {
                        return false;
                    }
                    if kind == K::F32 {
                        let Some(v) = parse_float_lit::<f32>(text) else {
                            return false;
                        };
                        out.extend_from_slice(&(-v).to_le_bytes());
                    } else {
                        let Some(v) = parse_float_lit::<f64>(text) else {
                            return false;
                        };
                        out.extend_from_slice(&(-v).to_le_bytes());
                    }
                    true
                }
                T::Int if kind.is_float() => {
                    if float_suffix(text) != Some(kind) {
                        return false;
                    }
                    if kind == K::F32 {
                        let Some(v) = parse_float_lit::<f32>(text) else {
                            return false;
                        };
                        out.extend_from_slice(&(-v).to_le_bytes());
                    } else {
                        let Some(v) = parse_float_lit::<f64>(text) else {
                            return false;
                        };
                        out.extend_from_slice(&(-v).to_le_bytes());
                    }
                    true
                }
                _ => false,
            }
        }
        _ => false,
    }
}

fn try_pack_batch_array(src: &Src<'_>, elems: &[u32], kind: K) -> Option<Vec<u8>> {
    assert!(is_batch_array_prim(kind));
    let elem_bytes = kind.int_bytes() as usize;
    assert!(elem_bytes > 0);
    let total_bytes = elems.len().checked_mul(elem_bytes)?;
    let mut raw = Vec::with_capacity(total_bytes);
    for &el in elems {
        if !encode_batch_elem(src, el, kind, &mut raw) {
            return None;
        }
    }
    assert_eq!(raw.len(), total_bytes);
    Some(raw)
}

pub fn parse_int(text: &str) -> Option<u128> {
    let owned;
    let s = if text.contains('_') {
        owned = text.replace('_', "");
        owned.as_str()
    } else {
        text
    };
    let (digits, radix) = if let Some(rest) = s.strip_prefix("0x") {
        (rest, 16)
    } else if let Some(rest) = s.strip_prefix("0o") {
        (rest, 8)
    } else if let Some(rest) = s.strip_prefix("0b") {
        (rest, 2)
    } else {
        (s, 10)
    };
    let end = digits.bytes().position(|b| !(b as char).is_digit(radix)).unwrap_or(digits.len());
    u128::from_str_radix(&digits[..end], radix).ok()
}

pub fn int_suffix(text: &str) -> Option<K> {
    if text.starts_with("0x") {
        for suffix in [
            "i8", "i16", "i32", "i64", "i128", "isize", "u8", "u16", "u32", "u64", "u128", "usize",
        ] {
            if text.ends_with(suffix) {
                return K::from_prim_name(suffix);
            }
        }
        return None;
    }
    let start = text.find(|c: char| c.is_ascii_alphabetic() && c != '_')?;
    K::from_prim_name(&text[start..])
}

pub const BODY_NODES_MAX: usize = 1 << 24;

#[derive(Default)]
pub struct CheckScratch {
    var_parent: Vec<u32>,
    var_value: Vec<Ty>,
    var_kind: Vec<K>,
    var_trail: Vec<(u32, u32, Ty, K)>,
    scopes: Vec<(u32, u32)>,
    loops: Vec<LoopCx>,
    closure_stack: Vec<ClosureFrame>,
    local_consts: Vec<(u32, u32)>,
    local_uses: Vec<(u32, u32, bool)>,
    local_globs: Vec<u32>,
    local_types: Vec<(u32, Ty)>,
    deferred_casts: Vec<(u32, u32)>,
    deferred_cmps: Vec<(u32, &'static str, &'static str, &'static str, Ty, Ty)>,
    deferred_collects: Vec<(u32, Ty, Ty)>,
    deferred_bounds: Vec<DeferredBound>,
    deferred_coercions: Vec<(u32, Ty, Ty)>,
    deferred_projections: Vec<(u32, Ty, Ty)>,
    borrowed_vec_extends: Vec<(u32, Ty, Ty)>,
    try_err_defaults: Vec<(Ty, Ty)>,
    try_ok_defaults: Vec<Ty>,
    deferred_poll_tries: Vec<(u32, Ty, Ty)>,
    probe_args: Vec<Ty>,
    probe_inherent: Vec<u32>,
    pending_batch_arrays: Vec<u32>,
    scratch_tys: Option<Box<ScratchTys>>,
}

impl CheckScratch {
    pub fn shrink_if_oversized(&mut self) {
        if self.var_parent.capacity() > 4096 {
            self.var_parent.clear();
            self.var_parent.shrink_to(512);
        }
        if self.var_value.capacity() > 4096 {
            self.var_value.clear();
            self.var_value.shrink_to(512);
        }
        if self.var_kind.capacity() > 4096 {
            self.var_kind.clear();
            self.var_kind.shrink_to(512);
        }
        if self.var_trail.capacity() > 4096 {
            self.var_trail.clear();
            self.var_trail.shrink_to(512);
        }
        if self.scopes.capacity() > 2048 {
            self.scopes.clear();
            self.scopes.shrink_to(256);
        }
        if self.local_uses.capacity() > 2048 {
            self.local_uses.clear();
            self.local_uses.shrink_to(256);
        }
    }
}

impl Drop for Cx<'_> {
    fn drop(&mut self) {
        if self.world.tys.has_scratch() {
            let _ = self.world.tys.detach_scratch();
        }
    }
}

impl<'a> Cx<'a> {
    pub fn new(world: &'a mut World, items: &'a Items, def: u32) -> Cx<'a> {
        Self::new_with_scratch(world, items, def, CheckScratch::default())
    }

    pub fn new_with_scratch(world: &'a mut World, items: &'a Items, def: u32, mut scratch: CheckScratch) -> Cx<'a> {
        scratch.var_parent.clear();
        scratch.var_value.clear();
        scratch.var_kind.clear();
        scratch.var_trail.clear();
        scratch.scopes.clear();
        scratch.loops.clear();
        scratch.closure_stack.clear();
        scratch.local_consts.clear();
        scratch.local_uses.clear();
        if let Some(scope) = items.body_scopes.get(&def) {
            scratch.local_uses.extend(scope.iter().copied().filter(|&(_, item, _)| {
                !matches!(world.kind(item), DefKind::Static | DefKind::Mod | DefKind::Trait) || world.def_parent[item as usize] != def
            }));
        }
        scratch.local_globs.clear();
        scratch.local_types.clear();
        scratch.deferred_casts.clear();
        scratch.deferred_cmps.clear();
        scratch.deferred_collects.clear();
        scratch.deferred_bounds.clear();
        scratch.deferred_coercions.clear();
        scratch.deferred_projections.clear();
        scratch.borrowed_vec_extends.clear();
        scratch.try_err_defaults.clear();
        scratch.try_ok_defaults.clear();
        scratch.deferred_poll_tries.clear();
        scratch.probe_args.clear();
        scratch.probe_inherent.clear();
        scratch.pending_batch_arrays.clear();
        let file = items.def_file[&def];
        let node = world.def_node[def as usize];
        let src = items.files[file as usize].src();
        let base = src.first(node);
        let count = (node + 1 - base) as usize;
        assert!(count < BODY_NODES_MAX);
        let parent = world.def_parent[def as usize];
        let self_ty = if world.kind(def) == DefKind::AssocFn {
            if parent != NONE && world.kind(parent) == DefKind::Trait {
                world.tys.param(0)
            } else {
                world.impl_self.get(&parent).copied().unwrap_or(Ty::NONE)
            }
        } else {
            Ty::NONE
        };
        let body_scope = items.body_scopes.get(&def).map(Vec::as_slice).unwrap_or(&[]);
        let tycx = TyCx {
            items,
            module: crate::collect::module_of(world, def),
            self_ty,
            params: items.params.get(&def).cloned().unwrap_or_default(),
            file,
            body_scope,
            owner: def,
        };
        let scratch_tys = scratch.scratch_tys.take().unwrap_or_else(|| Box::new(ScratchTys::new()));
        world.tys.attach_scratch(scratch_tys);
        let closure_start = world.closures.len();
        let mut cx = Cx {
            world,
            items,
            src,
            tycx,
            t: Typeck {
                def,
                file,
                base,
                ty: vec![Ty::NONE; count],
                res: vec![Res::None; count],
                args: vec![Ty::NONE; count],
                adj: vec![Adj::default(); count],
                locals: Vec::new(),
                params: Vec::new(),
                ret: Ty::NONE,
                body: NONE,
                iter_chains: FastMap::default(),
                body_consts: FastMap::default(),
                batch_arrays: FastMap::default(),
                read_defs: Vec::new(),
            },
            var_parent: scratch.var_parent,
            var_value: scratch.var_value,
            var_kind: scratch.var_kind,
            var_trail: scratch.var_trail,
            scopes: scratch.scopes,
            loops: scratch.loops,
            diverges: false,
            closure_stack: scratch.closure_stack,
            closure_start,
            local_consts: scratch.local_consts,
            local_uses: scratch.local_uses,
            local_globs: scratch.local_globs,
            local_types: scratch.local_types,
            deferred_casts: scratch.deferred_casts,
            deferred_cmps: scratch.deferred_cmps,
            deferred_collects: scratch.deferred_collects,
            deferred_bounds: scratch.deferred_bounds,
            deferred_coercions: scratch.deferred_coercions,
            deferred_projections: scratch.deferred_projections,
            borrowed_vec_extends: scratch.borrowed_vec_extends,
            try_err_defaults: scratch.try_err_defaults,
            try_ok_defaults: scratch.try_ok_defaults,
            deferred_poll_tries: scratch.deferred_poll_tries,
            opaque_ret_fn: None,
            probe_args: scratch.probe_args,
            probe_inherent: scratch.probe_inherent,
            pending_batch_arrays: scratch.pending_batch_arrays,
        };
        if let Some(uses) = items.body_uses.get(&def) {
            let uses = uses.clone();
            for use_node in uses {
                cx.collect_local_use_item(use_node);
            }
        }
        cx
    }

    pub fn into_parts(mut self) -> (Typeck, CheckScratch) {
        let scratch_tys = self.world.tys.detach_scratch();
        let t = std::mem::replace(
            &mut self.t,
            Typeck {
                def: NONE,
                file: 0,
                base: 0,
                ty: Vec::new(),
                res: Vec::new(),
                args: Vec::new(),
                adj: Vec::new(),
                locals: Vec::new(),
                params: Vec::new(),
                ret: Ty::NONE,
                body: NONE,
                iter_chains: FastMap::default(),
                body_consts: FastMap::default(),
                batch_arrays: FastMap::default(),
                read_defs: Vec::new(),
            },
        );
        let scratch = CheckScratch {
            var_parent: std::mem::take(&mut self.var_parent),
            var_value: std::mem::take(&mut self.var_value),
            var_kind: std::mem::take(&mut self.var_kind),
            var_trail: std::mem::take(&mut self.var_trail),
            scopes: std::mem::take(&mut self.scopes),
            loops: std::mem::take(&mut self.loops),
            closure_stack: std::mem::take(&mut self.closure_stack),
            local_consts: std::mem::take(&mut self.local_consts),
            local_uses: std::mem::take(&mut self.local_uses),
            local_globs: std::mem::take(&mut self.local_globs),
            local_types: std::mem::take(&mut self.local_types),
            deferred_casts: std::mem::take(&mut self.deferred_casts),
            deferred_cmps: std::mem::take(&mut self.deferred_cmps),
            deferred_collects: std::mem::take(&mut self.deferred_collects),
            deferred_bounds: std::mem::take(&mut self.deferred_bounds),
            deferred_coercions: std::mem::take(&mut self.deferred_coercions),
            deferred_projections: std::mem::take(&mut self.deferred_projections),
            borrowed_vec_extends: std::mem::take(&mut self.borrowed_vec_extends),
            try_err_defaults: std::mem::take(&mut self.try_err_defaults),
            try_ok_defaults: std::mem::take(&mut self.try_ok_defaults),
            deferred_poll_tries: std::mem::take(&mut self.deferred_poll_tries),
            probe_args: std::mem::take(&mut self.probe_args),
            probe_inherent: std::mem::take(&mut self.probe_inherent),
            pending_batch_arrays: std::mem::take(&mut self.pending_batch_arrays),
            scratch_tys,
        };
        (t, scratch)
    }

    fn set_ty(&mut self, node: u32, ty: Ty) {
        self.t.ty[(node - self.t.base) as usize] = ty;
    }

    fn set_res(&mut self, node: u32, res: Res) {
        self.t.res[(node - self.t.base) as usize] = res;
    }

    fn set_args(&mut self, node: u32, args: Ty) {
        self.t.args[(node - self.t.base) as usize] = args;
    }

    fn adj_mut(&mut self, node: u32) -> &mut Adj {
        &mut self.t.adj[(node - self.t.base) as usize]
    }

    fn fresh(&mut self, kind: K) -> Ty {
        let index = self.var_parent.len() as u32;
        self.var_parent.push(index);
        self.var_value.push(Ty::NONE);
        self.var_kind.push(kind);
        self.world.tys.var(kind, index)
    }

    fn root(&mut self, mut var: u32) -> u32 {
        while self.var_parent[var as usize] != var {
            var = self.var_parent[var as usize];
        }
        var
    }

    #[inline(always)]
    pub fn shallow(&mut self, ty: Ty) -> Ty {
        let kind = self.world.tys.kind(ty);
        if !kind.is_infer() {
            return ty;
        }
        self.shallow_infer(ty, kind)
    }

    fn shallow_infer(&mut self, mut ty: Ty, mut kind: K) -> Ty {
        for _ in 0..256 {
            let var = self.world.tys.a(ty);
            let root = self.root(var);
            let value = self.var_value[root as usize];
            if value.is_none() {
                let root_kind = self.var_kind[root as usize];
                if root == var && root_kind == kind {
                    return ty;
                }
                return self.world.tys.var(root_kind, root);
            }
            ty = value;
            kind = self.world.tys.kind(ty);
            if !kind.is_infer() {
                return ty;
            }
        }
        ty
    }

    fn occurs(&mut self, root: u32, ty: Ty, depth: u32) -> bool {
        if depth > 64 || !self.world.tys.has_infer(ty) {
            return false;
        }
        let ty = self.shallow(ty);
        let kind = self.world.tys.kind(ty);
        if kind.is_infer() {
            return self.root(self.world.tys.a(ty)) == root;
        }
        match kind {
            K::Ref | K::RefMut | K::Ptr | K::PtrMut | K::Slice | K::Array => self.occurs(root, self.world.tys.inner(ty), depth + 1),
            K::ArrayConst => {
                self.occurs(root, self.world.tys.inner(ty), depth + 1) || self.occurs(root, Ty(self.world.tys.b(ty)), depth + 1)
            }
            K::Adt | K::FnDef | K::Tuple | K::FnPtr | K::Closure | K::Alias | K::ConstExpr => {
                let count = self.world.tys.args_of(ty).len();
                for i in 0..count {
                    let arg = self.world.tys.arg(ty, i);
                    if self.occurs(root, arg, depth + 1) {
                        return true;
                    }
                }
                false
            }
            K::Dyn => {
                let predicates = self.world.dyn_preds_of(self.world.tys.a(ty)).expect("object predicates").to_vec();
                predicates
                    .into_iter()
                    .any(|(_, _, args, term)| args.into_iter().chain(term).any(|t| self.occurs(root, t, depth + 1)))
            }
            _ => false,
        }
    }

    fn kind_of(&mut self, ty: Ty) -> K {
        let ty = self.shallow(ty);
        self.world.tys.kind(ty)
    }

    pub fn unify(&mut self, a: Ty, b: Ty) -> bool {
        thread_local! {
            static UNIFY_DEPTH: std::cell::Cell<u32> = const { std::cell::Cell::new(0) };
        }
        let d = UNIFY_DEPTH.with(|c| c.get());
        if d > 64 {
            return false;
        }
        UNIFY_DEPTH.with(|c| c.set(d + 1));
        let res = self.unify_inner(a, b);
        UNIFY_DEPTH.with(|c| c.set(d));
        res
    }

    fn unify_inner(&mut self, a: Ty, b: Ty) -> bool {
        let a = self.shallow(a);
        let b = self.shallow(b);
        let a = if self.world.tys.kind(a) == K::Alias {
            let n = self.normalize(a);
            self.shallow(n)
        } else {
            a
        };
        let b = if self.world.tys.kind(b) == K::Alias {
            let n = self.normalize(b);
            self.shallow(n)
        } else {
            b
        };
        if a == b {
            return true;
        }
        let tys = &self.world.tys;
        let (ka, kb) = (tys.kind(a), tys.kind(b));
        if ka == K::Error || kb == K::Error {
            return true;
        }
        if ka.is_infer() && kb.is_infer() {
            let (ra, rb) = (tys.a(a), tys.a(b));
            let kind = match (ka, kb) {
                (K::Var, other) | (other, K::Var) => other,
                (same_a, same_b) if same_a == same_b => same_a,
                _ => return false,
            };
            if ra != rb {
                self.var_trail.push((
                    ra,
                    self.var_parent[ra as usize],
                    self.var_value[ra as usize],
                    self.var_kind[ra as usize],
                ));
                self.var_parent[ra as usize] = rb;
            }
            if self.var_kind[rb as usize] != kind {
                self.var_trail.push((
                    rb,
                    self.var_parent[rb as usize],
                    self.var_value[rb as usize],
                    self.var_kind[rb as usize],
                ));
                self.var_kind[rb as usize] = kind;
            }
            return true;
        }
        if ka.is_infer() || kb.is_infer() {
            let (var, var_kind, other, other_kind) = if ka.is_infer() { (a, ka, b, kb) } else { (b, kb, a, ka) };
            let ok = match var_kind {
                K::IntVar => other_kind.is_int(),
                K::FloatVar => other_kind.is_float(),
                _ => true,
            };
            if !ok {
                return false;
            }
            let index = self.world.tys.a(var);
            let root = self.root(index);
            if self.occurs(root, other, 0) {
                return false;
            }
            self.var_trail.push((
                root,
                self.var_parent[root as usize],
                self.var_value[root as usize],
                self.var_kind[root as usize],
            ));
            self.var_value[root as usize] = other;
            return true;
        }
        if ka == K::Array && kb == K::ArrayConst {
            let (ia, ib, la_val, lb) = (tys.inner(a), tys.inner(b), tys.b(a), Ty(tys.b(b)));
            let la = self.world.tys.const_int(la_val);
            return self.unify(ia, ib) && self.unify(la, lb);
        }
        if ka == K::ArrayConst && kb == K::Array {
            let (ia, ib, la, lb_val) = (tys.inner(a), tys.inner(b), Ty(tys.b(a)), tys.b(b));
            let lb = self.world.tys.const_int(lb_val);
            return self.unify(ia, ib) && self.unify(la, lb);
        }
        if ka == K::ArrayConst && kb == K::ArrayConst {
            let (ia, ib) = (tys.inner(a), tys.inner(b));
            let (la, lb) = (Ty(tys.b(a)), Ty(tys.b(b)));
            return self.unify(ia, ib) && self.unify(la, lb);
        }
        let ba = tys.b(a);
        let bb = tys.b(b);
        if (ka == K::Alias && kb == K::Adt) || (kb == K::Alias && ka == K::Adt) {
            let (alias_ty, adt_ty) = if ka == K::Alias { (a, b) } else { (b, a) };
            let assoc = self.world.tys.a(alias_ty);
            let parent = self.world.def_parent[assoc as usize];
            let arg0 = self.world.tys.args_of(alias_ty).first().copied();
            if parent != NONE
                && self.world.name(assoc) == "Output"
                && self.world.name(parent) == "SliceIndex"
                && let &[index, target] = self.world.tys.args_of(alias_ty)
                && self.kind_of(index) == K::Var
                && matches!(self.kind_of(target), K::Slice | K::Array)
            {
                let slice = self.shallow(target);
                let elem = self.world.tys.inner(slice);
                return self.unify(elem, adt_ty) && self.unify(index, Tys::USIZE);
            }
            if parent != NONE
                && self.world.name(assoc) == "Owned"
                && self.world.name(parent) == "ToOwned"
                && let Some(arg0) = arg0
                && self.kind_of(arg0) == K::Var
            {
                let adt_def = self.world.tys.a(adt_ty);
                let adt_elem = self.world.tys.args_of(adt_ty).first().copied();
                let adt_name = self.world.name(adt_def).to_string();
                let borrowed = match adt_name.as_str() {
                    "String" if self.world.prelude_def("String", true) == Some(adt_def) => Some(Tys::STR),
                    "Vec" if self.world.prelude_def("Vec", true) == Some(adt_def) => adt_elem.map(|e| self.world.tys.slice(e)),
                    "PathBuf" => self.world.path_def("std::path::Path").map(|d| self.world.tys.adt(d, &[])),
                    "OsString" => self.world.path_def("std::ffi::os_str::OsStr").map(|d| self.world.tys.adt(d, &[])),
                    "CString" => self
                        .world
                        .path_def("core::ffi::c_str::CStr")
                        .or_else(|| self.world.path_def("std::ffi::CStr"))
                        .map(|d| self.world.tys.adt(d, &[])),
                    _ => Some(adt_ty),
                };
                if let Some(b_ty) = borrowed {
                    return self.unify(arg0, b_ty);
                }
            }
        }
        if ka != kb {
            return false;
        }
        if ba != bb && !(ka == K::FnPtr && (ba & crate::ty::FN_PTR_VARIADIC) == (bb & crate::ty::FN_PTR_VARIADIC)) {
            return false;
        }
        let tys = &self.world.tys;
        match ka {
            K::Ref | K::RefMut | K::Ptr | K::PtrMut | K::Slice | K::Array => {
                let (ia, ib) = (tys.inner(a), tys.inner(b));
                self.unify(ia, ib)
            }
            K::ConstInt => tys.const_int_val(a) == tys.const_int_val(b),
            K::ConstExpr => {
                if tys.a(a) != tys.a(b) || tys.b(a) != tys.b(b) {
                    return false;
                }
                let aa = tys.args_of(a).to_vec();
                let ab = tys.args_of(b).to_vec();
                aa.len() == ab.len() && aa.into_iter().zip(ab).all(|(x, y)| self.unify(x, y))
            }
            K::Alias => {
                let da = tys.a(a);
                let db = tys.a(b);
                let aa = tys.args_of(a).to_vec();
                let ab = tys.args_of(b).to_vec();
                if da != db {
                    if self.world.def_name[da as usize] != self.world.def_name[db as usize] {
                        return false;
                    }
                    let pa = self.world.def_parent[da as usize];
                    let pb = self.world.def_parent[db as usize];
                    let same_trait = pa != NONE
                        && pb != NONE
                        && (pa == pb
                            || (self.world.def_hash.contains_key(&pa) && self.world.def_hash.get(&pa) == self.world.def_hash.get(&pb))
                            || *self.world.path_small(pa) == *self.world.path_small(pb));
                    if !same_trait {
                        return false;
                    }
                    let Some(&a0) = aa.first() else { return false };
                    let Some(&b0) = ab.first() else { return false };
                    return self.unify(a0, b0);
                }
                let na: Vec<Ty> = aa.into_iter().filter(|&t| self.world.tys.kind(t) != K::Region).collect();
                let nb: Vec<Ty> = ab.into_iter().filter(|&t| self.world.tys.kind(t) != K::Region).collect();
                if na.len() != nb.len() {
                    if (na.len() == 1 || nb.len() == 1) && !na.is_empty() && !nb.is_empty() {
                        return self.unify(na[0], nb[0]);
                    }
                    return false;
                }
                for (x, y) in na.into_iter().zip(nb) {
                    if !self.unify(x, y) {
                        return false;
                    }
                }
                true
            }
            K::Adt | K::FnDef | K::Tuple | K::FnPtr | K::Closure => {
                if tys.a(a) != tys.a(b) {
                    if ka == K::Adt && self.world.ext_defs_same_path(tys.a(a), tys.a(b)) {
                        let aa_args: Vec<Ty> = self.world.tys.args_of(a).to_vec();
                        let ba_args: Vec<Ty> = self.world.tys.args_of(b).to_vec();
                        if aa_args.len() != ba_args.len() {
                            return false;
                        }
                        return aa_args.iter().zip(ba_args.iter()).all(|(&x, &y)| self.unify(x, y));
                    }
                    return false;
                }
                let ca = tys.args_of(a).len();
                let cb = tys.args_of(b).len();
                if ca != cb {
                    if ka != K::Adt || ca == 0 || cb == 0 {
                        return false;
                    }
                    let common = ca.min(cb);
                    for index in 0..common {
                        let (x, y) = (self.world.tys.arg(a, index), self.world.tys.arg(b, index));
                        if !self.unify(x, y) {
                            return false;
                        }
                    }
                    let adt_def = self.world.tys.a(a);
                    let longer = if ca > cb { a } else { b };
                    let extras: Vec<(usize, Ty)> = (common..ca.max(cb))
                        .filter_map(|i| {
                            let e = self.world.tys.arg(longer, i);
                            self.world.tys.kind(e).is_infer().then_some((i, e))
                        })
                        .collect();
                    for (index, extra) in extras {
                        if let Some(default) = self.world.param_default(adt_def, index) {
                            let _ = self.unify(extra, default);
                        }
                    }
                    return true;
                }
                for index in 0..ca {
                    let (x, y) = (self.world.tys.arg(a, index), self.world.tys.arg(b, index));
                    if !self.unify(x, y) {
                        return false;
                    }
                }
                true
            }
            K::Param => tys.a(a) == tys.a(b),
            K::Dyn => {
                let da = tys.a(a);
                let db = tys.a(b);
                if da == db {
                    return true;
                }
                let pa = self.world.dyn_preds_of(da).expect("dyn preds a").to_vec();
                let pb = self.world.dyn_preds_of(db).expect("dyn preds b").to_vec();
                let is_marker = |h: u128| {
                    self.world.ext.marker_hashes[..self.world.ext.marker_hashes_len].contains(&h)
                        || ["sized", "meta_sized", "pointee_sized", "send", "sync", "unpin", "freeze"]
                            .iter()
                            .any(|k| self.world.ext.lang.get(*k) == Some(&h))
                };
                if pa.is_empty() || pb.is_empty() {
                    return true;
                }
                let na: Vec<_> = pa.iter().filter(|&&(k, h, _, _)| k != 0 || !is_marker(h)).collect();
                let nb: Vec<_> = pb.iter().filter(|&&(k, h, _, _)| k != 0 || !is_marker(h)).collect();
                if na.is_empty() || na.len() != nb.len() {
                    return false;
                }
                for ((ka, ha, aa, ta), (kb, hb, ab, tb)) in na.iter().zip(&nb) {
                    if ka != kb || ha != hb || aa.len() != ab.len() {
                        return false;
                    }
                    for (&x, &y) in aa.iter().zip(ab) {
                        if !self.unify(x, y) {
                            return false;
                        }
                    }
                    match (ta, tb) {
                        (Some(x), Some(y)) => {
                            if !self.unify(*x, *y) {
                                return false;
                            }
                        }
                        (None, None) => {}
                        _ => return false,
                    }
                }
                true
            }
            _ => false,
        }
    }

    pub fn normalize(&mut self, ty: Ty) -> Ty {
        thread_local! {
            static CHECK_NORM_DEPTH: std::cell::Cell<u32> = const { std::cell::Cell::new(0) };
        }
        let d = CHECK_NORM_DEPTH.with(|c| c.get());
        if d > 48 {
            return ty;
        }
        let ty = self.shallow(ty);
        if self.world.tys.kind(ty) != K::Alias {
            return ty;
        }
        CHECK_NORM_DEPTH.with(|c| c.set(d + 1));
        let res = self.normalize_alias(ty);
        CHECK_NORM_DEPTH.with(|c| c.set(d));
        res
    }

    fn implicitly_sized(&self, receiver: Ty) -> bool {
        let index = self.world.tys.a(receiver);
        let mut owner = self.t.def;
        while owner != NONE && !matches!(self.world.kind(owner), DefKind::Mod | DefKind::Crate) {
            if self.world.relaxed_sized.contains(&(owner, index)) {
                return false;
            }
            if index == 0 && self.world.kind(owner) == DefKind::Trait {
                return self.world.bounds.get(&owner).is_some_and(|bounds| {
                    bounds
                        .iter()
                        .any(|(ty, bound, _)| receiver == *ty && self.world.path_eq(*bound, "core::marker::Sized"))
                });
            }
            owner = self.world.def_parent[owner as usize];
        }
        true
    }

    fn unconditional_blanket(&self, trait_def: u32, receiver: Ty) -> bool {
        let Some(&[imp]) = self.world.trait_impls.get(&trait_def).map(Vec::as_slice) else {
            return false;
        };
        let Some(&pattern) = self.world.impl_self.get(&imp) else {
            return false;
        };
        !self.is_ext(trait_def) && self.unconditional_pattern(imp, pattern, receiver)
    }

    fn unconditional_pattern(&self, imp: u32, pattern: Ty, receiver: Ty) -> bool {
        self.world.def_params[imp as usize] == 1
            && self.world.tys.kind(pattern) == K::Param
            && self.world.bounds.get(&imp).is_none_or(|bounds| {
                bounds.iter().all(|(subject, bound, _)| {
                    pattern == *subject && self.world.path_eq(*bound, "core::marker::Sized") && self.implicitly_sized(receiver)
                })
            })
            && self.world.proj_bounds.get(&imp).is_none_or(Vec::is_empty)
    }

    fn blanket_from_declared_bounds(&mut self, trait_def: u32, receiver: Ty) -> bool {
        if self.is_ext(trait_def) || self.world.def_params[trait_def as usize] != 1 {
            return false;
        }
        let param = self.world.tys.param(0);
        let candidates = self.world.trait_impls_for_owned(trait_def, receiver);
        let mut blanket = candidates
            .iter()
            .copied()
            .filter(|imp| self.world.impl_self.get(imp) == Some(&param));
        let Some(imp) = blanket.next() else { return false };
        if blanket.next().is_some()
            || self.world.def_params[imp as usize] != 1
            || self.world.proj_bounds.get(&imp).is_some_and(|bounds| !bounds.is_empty())
            || self.param_bounds(receiver).iter().any(|(td, _)| *td == trait_def)
        {
            return false;
        }
        let Some(bounds) = self.world.bounds.get(&imp).cloned() else {
            return false;
        };
        for (subject, bound, params) in bounds {
            let actual = self.world.tys.subst(subject, &[receiver]);
            if self.world.path_eq(bound, "core::marker::Sized") && actual == receiver && self.implicitly_sized(receiver) {
                continue;
            }
            let expected: Vec<_> = params.into_iter().map(|arg| self.world.tys.subst(arg, &[receiver])).collect();
            if !self
                .param_bounds(actual)
                .iter()
                .any(|(td, args)| *td == bound && args.get(1..) == Some(expected.as_slice()))
            {
                return false;
            }
        }
        true
    }

    fn normalize_alias(&mut self, ty: Ty) -> Ty {
        let assoc = self.world.tys.a(ty);
        let args = self.world.tys.args_small(ty);
        let parent = self.world.def_parent[assoc as usize];
        if !args.is_empty() && parent != NONE && self.world.name(assoc) == "Output" && self.world.name(parent) == "SliceIndex" {
            if self.kind_of(args[0]) == K::IntVar {
                self.unify(args[0], Tys::USIZE);
            }
            self.unify_range_intvar(args[0]);
        }
        let mut zonked = Vec::with_capacity(args.len());
        for &arg in &*args {
            zonked.push(self.resolve_vars(arg));
        }
        if !zonked.is_empty() && parent != NONE {
            let assoc_sym = self.world.def_name[assoc as usize];
            let is_into_iter_parent = self.world.lang_def("into_iter") == Some(parent)
                || self.world.path_eq(parent, "core::iter::traits::collect::IntoIterator")
                || self.world.path_eq(parent, "core::iter::IntoIterator");
            let iter_def = if is_into_iter_parent {
                self.world
                    .lang_def("iterator")
                    .or_else(|| self.world.path_def("core::iter::traits::iterator::Iterator"))
                    .or_else(|| self.world.path_def("core::iter::Iterator"))
            } else {
                None
            };
            let mut scope = self.t.def;
            while scope != NONE {
                if self.world.impl_self.get(&scope) == Some(&zonked[0])
                    && let Some((owner, params)) = self.world.impl_trait.get(&scope)
                    && *owner == parent
                    && params.as_slice() == &zonked[1..]
                    && let Some(&item) = self.world.impl_items.get(&(scope, assoc_sym))
                    && let value = self.world.def_ty[item as usize]
                    && !value.is_none()
                    && value != ty
                {
                    return self.normalize(value);
                }
                if let Some(list) = self.world.proj_bounds.get(&scope).cloned() {
                    for (param_ty, trait_def, sym, eq_ty) in list {
                        if param_ty == zonked[0] && sym == assoc_sym {
                            if trait_def == parent || iter_def == Some(trait_def) {
                                if zonked.len() > 1
                                    && self.world.def_params[trait_def as usize] as usize == zonked.len()
                                    && !zonked[1..].iter().any(|&arg| self.world.tys.has_infer(arg))
                                    && let Some(bounds) = self.world.bounds.get(&scope)
                                {
                                    let mut declared = bounds
                                        .iter()
                                        .filter(|(subject, td, _)| *subject == param_ty && *td == trait_def)
                                        .peekable();
                                    if declared.peek().is_some()
                                        && !declared.any(|(_, _, args)| args.is_empty() || args.as_slice() == &zonked[1..])
                                    {
                                        continue;
                                    }
                                }
                                return self.normalize(eq_ty);
                            }
                            let mut stack = vec![trait_def];
                            let mut visited = 0u32;
                            while let Some(cur) = stack.pop() {
                                if visited > 16 {
                                    break;
                                }
                                visited += 1;
                                for (st, _) in self.world.supertraits(cur, &[]) {
                                    if st == parent || iter_def == Some(st) {
                                        return self.normalize(eq_ty);
                                    }
                                    stack.push(st);
                                }
                            }
                        }
                    }
                }
                let next = self.world.def_parent[scope as usize];
                if next == scope {
                    break;
                }
                scope = next;
            }
            let self_param = self.world.tys.param(0);
            let mut trait_queue: Vec<(u32, Vec<Ty>)> = Vec::new();
            let mut scope = self.t.def;
            while scope != NONE {
                if self.world.kind(scope) == DefKind::Trait && zonked[0] == self_param {
                    let count = self.world.def_params[scope as usize].max(1);
                    let args: Vec<Ty> = (0..count).map(|i| self.world.tys.param(i)).collect();
                    trait_queue.push((scope, args));
                }
                if let Some(list) = self.world.bounds.get(&scope) {
                    for &(subject, b_trait, ref b_args) in list {
                        if subject == zonked[0] {
                            let mut fa = Vec::with_capacity(1 + b_args.len());
                            fa.push(zonked[0]);
                            fa.extend_from_slice(b_args);
                            trait_queue.push((b_trait, fa));
                        }
                    }
                }
                let next = self.world.def_parent[scope as usize];
                if next == scope {
                    break;
                }
                scope = next;
            }
            if self.world.tys.kind(zonked[0]) == K::Alias {
                let inner_assoc = self.world.tys.a(zonked[0]);
                let inner_args = self.world.tys.args_small(zonked[0]);
                if let Some(list) = self.world.bounds.get(&inner_assoc).cloned() {
                    for (_, b_trait, b_args) in list {
                        let mut fa = Vec::with_capacity(1 + b_args.len());
                        fa.push(zonked[0]);
                        for a in b_args {
                            fa.push(self.world.subst_ty(a, &inner_args));
                        }
                        trait_queue.push((b_trait, fa));
                    }
                }
            }
            if self.world.tys.kind(zonked[0]) == K::Adt && self.world.kind(self.world.tys.a(zonked[0])) == DefKind::Opaque {
                let opaque = self.world.tys.a(zonked[0]);
                self.world.load_ext_opaque_meta(opaque);
                let subst = self.world.tys.args_small(zonked[0]);
                if let Some(bounds) = self.world.opaque_bounds.get(&opaque).cloned() {
                    for (bound, args) in bounds {
                        let mut prefix = vec![zonked[0]];
                        prefix.extend(args.into_iter().map(|arg| self.world.subst_ty(arg, &subst)));
                        trait_queue.push((bound, prefix));
                    }
                }
            }
            let mut seen_traits: Vec<u32> = Vec::new();
            let mut qhead = 0usize;
            while qhead < trait_queue.len() && seen_traits.len() < 64 {
                let (cur_trait, cur_args) = trait_queue[qhead].clone();
                qhead += 1;
                if seen_traits.contains(&cur_trait) {
                    continue;
                }
                seen_traits.push(cur_trait);
                if let Some(plist) = self.world.proj_bounds.get(&cur_trait).cloned() {
                    for (param_ty, b_trait, b_sym, eq_ty) in plist {
                        if param_ty == self_param && b_sym == assoc_sym && (b_trait == parent || iter_def == Some(b_trait)) {
                            let sub = self.world.subst_ty(eq_ty, &cur_args);
                            if sub != ty && sub != self.world.tys.intern(K::Alias, assoc, 0, &zonked) {
                                return self.normalize(sub);
                            }
                        }
                    }
                }
                if let Some(blist) = self.world.bounds.get(&cur_trait).cloned() {
                    for (bty, super_def, bargs) in blist {
                        if bty == self_param && super_def != cur_trait && !seen_traits.contains(&super_def) {
                            let mut sargs = Vec::with_capacity(1 + bargs.len());
                            sargs.push(cur_args[0]);
                            for a in bargs {
                                sargs.push(self.world.subst_ty(a, &cur_args));
                            }
                            trait_queue.push((super_def, sargs));
                        }
                    }
                }
            }
        }
        if zonked.is_empty() {
            return ty;
        }
        let head_k = self.world.tys.kind(zonked[0]);
        if matches!(head_k, K::Adt | K::Alias) && self.world.tys.has_param(zonked[0]) {
            let mut scope = self.t.def;
            while scope != NONE {
                if self.world.bounds.get(&scope).is_some_and(|bounds| {
                    bounds
                        .iter()
                        .any(|(subject, bound, args)| *subject == zonked[0] && *bound == parent && args.as_slice() == &zonked[1..])
                }) {
                    return self.world.tys.intern(K::Alias, assoc, 0, &zonked);
                }
                let next = self.world.def_parent[scope as usize];
                if next == scope || matches!(self.world.kind(next), DefKind::Mod | DefKind::Crate) {
                    break;
                }
                scope = next;
            }
        }
        let is_fut_trait = self.world.lang_def("future_trait") == Some(parent)
            || self.world.path_eq(parent, "core::future::future::Future")
            || self.world.path_eq(parent, "core::future::Future");
        let is_into_fut_trait = self.world.lang_def("into_future") == Some(parent)
            || self.world.path_eq(parent, "core::future::into_future::IntoFuture")
            || self.world.path_eq(parent, "core::future::IntoFuture");
        if (is_fut_trait || is_into_fut_trait) && self.world.name(assoc) == "Output" {
            let h = self.normalize(zonked[0]);
            let hk = self.world.tys.kind(h);
            let can_unwrap = hk.is_ref()
                || hk == K::Closure
                || (hk == K::Adt && {
                    let hp = self.world.path_small(self.world.tys.a(h));
                    hp.ends_with("::Pin")
                        || self.world.lang_def("owned_box") == Some(self.world.tys.a(h))
                        || hp == "core::future::poll_fn::PollFn"
                        || hp == "core::future::ready::Ready"
                        || self.world.tys.coroutine_defs.contains(&self.world.tys.a(h))
                });
            if can_unwrap
                && let Some(out) = self.future_output_of(h)
                && out != ty
            {
                return self.normalize(out);
            }
        }
        if is_into_fut_trait && self.world.name(assoc) == "IntoFuture" {
            let h = self.normalize(zonked[0]);
            let hk = self.world.tys.kind(h);
            if hk == K::Param {
                let fut_def = self
                    .world
                    .lang_def("future_trait")
                    .or_else(|| self.world.path_def("core::future::future::Future"))
                    .or_else(|| self.world.path_def("core::future::Future"));
                if let Some(fd) = fut_def {
                    let mut scope = self.t.def;
                    while scope != NONE {
                        if let Some(list) = self.world.bounds.get(&scope)
                            && list.iter().any(|(pty, td, _)| *pty == h && *td == fd)
                        {
                            return h;
                        }
                        if let Some(list) = self.world.proj_bounds.get(&scope)
                            && list.iter().any(|(pty, td, _, _)| *pty == h && *td == fd)
                        {
                            return h;
                        }
                        let next = self.world.def_parent[scope as usize];
                        if next == scope {
                            break;
                        }
                        scope = next;
                    }
                }
            } else if hk.is_ref()
                || hk == K::Closure
                || (hk == K::Adt && {
                    let hp = self.world.path_small(self.world.tys.a(h));
                    hp.ends_with("::Pin")
                        || self.world.lang_def("owned_box") == Some(self.world.tys.a(h))
                        || hp == "core::future::poll_fn::PollFn"
                        || hp == "core::future::ready::Ready"
                        || self.world.tys.coroutine_defs.contains(&self.world.tys.a(h))
                })
            {
                return h;
            }
        }
        let is_iter_item = self.world.name(assoc) == "Item"
            && (self.world.lang_def("iterator") == Some(parent)
                || self.world.lang_def("into_iter") == Some(parent)
                || self.world.path_eq(parent, "core::iter::traits::iterator::Iterator")
                || self.world.path_eq(parent, "core::iter::traits::collect::IntoIterator")
                || self.world.path_eq(parent, "core::iter::Iterator")
                || self.world.path_eq(parent, "core::iter::IntoIterator"));
        if head_k == K::Alias {
            let inner_assoc = self.world.tys.a(zonked[0]);
            let inner_parent = self.world.def_parent[inner_assoc as usize];
            let inner_args = self.world.tys.args_of(zonked[0]).to_vec();
            if is_iter_item
                && self.world.name(inner_assoc) == "IntoIter"
                && (self.world.lang_def("into_iter") == Some(inner_parent)
                    || self.world.path_eq(inner_parent, "core::iter::traits::collect::IntoIterator"))
                && let Some(into_item) = self.world.trait_assoc_def(inner_parent, "Item")
            {
                let alias = self.world.tys.intern(K::Alias, into_item, 0, &inner_args);
                if alias != ty {
                    return self.normalize(alias);
                }
            }
            let assoc_sym = self.world.def_name[assoc as usize];
            let assoc_name = self.world.name(assoc).to_string();
            let trait_matches_parent = |world: &mut World, b_trait: u32, target: u32| -> bool {
                if b_trait == target {
                    return true;
                }
                let mut stack = vec![b_trait];
                let mut visited = 0u32;
                while let Some(cur) = stack.pop() {
                    if visited > 16 {
                        break;
                    }
                    visited += 1;
                    for (st, _) in world.supertraits(cur, &[]) {
                        if st == target {
                            return true;
                        }
                        stack.push(st);
                    }
                }
                false
            };
            if let Some(plist) = self.world.proj_bounds.get(&inner_assoc).cloned() {
                for (_, b_trait, b_sym, eq_ty) in plist {
                    if b_sym == assoc_sym && trait_matches_parent(self.world, b_trait, parent) {
                        let sub = self.world.subst_ty(eq_ty, &inner_args);
                        if sub != ty {
                            return self.normalize(sub);
                        }
                    }
                }
            }
            self.world.load_ext_opaque_meta(inner_assoc);
            if let Some(olist) = self.world.opaque_proj.get(&inner_assoc).cloned() {
                for (b_trait, b_sym, eq_ty) in olist {
                    if b_sym == assoc_sym && trait_matches_parent(self.world, b_trait, parent) {
                        let sub = self.world.subst_ty(eq_ty, &inner_args);
                        if sub != ty {
                            return self.normalize(sub);
                        }
                    }
                }
            }
            for &proj_owner in &[inner_assoc, inner_parent] {
                if proj_owner == NONE {
                    continue;
                }
                let ext_projs = self.world.ext_def_projections(proj_owner);
                for (trait_hash, pname, pred_args, term_ty) in ext_projs.iter() {
                    if pname != &assoc_name {
                        continue;
                    }
                    if proj_owner == inner_parent {
                        let head_matches = pred_args
                            .first()
                            .is_some_and(|&p0| self.world.tys.kind(p0) == K::Alias && self.world.tys.a(p0) == inner_assoc);
                        if !head_matches {
                            continue;
                        }
                    }
                    let Some(b_trait) = self.world.def_for_hash(*trait_hash) else {
                        continue;
                    };
                    if trait_matches_parent(self.world, b_trait, parent) {
                        let sub = self.world.subst_ty(*term_ty, &inner_args);
                        if sub != ty {
                            return self.normalize(sub);
                        }
                    }
                }
            }
            return ty;
        }
        if head_k == K::Adt {
            let adt = self.world.tys.a(zonked[0]);
            if self.world.kind(adt) == DefKind::Opaque {
                self.world.load_ext_opaque_meta(adt);
                let assoc_sym = self.world.def_name[assoc as usize];
                let oargs = self.world.tys.args_of(zonked[0]).to_vec();
                let is_into_iter_parent = self.world.lang_def("into_iter") == Some(parent)
                    || self.world.path_eq(parent, "core::iter::traits::collect::IntoIterator")
                    || self.world.path_eq(parent, "core::iter::IntoIterator");
                let iter_def = if is_into_iter_parent {
                    self.world
                        .lang_def("iterator")
                        .or_else(|| self.world.path_def("core::iter::traits::iterator::Iterator"))
                        .or_else(|| self.world.path_def("core::iter::Iterator"))
                } else {
                    None
                };
                if let Some(olist) = self.world.opaque_proj.get(&adt).cloned() {
                    for (b_trait, b_sym, eq_ty) in olist {
                        if b_sym == assoc_sym {
                            let mut matches_parent = b_trait == parent || iter_def == Some(b_trait);
                            if !matches_parent {
                                let mut stack = vec![b_trait];
                                let mut visited = 0u32;
                                while let Some(cur) = stack.pop() {
                                    if visited > 16 {
                                        break;
                                    }
                                    visited += 1;
                                    for (st, _) in self.world.supertraits(cur, &[]) {
                                        if st == parent || iter_def == Some(st) {
                                            matches_parent = true;
                                            break;
                                        }
                                        stack.push(st);
                                    }
                                    if matches_parent {
                                        break;
                                    }
                                }
                            }
                            if matches_parent {
                                let sub = self.world.subst_ty(eq_ty, &oargs);
                                if sub != ty {
                                    return self.normalize(sub);
                                }
                            }
                        }
                    }
                }
            }
        }
        if head_k.is_infer() && self.world.name(assoc) == "Output" && self.world.name(parent) == "SliceIndex" && zonked.len() >= 2 {
            let tk = self.world.tys.kind(zonked[1]);
            if tk == K::Str {
                return Tys::STR;
            }
        }
        if head_k.is_infer() || head_k == K::Error {
            return ty;
        }
        if zonked.len() > 1 && zonked[1..].iter().any(|&a| self.world.tys.kind(a) == K::Var) {
            let defer = matches!(self.world.name(parent), "TryInto" | "TryFrom") || {
                let mut matching = 0usize;
                let mut var_conflict = false;
                for &imp in &*self.world.trait_impls_for_owned(parent, zonked[0]) {
                    let Some(impl_self) = self.world.impl_self.get(&imp).copied() else {
                        continue;
                    };
                    let mut binds = Vec::new();
                    if !self.world.match_ty(impl_self, zonked[0], &mut binds) {
                        continue;
                    }
                    matching += 1;
                    if matching > 1 {
                        break;
                    }
                    if let Some((_, impl_args)) = self.world.impl_trait.get(&imp)
                        && impl_args.len() + 1 == zonked.len()
                    {
                        for (&ia, &za) in impl_args.iter().zip(&zonked[1..]) {
                            if self.world.tys.kind(za) == K::Var
                                && (self.world.tys.kind(ia) != K::Param
                                    || binds.get(self.world.tys.a(ia) as usize).is_some_and(|b| !b.is_none()))
                            {
                                var_conflict = true;
                                break;
                            }
                        }
                    } else {
                        var_conflict = true;
                    }
                }
                matching > 1 || var_conflict
            };
            if defer {
                return ty;
            }
        }
        if head_k.is_ref()
            && self.world.tys.kind(self.world.tys.inner(zonked[0])) == K::Param
            && self.world.path_eq(parent, "core::iter::traits::collect::IntoIterator")
            && self.param_bounds(zonked[0]).iter().any(|(bound, _)| *bound == parent)
        {
            return self.world.tys.intern(K::Alias, assoc, 0, &zonked);
        }
        if head_k == K::Param
            && zonked.len() == 1
            && let Some(found) = self.blanket_projection(parent, assoc, zonked[0])
            && found != ty
        {
            return self.normalize(found);
        }
        if head_k == K::Param
            && (zonked.len() != 1
                || !(self.unconditional_blanket(parent, zonked[0]) || self.blanket_from_declared_bounds(parent, zonked[0])))
        {
            return ty;
        }
        if head_k == K::Adt
            && zonked.len() == 1
            && self.world.tys.has_param(zonked[0])
            && let Some(item) = self.local_callable_projection(assoc, parent, zonked[0])
        {
            return item;
        }
        if let &[source, target] = zonked.as_slice()
            && self.world.name(assoc) == "Error"
            && self.world.path_eq(parent, "core::convert::TryInto")
            && let Some(convert) = self.world.path_def("core::convert::TryFrom")
            && let Some(error) = self.world.trait_assoc_ty(convert, "Error")
            && let Some(found) = self.world.normalize_assoc(error, &[target, source])
            && found != ty
        {
            return self.normalize(found);
        }
        match self.world.normalize_assoc(assoc, &zonked) {
            Some(found) => {
                if self.world.tys.kind(found) == K::Alias && found != ty {
                    self.normalize(found)
                } else {
                    found
                }
            }
            None => {
                if head_k == K::Adt
                    && zonked.iter().any(|&arg| self.world.tys.has_infer(arg))
                    && self.world.trait_impls_by_adt.contains_key(&(parent, self.world.tys.a(zonked[0])))
                {
                    let snapshot = self.snapshot();
                    if self.unify_unique_trait_impl(parent, &zonked).is_ok() {
                        let resolved = zonked.iter().map(|&arg| self.resolve_vars(arg)).collect::<Vec<_>>();
                        if resolved != zonked
                            && let Some(value) = self.world.normalize_assoc(assoc, &resolved)
                            && value != ty
                        {
                            return self.normalize(value);
                        }
                    }
                    self.rollback(snapshot);
                }
                if is_iter_item
                    && let Some(item) = self.iter_item_ty(zonked[0], 0)
                    && item != ty
                {
                    return self.normalize(item);
                }
                if head_k == K::Adt
                    && zonked.len() == 1
                    && self.world.tys.has_param(zonked[0])
                    && let Some(found) = self.blanket_projection(parent, assoc, zonked[0])
                    && found != ty
                {
                    return self.normalize(found);
                }
                if let Some(found) = self.normalize_alias_fallback(assoc, parent, &zonked)
                    && found != ty
                {
                    return self.normalize(found);
                }
                ty
            }
        }
    }

    fn blanket_projection(&mut self, parent: u32, assoc: u32, receiver: Ty) -> Option<Ty> {
        let hash = *self.world.def_hash.get(&parent)?;
        let mut result = None;
        for &(rec, row, blanket) in self.world.impl_rows_for(hash, receiver).iter() {
            if !blanket {
                continue;
            }
            let Some(entry) = self.world.impl_self_and_args(rec, row) else {
                continue;
            };
            let (imp, pattern, _) = *entry;
            if self.world.tys.kind(pattern) != K::Param {
                continue;
            }
            let projections = self.world.ext_def_projections(imp);
            let [(bound, name, inputs, output)] = projections.as_ref() else {
                continue;
            };
            if inputs.as_slice() != [pattern] || *bound == hash || !self.world.tys.has_param(*output) {
                continue;
            }
            let Some(tr) = self.world.def_for_hash(*bound) else { continue };
            let Some(item) = self.world.trait_assoc_def(tr, name) else {
                continue;
            };
            let projection = self.world.tys.intern(K::Alias, item, 0, &[receiver]);
            let value = self.resolve_vars(projection);
            let mut binds = Vec::new();
            if value == projection
                || !self.world.match_ty(pattern, receiver, &mut binds)
                || !self.world.match_ty(*output, value, &mut binds)
                || binds.len() != self.world.def_params[imp as usize] as usize
                || binds.iter().any(|t| t.is_none())
            {
                continue;
            }
            let name = self.world.name(assoc).to_owned();
            let projected = self.world.impl_assoc_type((rec, row), &name, &binds)?;
            if result.is_some_and(|prior| prior != projected) {
                return None;
            }
            result = Some(projected);
        }
        result
    }

    fn local_callable_projection(&mut self, assoc: u32, parent: u32, receiver: Ty) -> Option<Ty> {
        let name = self.world.def_name[assoc as usize];
        for &imp in &*self.world.trait_impls_for_owned(parent, receiver) {
            let Some(&item) = self.world.impl_items.get(&(imp, name)) else {
                continue;
            };
            let Some(&pattern) = self.world.impl_self.get(&imp) else { continue };
            if self.world.tys.kind(pattern) != K::Adt || self.world.tys.a(pattern) != self.world.tys.a(receiver) {
                continue;
            }
            let count = self.world.def_params[imp as usize] as usize;
            let mut binds = Vec::new();
            if !self.world.match_ty(pattern, receiver, &mut binds) || binds.len() > count {
                continue;
            }
            binds.resize(count, Ty::NONE);
            if binds.iter().all(|t| !t.is_none()) {
                continue;
            }
            let snapshot = self.snapshot();
            let binds: Vec<Ty> = binds
                .into_iter()
                .map(|ty| if ty.is_none() { self.fresh(K::Var) } else { ty })
                .collect();
            let mut result = None;
            for (subject, bound, args) in self.world.bounds.get(&imp).cloned().unwrap_or_default() {
                if self.world.tys.kind(subject) != K::Param || self.fn_trait_kind(bound).is_none() {
                    continue;
                }
                let callable = self.world.tys.subst(subject, &binds);
                if let [inputs, output] = args.as_slice()
                    && let Some((_, params, ret)) = self.param_fn_bound(self.t.def, callable)
                {
                    let expected = self.world.tys.subst(*output, &binds);
                    let expected_params = self.world.tys.subst(*inputs, &binds);
                    let params = self.world.tys.tuple(&params);
                    if !self.unify(expected_params, params) || !self.unify(expected, ret) {
                        result = None;
                        break;
                    }
                    let raw = self.world.def_ty[item as usize];
                    if !raw.is_none() {
                        let projected = self.world.tys.subst(raw, &binds);
                        let projected = self.resolve_vars(projected);
                        if !self.has_unresolved(projected) {
                            result = Some(projected);
                        }
                    }
                }
            }
            self.rollback(snapshot);
            if result.is_some() {
                return result;
            }
        }
        None
    }

    fn int_from_lossless(dst: K, src: K) -> bool {
        if dst == src {
            return true;
        }
        matches!(
            (src, dst),
            (
                K::U8,
                K::U16 | K::U32 | K::U64 | K::U128 | K::Usize | K::I16 | K::I32 | K::I64 | K::I128 | K::Isize
            ) | (K::U16, K::U32 | K::U64 | K::U128 | K::Usize | K::I32 | K::I64 | K::I128)
                | (K::U32, K::U64 | K::U128 | K::I64 | K::I128)
                | (K::U64, K::U128 | K::I128)
                | (K::I8, K::I16 | K::I32 | K::I64 | K::I128 | K::Isize)
                | (K::I16, K::I32 | K::I64 | K::I128 | K::Isize)
                | (K::I32, K::I64 | K::I128)
                | (K::I64, K::I128)
                | (
                    K::Bool,
                    K::U8 | K::U16 | K::U32 | K::U64 | K::U128 | K::Usize | K::I8 | K::I16 | K::I32 | K::I64 | K::I128 | K::Isize
                )
        )
    }

    fn normalize_alias_fallback(&mut self, assoc: u32, parent: u32, zonked: &[Ty]) -> Option<Ty> {
        if zonked.is_empty() || parent == NONE {
            if parent == NONE && self.world.name(assoc) == "Output" && zonked.len() >= 2 {
                let tk = self.world.tys.kind(zonked[1]);
                if tk == K::Str {
                    return Some(Tys::STR);
                } else if matches!(tk, K::Slice | K::Array) {
                    let elem = self.world.tys.inner(zonked[1]);
                    let ik = self.world.tys.kind(zonked[0]);
                    if ik == K::Usize || ik == K::IntVar {
                        return Some(elem);
                    }
                    if ik == K::Adt
                        && matches!(
                            self.world.name(self.world.tys.a(zonked[0])),
                            "Range" | "RangeFrom" | "RangeTo" | "RangeFull" | "RangeInclusive" | "RangeToInclusive"
                        )
                    {
                        return Some(self.world.tys.slice(elem));
                    }
                }
            }
            return None;
        }
        let self_ty = zonked[0];
        let assoc_sym = self.world.def_name[assoc as usize];
        let assoc_name = self.world.name(assoc).to_string();
        let parent_name = self.world.name(parent).to_string();
        if zonked.len() == 1 {
            let mut scope = self.t.def;
            while scope != NONE {
                if self.world.kind(scope) == DefKind::Impl
                    && let Some((imp_trait, _)) = self.world.impl_trait.get(&scope)
                    && *imp_trait == parent
                    && let Some(&imp_self) = self.world.impl_self.get(&scope)
                {
                    let mut binds = Vec::new();
                    if self.world.match_ty(imp_self, self_ty, &mut binds)
                        && let Some(&item) = self.world.impl_items.get(&(scope, assoc_sym))
                    {
                        let raw = self.world.def_ty[item as usize];
                        if !raw.is_none() {
                            let count = self.world.def_params[scope as usize] as usize;
                            for bind in &mut binds {
                                if bind.is_none() {
                                    *bind = Tys::REGION;
                                }
                            }
                            if binds.len() <= count {
                                binds.resize(count, Tys::REGION);
                                return Some(self.world.tys.subst(raw, &binds));
                            }
                        }
                    }
                }
                let next = self.world.def_parent[scope as usize];
                if next == scope {
                    break;
                }
                scope = next;
            }
            let mut unique: Option<Ty> = None;
            let mut ambiguous = false;
            for &imp in &*self.world.trait_impls_for_owned(parent, self_ty) {
                let Some(impl_self) = self.world.impl_self.get(&imp).copied() else {
                    continue;
                };
                if self.world.tys.kind(impl_self) == K::Param {
                    continue;
                }
                let mut binds = Vec::new();
                if !self.world.match_ty(impl_self, self_ty, &mut binds) {
                    continue;
                }
                if let Some(sub) = self.world.local_assoc_value(imp, assoc_sym, binds, &[]) {
                    match unique {
                        None => unique = Some(sub),
                        Some(prev) if prev == sub => {}
                        Some(_) => {
                            ambiguous = true;
                            break;
                        }
                    }
                }
            }
            if !ambiguous && let Some(u) = unique {
                return Some(u);
            }
        }
        if assoc_name == "Error" && matches!(parent_name.as_str(), "TryFrom" | "TryInto") {
            let (dst, src) = if zonked.len() >= 2 {
                if parent_name == "TryFrom" {
                    (zonked[0], zonked[1])
                } else {
                    (zonked[1], zonked[0])
                }
            } else {
                (zonked[0], Ty::NONE)
            };
            let dk = self.world.tys.kind(dst);
            if !src.is_none() {
                let sk = self.world.tys.kind(src);
                if dk.is_int() && (sk.is_int() || sk == K::Bool) {
                    if Self::int_from_lossless(dk, sk) {
                        if let Some(d) = self.world.path_def("core::convert::Infallible") {
                            return Some(self.world.tys.adt(d, &[]));
                        }
                    } else if let Some(d) = self
                        .world
                        .path_def("core::num::error::TryFromIntError")
                        .or_else(|| self.world.path_def("core::num::TryFromIntError"))
                    {
                        return Some(self.world.tys.adt(d, &[]));
                    }
                }
                if dk == K::Array
                    && sk.is_ref()
                    && self.world.tys.kind(self.world.tys.inner(src)) == K::Slice
                    && let Some(d) = self.world.path_def("core::array::TryFromSliceError")
                {
                    return Some(self.world.tys.adt(d, &[]));
                }
            } else if dk.is_int()
                && let Some(d) = self
                    .world
                    .path_def("core::num::error::TryFromIntError")
                    .or_else(|| self.world.path_def("core::num::TryFromIntError"))
            {
                return Some(self.world.tys.adt(d, &[]));
            }
        }
        if assoc_name == "Output" && matches!(parent_name.as_str(), "Index" | "IndexMut") {
            let sk = self.world.tys.kind(self_ty);
            if sk == K::Adt {
                let adt = self.world.tys.a(self_ty);
                let aname = self.world.name(adt);
                let aargs = self.world.tys.args_of(self_ty);
                if matches!(aname, "BTreeMap" | "HashMap") && aargs.len() >= 2 {
                    return Some(aargs[1]);
                }
                if matches!(aname, "Vec" | "VecDeque") && !aargs.is_empty() {
                    return Some(aargs[0]);
                }
                if aname == "String" {
                    return Some(Tys::STR);
                }
            } else if sk == K::Str {
                return Some(Tys::STR);
            } else if matches!(sk, K::Slice | K::Array) {
                let elem = self.world.tys.inner(self_ty);
                if zonked.len() >= 2 {
                    let idx_k = self.world.tys.kind(zonked[1]);
                    if idx_k == K::Usize || idx_k == K::IntVar {
                        return Some(elem);
                    }
                    if idx_k == K::Adt
                        && matches!(
                            self.world.name(self.world.tys.a(zonked[1])),
                            "Range" | "RangeFrom" | "RangeTo" | "RangeFull" | "RangeInclusive" | "RangeToInclusive"
                        )
                    {
                        return Some(self.world.tys.slice(elem));
                    }
                }
            }
        }
        if assoc_name == "Output"
            && (parent_name == "SliceIndex"
                || self.world.path_eq(parent, "core::slice::index::SliceIndex")
                || self.world.path_eq(parent, "core::slice::SliceIndex"))
            && zonked.len() >= 2
        {
            let idx_ty = zonked[0];
            let target_ty = zonked[1];
            let tk = self.world.tys.kind(target_ty);
            let ik = self.world.tys.kind(idx_ty);
            if tk == K::Str {
                return Some(Tys::STR);
            } else if matches!(tk, K::Slice | K::Array) {
                let elem = self.world.tys.inner(target_ty);
                if ik == K::Usize || ik == K::IntVar {
                    return Some(elem);
                }
                if ik == K::Adt
                    && matches!(
                        self.world.name(self.world.tys.a(idx_ty)),
                        "Range" | "RangeFrom" | "RangeTo" | "RangeFull" | "RangeInclusive" | "RangeToInclusive"
                    )
                {
                    return Some(self.world.tys.slice(elem));
                }
            }
        }
        if assoc_name == "Err" && parent_name == "FromStr" {
            let sk = self.world.tys.kind(self_ty);
            if sk.is_int()
                && let Some(d) = self
                    .world
                    .path_def("core::num::error::ParseIntError")
                    .or_else(|| self.world.path_def("core::num::ParseIntError"))
            {
                return Some(self.world.tys.adt(d, &[]));
            }
            if sk.is_float()
                && let Some(d) = self
                    .world
                    .path_def("core::num::dec2flt::ParseFloatError")
                    .or_else(|| self.world.path_def("core::num::ParseFloatError"))
            {
                return Some(self.world.tys.adt(d, &[]));
            }
        }
        None
    }

    fn augment_trait_alias_ty(&mut self, trait_def: u32, generic: &[Ty], ty: Ty, depth: u32) -> Ty {
        if depth > 16 || trait_def == NONE || generic.len() < 2 || !self.world.tys.has_alias(ty) {
            return ty;
        }
        let ty = self.shallow(ty);
        match self.world.tys.kind(ty) {
            K::Alias => {
                let assoc = self.world.tys.a(ty);
                let args = self.world.tys.args_of(ty).to_vec();
                if self.world.def_parent[assoc as usize] == trait_def && args.len() == 1 {
                    let tname = self.world.name(trait_def);
                    if matches!(tname, "TryFrom" | "TryInto" | "Index" | "IndexMut") {
                        let new_alias = self.world.tys.intern(K::Alias, assoc, 0, &[args[0], generic[1]]);
                        return self.normalize(new_alias);
                    }
                }
                self.normalize(ty)
            }
            K::Ref | K::RefMut | K::Ptr | K::PtrMut | K::Slice | K::Array => {
                let old = self.world.tys.inner(ty);
                let next = self.augment_trait_alias_ty(trait_def, generic, old, depth + 1);
                if next == old {
                    ty
                } else {
                    let b = self.world.tys.b(ty);
                    self.world.tys.intern(self.world.tys.kind(ty), next.0, b, &[])
                }
            }
            K::Adt | K::Tuple => {
                let count = self.world.tys.args_of(ty).len();
                let mut changed = false;
                let mut out = Vec::with_capacity(count);
                for i in 0..count {
                    let old = self.world.tys.arg(ty, i);
                    let next = self.augment_trait_alias_ty(trait_def, generic, old, depth + 1);
                    changed |= next != old;
                    out.push(next);
                }
                if !changed {
                    ty
                } else {
                    let (a, b) = (self.world.tys.a(ty), self.world.tys.b(ty));
                    self.world.tys.intern(self.world.tys.kind(ty), a, b, &out)
                }
            }
            _ => ty,
        }
    }

    pub fn resolve_vars(&mut self, ty: Ty) -> Ty {
        self.resolve_vars_depth(ty, 0)
    }

    fn resolve_vars_depth(&mut self, ty: Ty, depth: u32) -> Ty {
        if depth > 64 || !self.world.tys.has_infer_or_alias(ty) {
            return ty;
        }
        let ty = self.shallow(ty);
        if !self.world.tys.has_infer_or_alias(ty) {
            return ty;
        }
        let ty = if self.world.tys.kind(ty) == K::Alias {
            self.normalize(ty)
        } else {
            ty
        };
        let kind = self.world.tys.kind(ty);
        match kind {
            K::Var | K::IntVar | K::FloatVar => ty,
            K::Ref | K::RefMut | K::Ptr | K::PtrMut | K::Slice | K::Array => {
                let old_inner = self.world.tys.inner(ty);
                let inner = self.resolve_vars_depth(old_inner, depth + 1);
                if inner == old_inner {
                    return ty;
                }
                let b = self.world.tys.b(ty);
                self.world.tys.intern(kind, inner.0, b, &[])
            }
            K::ArrayConst => {
                let old_inner = self.world.tys.inner(ty);
                let old_len = Ty(self.world.tys.b(ty));
                let inner = self.resolve_vars_depth(old_inner, depth + 1);
                let len = self.resolve_vars_depth(old_len, depth + 1);
                if inner == old_inner && len == old_len {
                    return ty;
                }
                self.world.tys.array_const(inner, len)
            }
            K::ConstExpr => {
                let count = self.world.tys.args_of(ty).len();
                let (a, b) = (self.world.tys.a(ty), self.world.tys.b(ty));
                let mut out = Vec::with_capacity(count);
                let mut changed = false;
                for index in 0..count {
                    let arg = self.world.tys.arg(ty, index);
                    let r = self.resolve_vars_depth(arg, depth + 1);
                    changed |= r != arg;
                    out.push(r);
                }
                if !changed {
                    return ty;
                }
                let rebuilt = self.world.tys.const_expr(a, b, &out);
                self.world.normalize_deep(rebuilt)
            }
            K::Adt | K::FnDef | K::Tuple | K::FnPtr | K::Closure | K::Alias => {
                let count = self.world.tys.args_of(ty).len();
                if count == 0 {
                    return ty;
                }
                let (a, b) = (self.world.tys.a(ty), self.world.tys.b(ty));
                let rebuilt = if count <= 8 {
                    let mut buf = [Ty::NONE; 8];
                    for (index, slot) in buf.iter_mut().enumerate().take(count) {
                        let arg = self.world.tys.arg(ty, index);
                        *slot = self.resolve_vars_depth(arg, depth + 1);
                    }
                    self.world.tys.intern(kind, a, b, &buf[..count])
                } else {
                    let mut out = Vec::with_capacity(count);
                    for index in 0..count {
                        let arg = self.world.tys.arg(ty, index);
                        out.push(self.resolve_vars_depth(arg, depth + 1));
                    }
                    self.world.tys.intern(kind, a, b, &out)
                };
                if kind == K::Alias && rebuilt != ty {
                    let norm = self.normalize(rebuilt);
                    if norm != rebuilt {
                        return self.resolve_vars_depth(norm, depth + 1);
                    }
                }
                rebuilt
            }
            K::Dyn => {
                let mut predicates = self.world.dyn_preds_of(self.world.tys.a(ty)).expect("object predicates").to_vec();
                let mut changed = false;
                for (_, _, args, term) in &mut predicates {
                    for arg in args.iter_mut().chain(term) {
                        let resolved = self.resolve_vars_depth(*arg, depth + 1);
                        changed |= resolved != *arg;
                        arg.clone_from(&resolved);
                    }
                }
                if changed { self.world.intern_dyn(predicates) } else { ty }
            }
            _ => ty,
        }
    }

    pub fn zonk(&mut self, ty: Ty) -> Ty {
        if !self.world.tys.has_infer_or_alias(ty) {
            return ty;
        }
        thread_local! {
            static ZONK_DEPTH: std::cell::Cell<u32> = const { std::cell::Cell::new(0) };
        }
        let d = ZONK_DEPTH.with(|c| c.get());
        if d > 64 {
            return ty;
        }
        ZONK_DEPTH.with(|c| c.set(d + 1));
        let res = self.zonk_inner(ty);
        ZONK_DEPTH.with(|c| c.set(d));
        res
    }

    fn zonk_inner(&mut self, ty: Ty) -> Ty {
        let ty = self.shallow(ty);
        if !self.world.tys.has_infer_or_alias(ty) {
            return ty;
        }
        let ty = if self.world.tys.kind(ty) == K::Alias {
            self.normalize(ty)
        } else {
            ty
        };
        let kind = self.world.tys.kind(ty);
        match kind {
            K::Var => ty,
            K::IntVar => Tys::I32,
            K::FloatVar => Tys::F64,
            K::Ref | K::RefMut | K::Ptr | K::PtrMut | K::Slice | K::Array => {
                let old_inner = self.world.tys.inner(ty);
                let inner = self.zonk(old_inner);
                if inner == old_inner {
                    return ty;
                }
                let b = self.world.tys.b(ty);
                self.world.tys.intern(kind, inner.0, b, &[])
            }
            K::ArrayConst => {
                let old_inner = self.world.tys.inner(ty);
                let old_len = Ty(self.world.tys.b(ty));
                let inner = self.zonk(old_inner);
                let len = self.zonk(old_len);
                if inner == old_inner && len == old_len {
                    return ty;
                }
                self.world.tys.array_const(inner, len)
            }
            K::ConstExpr => {
                let count = self.world.tys.args_of(ty).len();
                let (a, b) = (self.world.tys.a(ty), self.world.tys.b(ty));
                let mut out = Vec::with_capacity(count);
                let mut changed = false;
                for index in 0..count {
                    let arg = self.world.tys.arg(ty, index);
                    let z = self.zonk(arg);
                    changed |= z != arg;
                    out.push(z);
                }
                let rebuilt = if changed { self.world.tys.const_expr(a, b, &out) } else { ty };
                self.world.normalize_deep(rebuilt)
            }
            K::Adt | K::FnDef | K::Tuple | K::FnPtr | K::Closure | K::Alias => {
                let count = self.world.tys.args_of(ty).len();
                if count == 0 {
                    return ty;
                }
                let (a, b) = (self.world.tys.a(ty), self.world.tys.b(ty));
                let rebuilt = if count <= 8 {
                    let mut buf = [Ty::NONE; 8];
                    let mut changed = false;
                    for (index, slot) in buf.iter_mut().enumerate().take(count) {
                        let arg = self.world.tys.arg(ty, index);
                        let z = self.zonk(arg);
                        if z != arg {
                            changed = true;
                        }
                        *slot = z;
                    }
                    if !changed {
                        ty
                    } else {
                        self.world.tys.intern(kind, a, b, &buf[..count])
                    }
                } else {
                    let mut out = Vec::with_capacity(count);
                    let mut changed = false;
                    for index in 0..count {
                        let arg = self.world.tys.arg(ty, index);
                        let z = self.zonk(arg);
                        if z != arg {
                            changed = true;
                        }
                        out.push(z);
                    }
                    if !changed { ty } else { self.world.tys.intern(kind, a, b, &out) }
                };
                if kind == K::Alias && rebuilt != ty {
                    let norm = self.normalize(rebuilt);
                    if norm != rebuilt {
                        return self.zonk(norm);
                    }
                }
                rebuilt
            }
            K::Dyn => {
                let dyn_id = self.world.tys.a(ty);
                let preds = self.world.dyn_preds_of(dyn_id).expect("dyn preds").to_vec();
                let mut changed = false;
                let mut new_preds = Vec::with_capacity(preds.len());
                for (pkind, pdef_hash, pargs, term) in preds {
                    let mut new_pargs = Vec::with_capacity(pargs.len());
                    for a in pargs {
                        let na = self.zonk(a);
                        if na != a {
                            changed = true;
                        }
                        new_pargs.push(na);
                    }
                    let new_term = term.map(|t| {
                        let nt = self.zonk(t);
                        if nt != t {
                            changed = true;
                        }
                        nt
                    });
                    new_preds.push((pkind, pdef_hash, new_pargs, new_term));
                }
                if !changed {
                    return ty;
                }
                self.world.intern_dyn(new_preds)
            }
            _ => ty,
        }
    }

    fn name(&self, ty: Ty) -> String {
        self.world.ty_name(ty)
    }

    fn mismatch<X>(&mut self, node: u32, expected: Ty, found: Ty) -> R<X> {
        let expected = self.zonk(expected);
        let found = self.zonk(found);
        type_error(
            format!("mismatched types: expected {}, found {}", self.name(expected), self.name(found)),
            node,
        )
    }

    fn sym(&mut self, text: &str) -> u32 {
        self.world.syms.intern(text)
    }

    fn front_strict() -> bool {
        static STRICT: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
        *STRICT.get_or_init(|| std::env::var_os("NANORUST_FRONT_STRICT").is_some_and(|v| v == "1" || v == "true"))
    }

    fn cleanup_failed_closures(&mut self) {
        if self.world.closures.len() > self.closure_start {
            let start = self.closure_start as u32;
            for id in self.closure_start..self.world.closures.len() {
                let cid = id as u32;
                if self.world.closures[id].parent_def == self.t.def && !self.world.extern_closure_symbols.contains_key(&cid) {
                    let closure = &mut self.world.closures[id];
                    closure.parent_def = NONE;
                    closure.body = NONE;
                    closure.node = NONE;
                    closure.captures.clear();
                    closure.params.clear();
                    closure.param_nodes.clear();
                    closure.ret = Tys::UNIT;
                }
            }
            if let Some(list) = self.world.closures_by_parent.get_mut(&self.t.def) {
                list.retain(|&id| id < start);
            }
        }
    }

    pub fn check_fn(&mut self) -> R<()> {
        let res = self.check_fn_inner();
        if res.is_err() {
            self.cleanup_failed_closures();
        }
        if let Err(ref err) = res
            && Self::front_strict()
            && !self.world.ext.recs.is_empty()
        {
            let def = self.t.def;
            let file_idx = self.items.def_file.get(&def).copied().unwrap_or(0) as usize;
            let path = self.items.files.get(file_idx).map(|f| f.path.as_str()).unwrap_or("<unknown>");
            let item = self.world.name(def);
            panic!("NANORUST_FRONT_STRICT check failure in {path} item {item}: {err:?}");
        }
        res
    }

    pub fn check_fn_nonstrict(&mut self) -> R<()> {
        let res = self.check_fn_inner();
        if res.is_err() {
            self.cleanup_failed_closures();
        }
        res
    }

    fn check_fn_inner(&mut self) -> R<()> {
        let def = self.t.def;
        let sig = self.world.def_ty[def as usize];
        if sig.is_none() {
            return unsupported("fn whose signature did not lower", self.world.def_node[def as usize]);
        }
        let is_async = self.world.async_fns.contains(&def);
        let node = self.world.def_node[def as usize];
        let inputs = self.world.tys.args_small(sig);
        let (ret, inputs) = inputs.split_last().expect("signature output");
        let effective_ret = if is_async {
            self.world.async_output.get(&def).copied().unwrap_or(Tys::UNIT)
        } else {
            *ret
        };
        let mut opaque_vars: Vec<(u32, Ty)> = Vec::new();
        let replaced_ret = self.replace_owned_opaques(effective_ret, def, &mut opaque_vars);
        let top_opaque = if !is_async
            && self.world.tys.kind(effective_ret) == K::Adt
            && self.world.kind(self.world.tys.a(effective_ret)) == DefKind::Opaque
        {
            Some(self.world.tys.a(effective_ret))
        } else {
            None
        };
        self.opaque_ret_fn = if top_opaque.is_some() {
            self.opaque_fn_bound(effective_ret).map(|(_, ins, out)| (ins, out))
        } else {
            None
        };
        self.t.ret = replaced_ret;
        let mut index = 0;
        let mut body = None;
        if self.src.kind(node) == N::ExprClosure {
            for child in self.src.children(node) {
                if self.src.kind(child) == N::ClosureParam {
                    let Some(&ty) = inputs.get(index) else {
                        return type_error("closure parameter count", node);
                    };
                    let mut parts = self.src.children(child).into_iter().filter(|&c| self.src.kind(c) != N::Attr);
                    let Some(pat) = parts.next() else {
                        return unsupported("closure parameter pattern", child);
                    };
                    if let Some(annotation) = parts.next() {
                        let annotated = self.lower_body_ty(annotation)?;
                        if !self.unify(ty, annotated) {
                            return self.mismatch(child, ty, annotated);
                        }
                    }
                    self.check_pat(pat, ty, 0)?;
                    self.set_ty(pat, ty);
                    self.t.params.push(pat);
                    index += 1;
                } else if self.src.kind(child) == N::RetTy
                    && let Some(&annotation) = self.src.children(child).first()
                {
                    let annotated = self.lower_body_ty(annotation)?;
                    if !self.unify(replaced_ret, annotated) {
                        return self.mismatch(child, replaced_ret, annotated);
                    }
                }
            }
            if index != inputs.len() {
                return type_error("closure parameter count", node);
            }
            body = self.src.children(node).last().copied();
        } else {
            for child in self.src.children(node) {
                match self.src.kind(child) {
                    N::SelfParam => {
                        let name = self.sym("self");
                        let mutable = self.src.tok(self.src.after_attrs(child)) == T::KwMut;
                        let local = self.add_local(name, inputs[index], mutable, 0, child);
                        self.set_res(child, Res::Local(local));
                        self.set_ty(child, inputs[index]);
                        self.t.params.push(child);
                        index += 1;
                    }
                    N::Param => {
                        let pat = self
                            .src
                            .children(child)
                            .into_iter()
                            .find(|c| self.src.kind(*c) != N::Attr)
                            .expect("param pat");
                        self.check_pat(pat, inputs[index], 0)?;
                        self.set_ty(pat, inputs[index]);
                        self.t.params.push(pat);
                        index += 1;
                    }
                    N::Block => body = Some(child),
                    _ => {}
                }
            }
        }
        let Some(body) = body else {
            return unsupported("fn without a body", node);
        };
        if self.src.has_token(node, T::KwConst, 6) && self.src.has_token(node, T::KwFn, 6) {
            let _ = 0;
        }
        self.t.body = body;
        let ret = self.t.ret;
        let ty = if self.src.kind(body) == N::Block {
            self.check_block(body, Expect::Has(ret))?
        } else {
            self.check_expr(body, Expect::Has(ret))?
        };
        self.coerce(body, ty, ret)?;
        for &(opaque, var) in &opaque_vars {
            self.constrain_opaque_output(opaque, var, body)?;
        }
        self.finish()?;
        crate::borrowck::check_slice_borrow_conflicts(self.world, self.src, &self.t)?;
        let is_once = |ty: Ty| {
            !ty.is_none()
                && self.world.tys.kind(ty) == K::Closure
                && self.world.closures[self.world.tys.a(ty) as usize].kind == ClosureKind::FnOnce
        };
        let moved_roots: Vec<u32> = self.world.closures[self.closure_start..]
            .iter()
            .flat_map(|info| &info.captures)
            .filter(|cap| cap.mode == CaptureMode::ByValue)
            .filter_map(|cap| self.t.capture_field(self.src, cap.local).map(|(root, _)| root))
            .collect();
        if (!moved_roots.is_empty() || self.t.locals.iter().any(|local| is_once(local.ty)))
            && let Some(err) = crate::borrowck::check_body(self.world, self.src, &self.t, body)
                .into_iter()
                .find(|err| {
                    if err.kind == crate::borrowck::BorrowErrorKind::UseAfterMove && is_once(self.t.ty(err.span)) {
                        return true;
                    }
                    if moved_roots.is_empty()
                        || !matches!(
                            err.kind,
                            crate::borrowck::BorrowErrorKind::UseAfterMove | crate::borrowck::BorrowErrorKind::ConflictingBorrow
                        )
                    {
                        return false;
                    }
                    let mut node = err.span;
                    if self.src.kind(node) == N::ExprRef {
                        node = self.src.children(node)[0];
                    }
                    self.root_local(node).is_some_and(|local| moved_roots.contains(&local))
                        || (self.src.kind(node) == N::ExprClosure && is_once(self.t.ty(node)))
                })
        {
            return type_error(err.message, err.span);
        }
        if !opaque_vars.is_empty() {
            let mut all_ok = true;
            for &(opaque_def, var) in &opaque_vars {
                let concrete = self.zonk(var);
                if !self.has_unresolved(concrete) {
                    assert!(!concrete.is_scratch());
                    std::sync::Arc::make_mut(&mut self.world.opaque_concrete).insert(opaque_def, concrete);
                } else {
                    all_ok = false;
                }
            }
            if all_ok {
                let full_ret = self.zonk(self.t.ret);
                if !self.has_unresolved(full_ret) {
                    assert!(!full_ret.is_scratch());
                    self.t.ret = full_ret;
                }
            }
        }

        Ok(())
    }

    fn constrain_opaque_output(&mut self, opaque: u32, var: Ty, node: u32) -> R<()> {
        let Some(projections) = self.world.opaque_proj.get(&opaque).cloned() else {
            return Ok(());
        };
        for (bound, name, expected) in projections {
            let hidden = self.resolve_vars(var);
            let found = if self.world.syms.str(name) == "Item" && self.world.lang_def("iterator") == Some(bound) {
                self.world
                    .trait_assoc_def(bound, "Item")
                    .and_then(|item| self.world.normalize_assoc(item, &[hidden]))
                    .or_else(|| self.iter_item_ty(hidden, 0))
            } else if self.world.syms.str(name) == "Output"
                && self.world.lang_def("future_trait") == Some(bound)
                && self.has_unresolved(hidden)
            {
                self.future_output_of(hidden)
            } else {
                None
            };
            if let Some(found) = found
                && !self.unify(expected, found)
            {
                return self.mismatch(node, expected, found);
            }
        }
        Ok(())
    }

    fn replace_owned_opaques(&mut self, ty: Ty, owner: u32, out: &mut Vec<(u32, Ty)>) -> Ty {
        if !self.world.tys.has_alias_or_opaque(ty) {
            return ty;
        }
        let kind = self.world.tys.kind(ty);
        if kind == K::Adt {
            let adt_def = self.world.tys.a(ty);
            if self.world.kind(adt_def) == DefKind::Opaque
                && (self.world.opaque_owner.get(&adt_def).copied() == Some(owner) || self.world.def_parent[adt_def as usize] == owner)
            {
                if let Some(&(_, v)) = out.iter().find(|&&(d, _)| d == adt_def) {
                    return v;
                }
                let v = self.fresh(K::Var);
                out.push((adt_def, v));
                return v;
            }
        }
        if kind.is_ref() || kind.is_ptr() || matches!(kind, K::Array | K::ArrayConst | K::Slice) {
            let inner = self.world.tys.inner(ty);
            let concrete = self.replace_owned_opaques(inner, owner, out);
            return if concrete == inner {
                ty
            } else {
                self.world.tys.intern(kind, concrete.0, self.world.tys.b(ty), &[])
            };
        }
        let args = self.world.tys.args_of(ty).to_vec();
        if args.is_empty() {
            return ty;
        }
        let mut new_args = Vec::with_capacity(args.len());
        let mut changed = false;
        for a in args {
            let na = self.replace_owned_opaques(a, owner, out);
            if na != a {
                changed = true;
            }
            new_args.push(na);
        }
        if !changed {
            ty
        } else {
            let a = self.world.tys.a(ty);
            let b = self.world.tys.b(ty);
            self.world.tys.intern(kind, a, b, &new_args)
        }
    }

    fn string_collect_item(&mut self, item: Ty) -> bool {
        let item = self.normalize(item);
        match self.world.tys.kind(item) {
            K::Char => true,
            K::Ref => self.world.tys.inner(item) == Tys::STR,
            K::Adt => self.world.prelude_def("String", true) == Some(self.world.tys.a(item)),
            _ => false,
        }
    }

    fn resolve_collect_target(&mut self, expr: u32, item: Ty, h: Ty) -> R<Option<u8>> {
        let h = self.normalize(h);
        if self.world.tys.kind(h) == K::Adt {
            let hdef = self.world.tys.a(h);
            let hkind = match self.world.name(hdef) {
                "String" => 1u8,
                "BTreeSet" | "HashSet" => 2,
                "BTreeMap" | "HashMap" => 3,
                "Result" => 4,
                "Option" => 5,
                "Vec" => 6,
                _ => 0,
            };
            if hkind == 1 && self.string_collect_item(item) {
                return Ok(Some(42));
            }
            if hkind == 2 {
                let hargs = self.world.tys.args_small(h);
                if let Some(&elem) = hargs.first()
                    && self.unify(elem, item)
                {
                    return Ok(Some(62));
                }
            }
            if hkind == 3 {
                let hargs = self.world.tys.args_small(h);
                if hargs.len() >= 2 {
                    let pair = self.world.tys.tuple(&[hargs[0], hargs[1]]);
                    if self.unify(pair, item) {
                        return Ok(Some(43));
                    }
                }
            }
            if hkind == 4 && self.world.tys.args_of(h).len() >= 2 {
                let ok_col = self.normalize(self.world.tys.arg(h, 0));
                let err_ty = self.world.tys.arg(h, 1);
                if let Some(res_def) = self.world.prelude_def("Result", true) {
                    if hdef == res_def
                        && self.world.tys.kind(ok_col) == K::Adt
                        && self.world.prelude_def("String", true) == Some(self.world.tys.a(ok_col))
                    {
                        let item = self.resolve_vars(item);
                        if self.world.tys.kind(item) == K::Adt && self.world.tys.a(item) == res_def {
                            let elem = self.world.tys.arg(item, 0);
                            if self.string_collect_item(elem) {
                                let expected = self.world.tys.adt(res_def, &[elem, err_ty]);
                                if !self.unify(item, expected) {
                                    return self.mismatch(expr, expected, item);
                                }
                                return Ok(Some(63));
                            }
                        }
                    }
                    if self.world.tys.kind(ok_col) == K::Adt {
                        let col_kind = match self.world.name(self.world.tys.a(ok_col)) {
                            "Vec" | "BTreeSet" | "HashSet" => 1u8,
                            "HashMap" | "BTreeMap" => 2u8,
                            _ => 0u8,
                        };
                        if col_kind == 1 && !self.world.tys.args_of(ok_col).is_empty() {
                            let elem = self.world.tys.arg(ok_col, 0);
                            let res_item = self.world.tys.adt(res_def, &[elem, err_ty]);
                            let snap = self.snapshot();
                            if self.unify(item, res_item) {
                                return Ok(Some(63));
                            }
                            self.rollback(snap);
                        }
                        if col_kind == 2 && self.world.tys.args_of(ok_col).len() >= 2 {
                            let k = self.world.tys.arg(ok_col, 0);
                            let v = self.world.tys.arg(ok_col, 1);
                            let pair = self.world.tys.tuple(&[k, v]);
                            let res_item = self.world.tys.adt(res_def, &[pair, err_ty]);
                            let snap = self.snapshot();
                            if self.unify(item, res_item) {
                                return Ok(Some(63));
                            }
                            self.rollback(snap);
                        }
                    }
                    if let Some(vec_def) = self.world.prelude_def("Vec", true) {
                        let mut vec_args = self.fresh_args(vec_def)?;
                        for idx in 1..vec_args.len() {
                            if let Some(default) = self.world.param_default(vec_def, idx) {
                                let resolved = self.world.tys.subst(default, &vec_args[..idx]);
                                vec_args[idx] = resolved;
                            }
                        }
                        let vec_ty = self.world.tys.adt(vec_def, &vec_args);
                        let res_item = self.world.tys.adt(res_def, &[vec_args[0], err_ty]);
                        let snap = self.snapshot();
                        if self.unify(ok_col, vec_ty) && self.unify(item, res_item) {
                            return Ok(Some(63));
                        }
                        self.rollback(snap);
                    }
                }
            }
            if self.world.name(hdef) == "Option" && !self.world.tys.args_of(h).is_empty() {
                let some_col = self.normalize(self.world.tys.arg(h, 0));
                if let Some(opt_def) = self.world.prelude_def("Option", true) {
                    if self.world.tys.kind(some_col) == K::Adt {
                        if hdef == opt_def && self.world.prelude_def("String", true) == Some(self.world.tys.a(some_col)) {
                            let resolved = self.resolve_vars(item);
                            if self.world.tys.kind(resolved) == K::Adt
                                && self.world.tys.a(resolved) == opt_def
                                && self.string_collect_item(self.world.tys.arg(resolved, 0))
                            {
                                return Ok(Some(64));
                            }
                        }
                        let cname = self.world.name(self.world.tys.a(some_col));
                        if matches!(cname, "Vec" | "BTreeSet" | "HashSet") && !self.world.tys.args_of(some_col).is_empty() {
                            let elem = self.world.tys.arg(some_col, 0);
                            let opt_item = self.world.tys.adt(opt_def, &[elem]);
                            let snap = self.snapshot();
                            if self.unify(item, opt_item) {
                                return Ok(Some(64));
                            }
                            self.rollback(snap);
                        }
                    }
                    if let Some(vec_def) = self.world.prelude_def("Vec", true) {
                        let mut vec_args = self.fresh_args(vec_def)?;
                        for idx in 1..vec_args.len() {
                            if let Some(default) = self.world.param_default(vec_def, idx) {
                                let resolved = self.world.tys.subst(default, &vec_args[..idx]);
                                vec_args[idx] = resolved;
                            }
                        }
                        let vec_ty = self.world.tys.adt(vec_def, &vec_args);
                        let opt_item = self.world.tys.adt(opt_def, &[vec_args[0]]);
                        let snap = self.snapshot();
                        if self.unify(some_col, vec_ty) && self.unify(item, opt_item) {
                            return Ok(Some(64));
                        }
                        self.rollback(snap);
                    }
                }
            }
            if self.world.name(hdef) == "Vec" && !self.world.tys.args_of(h).is_empty() {
                let elem = self.world.tys.arg(h, 0);
                if self.unify(elem, item) {
                    return Ok(Some(41));
                }
            }
            if self.world.prelude_def("Box", true) == Some(hdef)
                && let Some(&inner) = self.world.tys.args_of(h).first()
                && matches!(self.world.tys.kind(inner), K::Slice | K::Var)
            {
                let slice = self.world.tys.slice(item);
                if self.unify(inner, slice) {
                    return Ok(Some(71));
                }
            }
        }
        let _ = expr;
        Ok(None)
    }

    fn finish(&mut self) -> R<()> {
        for (expr, ret, source_err) in std::mem::take(&mut self.deferred_poll_tries) {
            let ret = self.resolve_vars(ret);
            let Some((_, residual)) = self.world.try_parts(ret) else {
                return unsupported("? in a fn that does not return Option or Result", expr);
            };
            let target_err = self.world.tys.arg(residual, 1);
            self.try_err_defaults.push((target_err, source_err));
        }
        let try_errs = std::mem::take(&mut self.try_err_defaults);
        for (err_var, err_ty) in try_errs {
            let s = self.shallow(err_var);
            let source = self.resolve_vars(err_ty);
            if self.world.tys.kind(s) == K::Var || self.has_unresolved(source) {
                let snap = self.snapshot();
                if !self.unify(s, source) {
                    self.rollback(snap);
                }
            }
        }
        for ok_var in std::mem::take(&mut self.try_ok_defaults) {
            let s = self.shallow(ok_var);
            if self.world.tys.kind(s) == K::Var {
                let _ = self.unify(s, Tys::UNIT);
            }
        }
        let collects = std::mem::take(&mut self.deferred_collects);
        for (expr, item, out_var) in collects.into_iter().rev() {
            let target = self.normalize(out_var);
            if let Some(expected) = self.local_collect_item(target) {
                if !self.unify(expected, item) {
                    return self.mismatch(expr, expected, item);
                }
                let item_z = self.normalize(item);
                self.materialize_collect(expr, target, item_z)?;
                continue;
            }
            if let Some(tag) = self.resolve_collect_target(expr, item, target)? {
                self.set_res(expr, Res::Combinator(tag));
                continue;
            }
            if self.world.tys.kind(target) == K::Adt
                && self.is_ext(self.world.tys.a(target))
                && let Some(from_iter) = self.world.prelude_def("FromIterator", true)
            {
                let item_z = self.normalize(item);
                if let Some(expected) = self.wrapped_collect_item(target)
                    && !self.unify(expected, item_z)
                {
                    return self.mismatch(expr, expected, item_z);
                }
                let _ = self.unify_unique_trait_impl(from_iter, &[target, item_z]);
                let target_z = self.normalize(target);
                let item_z = self.normalize(item_z);
                if self.implemented(from_iter, &[target_z, item_z], 0)? {
                    self.materialize_collect(expr, target_z, item_z)?;
                    continue;
                }
            }
            if let Some(vec_def) = self.world.prelude_def("Vec", true) {
                let mut vec_args = self.fresh_args(vec_def)?;
                for idx in 1..vec_args.len() {
                    if let Some(default) = self.world.param_default(vec_def, idx) {
                        let resolved = self.world.tys.subst(default, &vec_args[..idx]);
                        vec_args[idx] = resolved;
                    }
                }
                let item_z = self.normalize(item);
                let _ = self.unify(vec_args[0], item_z);
                let vec_ty = self.world.tys.adt(vec_def, &vec_args);
                if !self.unify(out_var, vec_ty) {
                    return self.mismatch(expr, target, vec_ty);
                }
                self.set_res(expr, Res::Combinator(41));
            }
        }
        self.infer_deferred_bounds()?;
        for (node, actual, expected) in std::mem::take(&mut self.deferred_coercions) {
            let expected = self.resolve_vars(expected);
            self.coerce_inner(node, actual, expected)?;
        }
        for index in 0..self.deferred_bounds.len() {
            if let DeferredBound::Associated { path, trait_def, receiver } = self.deferred_bounds[index] {
                let receiver = self.resolve_vars(receiver);
                if !self.implemented(trait_def, &[receiver], 0)? {
                    return type_error(
                        format!(
                            "trait bound not satisfied: {} does not implement {}",
                            self.name(receiver),
                            self.world.path(trait_def)
                        ),
                        path,
                    );
                }
            }
        }
        for index in 0..self.deferred_projections.len() {
            let (node, actual, expected) = self.deferred_projections[index];
            let actual = self.resolve_vars(actual);
            let expected = self.resolve_vars(expected);
            if !self.unify(actual, expected) {
                return self.mismatch(node, expected, actual);
            }
        }
        for index in 0..self.borrowed_vec_extends.len() {
            let (expr, elem, item) = self.borrowed_vec_extends[index];
            let elem = self.resolve_vars(elem);
            let item = self.resolve_vars(item);
            let referent = self.world.tys.inner(item);
            if self.world.tys.kind(elem) == K::Var && crate::borrowck::is_copy_type(self.world, self.src, referent, self.t.def) {
                return unsupported("type annotations needed", expr);
            }
            let snapshot = self.snapshot();
            if self.unify(elem, item) {
                continue;
            }
            self.rollback(snapshot);
            if !self.unify(elem, referent) {
                return self.mismatch(expr, elem, item);
            }
            let resolved = self.resolve_vars(referent);
            if !crate::borrowck::is_copy_type(self.world, self.src, resolved, self.t.def) {
                return type_error("extending a Vec from borrowed elements requires Copy".to_string(), expr);
            }
        }
        let deferred = std::mem::take(&mut self.deferred_cmps);
        for (expr, lang, path, method, l, r) in deferred {
            let mut lz = self.zonk(l);
            let mut rz = self.zonk(r);
            let children = self.src.children(expr);
            let mut dl = 0u8;
            let mut dr = 0u8;
            let mut pl = lz;
            while self.world.tys.kind(pl).is_ref() {
                pl = self.world.tys.inner(pl);
                dl += 1;
            }
            let mut pr = rz;
            while self.world.tys.kind(pr).is_ref() {
                pr = self.world.tys.inner(pr);
                dr += 1;
            }
            let kpl = self.world.tys.kind(pl);
            let kpr = self.world.tys.kind(pr);
            if kpl == kpr && (kpl.is_int() || kpl.is_float() || matches!(kpl, K::Bool | K::Char | K::Ptr | K::PtrMut)) {
                if dl > 0 {
                    self.adj_mut(children[0]).derefs += dl;
                    lz = pl;
                }
                if dr > 0 {
                    self.adj_mut(children[1]).derefs += dr;
                    rz = pr;
                }
                let _ = (lz, rz);
                continue;
            }
            self.overloaded_cmp_now(expr, lang, path, method, lz, rz)?;
        }
        for index in 0..self.deferred_casts.len() {
            let (expr, inner) = self.deferred_casts[index];
            self.check_cast(expr, inner, self.t.ty(inner), self.t.ty(expr))?;
        }
        let closure_end = self.world.closures.len();
        for ci in self.closure_start..closure_end {
            if self.world.closures[ci].body == NONE || self.world.closures[ci].parent_def != self.t.def {
                continue;
            }
            let node = self.world.closures[ci].node;
            let params = self.world.closures[ci].params.clone();
            let mut zparams = Vec::with_capacity(params.len());
            for p in params {
                let zp = self.zonk(p);
                if self.has_unresolved(zp) {
                    return unsupported("closure parameter type annotations needed", node);
                }
                zparams.push(zp);
            }
            let mut ret = self.zonk(self.world.closures[ci].ret);
            if self.world.tys.kind(ret) == K::Var {
                let body_ty = self.zonk(self.t.ty(self.world.closures[ci].body));
                if self.world.tys.kind(body_ty) == K::Never {
                    let _ = self.unify(self.world.closures[ci].ret, Tys::NEVER);
                    ret = Tys::NEVER;
                } else if !self.has_unresolved(body_ty) {
                    let _ = self.unify(self.world.closures[ci].ret, body_ty);
                    ret = self.zonk(self.world.closures[ci].ret);
                }
            }
            if self.has_unresolved(ret) {
                let body_ty = self.zonk(self.t.ty(self.world.closures[ci].body));
                if !self.has_unresolved(body_ty) {
                    let _ = self.unify(ret, body_ty);
                    ret = self.zonk(self.world.closures[ci].ret);
                }
            }
            if self.has_unresolved(ret) {
                let cbody = self.world.closures[ci].body;
                for n in self.src.first(cbody)..=cbody {
                    if !self.has_unresolved(ret) {
                        break;
                    }
                    if let Res::Def(d) = self.t.res(n) {
                        let pd = self.world.def_parent[d as usize];
                        if pd != NONE && self.world.kind(pd) == DefKind::Trait {
                            let at = self.t.args(n);
                            if !at.is_none() {
                                let raw: Vec<Ty> = self.world.tys.args_of(at).to_vec();
                                if raw.len() >= 2 {
                                    let rv: Vec<Ty> = raw.iter().map(|&a| self.resolve_vars(a)).collect();
                                    if rv.iter().any(|r| self.has_unresolved(*r)) {
                                        let _ = self.unify_unique_trait_impl(pd, &rv);
                                        ret = self.zonk(self.world.closures[ci].ret);
                                    }
                                }
                            }
                        }
                    }
                }
            }
            if self.has_unresolved(ret) {
                return unsupported("closure return type annotations needed", node);
            }
            let caps = self.world.closures[ci].captures.clone();
            let mut zcaps = Vec::with_capacity(caps.len());
            for mut cap in caps {
                let zt = self.zonk(cap.ty);
                if self.has_unresolved(zt) {
                    return unsupported("closure capture type annotations needed", node);
                }
                cap.ty = zt;
                zcaps.push(cap);
            }
            self.world.closures[ci].params = zparams;
            self.world.closures[ci].ret = ret;
            self.world.closures[ci].captures = zcaps;
        }
        let mut last_drop_ok = Ty::NONE;
        for index in 0..self.t.ty.len() {
            let raw_ty = self.t.ty[index];
            if !raw_ty.is_none() {
                let ty = if self.world.tys.has_infer(raw_ty) {
                    let mut z = self.zonk(raw_ty);
                    if self.has_unresolved(z) {
                        self.refine_trait_path_args(self.t.base + index as u32)?;
                        z = self.zonk(raw_ty);
                    }
                    if self.has_unresolved(z) {
                        return unsupported("type annotations needed", self.t.base + index as u32);
                    }
                    self.t.ty[index] = z;
                    z
                } else {
                    raw_ty
                };
                if self.world.tys.kind(ty) == K::Adt
                    && let Res::Def(def) = self.t.res[index]
                    && def == self.world.tys.a(ty)
                    && self.world.bounds.contains_key(&def)
                {
                    let node = self.t.base + index as u32;
                    if matches!(self.src.kind(node), N::ExprStruct | N::PatStruct)
                        && let Res::Def(alias) = self.t.res(self.src.children(node)[0])
                        && self.world.kind(alias) == DefKind::TyAlias
                    {
                        let args = self.world.tys.args_small(ty);
                        if !self.call_bounds_hold(def, &args)? {
                            return type_error("constructor type does not satisfy its bounds", node);
                        }
                    }
                }
                if ty != last_drop_ok && !self.world.tys.has_param(ty) {
                    let k = self.world.tys.kind(ty);
                    if !k.is_scalar_prim()
                        && !matches!(
                            k,
                            K::Ref | K::RefMut | K::Ptr | K::PtrMut | K::FnDef | K::FnPtr | K::Str | K::Slice | K::Never
                        )
                    {
                        if self.world.needs_drop(ty).is_none() {
                            return unsupported("type whose drop glue is unknown", self.t.base + index as u32);
                        }
                        last_drop_ok = ty;
                    }
                }
            }
            let raw_args = self.t.args[index];
            if !raw_args.is_none() && self.world.tys.has_infer(raw_args) {
                let args = self.zonk(raw_args);
                if self.has_unresolved(args) {
                    return unsupported("generic arguments not inferred", self.t.base + index as u32);
                }
                self.t.args[index] = args;
            }
        }
        for index in 0..self.t.locals.len() {
            let raw_ty = self.t.locals[index].ty;
            if self.world.tys.has_infer(raw_ty) {
                let ty = self.zonk(raw_ty);
                if self.has_unresolved(ty) {
                    return unsupported("local type annotations needed", self.t.locals[index].node);
                }
                self.t.locals[index].ty = ty;
            }
        }
        if !self.t.ret.is_none() {
            let ret = self.zonk(self.t.ret);
            if self.has_unresolved(ret) {
                return unsupported("return type annotations needed", self.t.body);
            }
            assert!(!ret.is_scratch());
            self.t.ret = ret;
        }
        for index in 0..self.t.adj.len() {
            if let Coerce::UnsizeDyn(ty) = self.t.adj[index].coerce
                && !ty.is_none()
            {
                let z = self.zonk(ty);
                if self.has_unresolved(z) {
                    return unsupported("dyn coercion type annotations needed", self.t.base + index as u32);
                }
                assert!(!z.is_scratch());
                self.t.adj[index].coerce = Coerce::UnsizeDyn(z);
            }
        }
        let const_keys: Vec<u32> = self.t.body_consts.keys().copied().collect();
        for key in const_keys {
            let (ty, val) = self.t.body_consts.remove(&key).expect("body const");
            let z = self.zonk(ty);
            if self.has_unresolved(z) {
                return unsupported("const type annotations needed", key);
            }
            assert!(!z.is_scratch());
            self.t.body_consts.insert(key, (z, val));
        }
        let chain_keys: Vec<u32> = self.t.iter_chains.keys().copied().collect();
        for key in chain_keys {
            let mut chain = self.t.iter_chains.remove(&key).expect("chain");
            chain.base_iter_ty = self.zonk(chain.base_iter_ty);
            chain.base_item_ty = self.zonk(chain.base_item_ty);
            chain.out_item_ty = self.zonk(chain.out_item_ty);
            if self.has_unresolved(chain.base_iter_ty) || self.has_unresolved(chain.base_item_ty) || self.has_unresolved(chain.out_item_ty)
            {
                return unsupported("iterator type annotations needed", key);
            }
            assert!(!chain.base_iter_ty.is_scratch());
            assert!(!chain.base_item_ty.is_scratch());
            assert!(!chain.out_item_ty.is_scratch());
            for stage in &mut chain.stages {
                match stage {
                    IterStage::Map(_, ty) | IterStage::Copied(ty) | IterStage::Cloned(ty, _) => {
                        *ty = self.zonk(*ty);
                        if self.has_unresolved(*ty) {
                            return unsupported("iterator stage type annotations needed", key);
                        }
                        assert!(!ty.is_scratch());
                    }
                    IterStage::FilterMap(_, opt_ty, out_ty) => {
                        *opt_ty = self.zonk(*opt_ty);
                        *out_ty = self.zonk(*out_ty);
                        if self.has_unresolved(*opt_ty) || self.has_unresolved(*out_ty) {
                            return unsupported("iterator stage type annotations needed", key);
                        }
                        assert!(!opt_ty.is_scratch());
                        assert!(!out_ty.is_scratch());
                    }
                    _ => {}
                }
            }
            self.t.iter_chains.insert(key, chain);
        }
        let pending_arrays = std::mem::take(&mut self.pending_batch_arrays);
        for expr in pending_arrays {
            let arr_ty = self.t.ty(expr);
            if arr_ty.is_none() || self.world.tys.kind(arr_ty) != K::Array {
                continue;
            }
            let elem_ty = self.world.tys.inner(arr_ty);
            let ek = self.world.tys.kind(elem_ty);
            let elems = self.src.children(expr);
            if is_batch_array_prim(ek)
                && let Some(raw) = try_pack_batch_array(&self.src, &elems, ek)
            {
                self.t.batch_arrays.insert(expr, raw);
                continue;
            }
            for &el in &elems {
                self.set_ty(el, elem_ty);
                if self.src.kind(el) == N::ExprUnary {
                    self.set_res(el, Res::Builtin);
                    let inner = self.src.children(el)[0];
                    self.set_ty(inner, elem_ty);
                }
            }
        }
        for ci in self.closure_start..closure_end {
            let info = &self.world.closures[ci];
            if info.body == NONE || info.parent_def != self.t.def {
                continue;
            }
            if let [arg] = info.params.as_slice()
                && self.world.tys.kind(*arg) == K::Ref
                && !crate::borrowck::is_copy_type(self.world, self.src, self.world.tys.inner(*arg), self.t.def)
                && let Some(node) = crate::borrowck::closure_move_from_shared(self.world, self.src, &self.t, info.body)
            {
                return type_error("cannot move out of a shared reference", node);
            }
            if info.captures.is_empty() {
                continue;
            }
            let moves = crate::borrowck::closure_local_moves(self.world, self.src, &self.t, info.body);
            let info = &mut self.world.closures[ci];
            for capture in &mut info.captures {
                if moves.contains(&capture.local) {
                    capture.mode = CaptureMode::ByValue;
                    capture.ty = self.t.locals[capture.local as usize].ty;
                    if info.kind != ClosureKind::Async {
                        info.kind = ClosureKind::FnOnce;
                    }
                }
            }
        }
        for &ty in &self.t.ty {
            assert!(!ty.is_scratch(), "scratch type leaked into Typeck::ty");
        }
        for &ty in &self.t.args {
            assert!(!ty.is_scratch(), "scratch type leaked into Typeck::args");
        }
        for local in &self.t.locals {
            assert!(!local.ty.is_scratch(), "scratch type leaked into Typeck::locals");
        }
        for closure in &self.world.closures[self.closure_start..] {
            for &p in &closure.params {
                assert!(!p.is_scratch(), "scratch type leaked into ClosureInfo::params");
            }
            assert!(!closure.ret.is_scratch(), "scratch type leaked into ClosureInfo::ret");
            for cap in &closure.captures {
                assert!(!cap.ty.is_scratch(), "scratch type leaked into ClosureInfo::captures");
            }
        }
        Ok(())
    }

    #[inline]
    fn has_unresolved(&self, ty: Ty) -> bool {
        self.world.tys.has_infer_or_error(ty)
    }

    fn add_local(&mut self, name: u32, ty: Ty, mutable: bool, by_ref: u8, node: u32) -> u32 {
        let id = self.t.locals.len() as u32;
        self.t.locals.push(Local {
            name,
            ty,
            mutable,
            by_ref,
            node,
        });
        self.scopes.push((name, id));
        id
    }

    fn remap_pat_locals(&mut self, node: u32, remap: &std::collections::BTreeMap<u32, u32>) {
        if let Res::Local(local) = self.t.res(node)
            && let Some(&target) = remap.get(&local)
        {
            self.set_res(node, Res::Local(target));
        }
        for child in self.src.children(node) {
            self.remap_pat_locals(child, remap);
        }
    }

    fn resolve_body_path(&mut self, segs: &[u32]) -> Option<PathRes> {
        self.resolve_body_path_in(segs, self.tycx.module, false)
    }

    fn resolve_body_path_in(&mut self, segs: &[u32], module: u32, global: bool) -> Option<PathRes> {
        if !global
            && let Some((&first, rest)) = segs.split_first()
            && let Some(sym) = self.world.syms.get(seg_name(&self.src, first))
            && let Some(root) = self.lookup_local_use(sym, true)
            && let Some(def) = rest.iter().try_fold(root, |parent, &seg| {
                let name = self.sym(seg_name(&self.src, seg));
                crate::collect::member(self.world, self.items, parent, name, true, 0)
            })
        {
            return Some(PathRes::Def(def));
        }
        crate::collect::resolve_module_path(self.world, self.items, module, &self.src, segs, 0)
    }

    fn collect_local_use_item(&mut self, node: u32) {
        let mut stack: Vec<(u32, Vec<u32>)> = Vec::new();
        for child in self.src.children(node) {
            if self.src.kind(child) == N::UseTree {
                stack.push((child, Vec::new()));
            }
        }
        while let Some((tree, prefix)) = stack.pop() {
            let children = self.src.children(tree);
            let path = children.iter().copied().find(|child| self.src.kind(*child) == N::Path);
            let nested: Vec<u32> = children
                .iter()
                .copied()
                .filter(|child| self.src.kind(*child) == N::UseTree)
                .collect();
            let hi = self.src.hi(tree);
            let mut full = prefix;
            if let Some(path) = path {
                full.extend(segments(&self.src, path));
            }
            let glob = hi > 0 && self.src.tok(hi - 1) == T::Star;
            if !nested.is_empty() || (hi > 0 && self.src.tok(hi - 1) == T::CloseBrace) {
                for inner in nested {
                    stack.push((inner, full.clone()));
                }
                continue;
            }
            if glob {
                if let Some(PathRes::Def(target) | PathRes::Module(target)) = self.resolve_body_path(&full) {
                    self.local_globs.push(target);
                }
                continue;
            }
            if full.is_empty() {
                continue;
            }
            let last = *full.last().expect("use path segment");
            let mut alias = seg_name(&self.src, last).to_string();
            if alias == "self" {
                full.pop();
                let Some(parent) = full.last() else { continue };
                alias = seg_name(&self.src, *parent).to_string();
            }
            if hi >= 2 && self.src.tok(hi - 2) == T::KwAs {
                alias = self.src.ident(hi - 1).to_string();
            }
            let alias_sym = self.world.syms.intern(&alias);
            let (last_seg, prefix_segs) = full.split_last().expect("use target");
            let last_name = self.world.syms.intern(seg_name(&self.src, *last_seg));
            if prefix_segs.is_empty() {
                if let Some(def) = crate::collect::lookup_in(self.world, self.items, self.tycx.module, last_name, false, 0) {
                    self.local_uses.push((alias_sym, def, false));
                }
                if let Some(def) = crate::collect::lookup_in(self.world, self.items, self.tycx.module, last_name, true, 0) {
                    self.local_uses.push((alias_sym, def, true));
                }
            } else if let Some(PathRes::Def(parent_def) | PathRes::Module(parent_def)) = self.resolve_body_path(prefix_segs) {
                if let Some(def) = crate::collect::member(self.world, self.items, parent_def, last_name, false, 0) {
                    self.local_uses.push((alias_sym, def, false));
                }
                if let Some(def) = crate::collect::member(self.world, self.items, parent_def, last_name, true, 0) {
                    self.local_uses.push((alias_sym, def, true));
                }
            }
        }
    }

    fn lookup_local_use(&mut self, name: u32, types: bool) -> Option<u32> {
        for &(sym, def, is_type) in self.local_uses.iter().rev() {
            if sym == name && is_type == types {
                return Some(def);
            }
        }
        let globs = self.local_globs.clone();
        for target in globs.into_iter().rev() {
            if let Some(def) = crate::collect::member(self.world, self.items, target, name, types, 0) {
                return Some(def);
            }
        }
        None
    }

    fn lookup_body_const(&self, name: u32) -> Option<(u32, Ty)> {
        let &(_, item) = self.local_consts.iter().rev().find(|(sym, _)| *sym == name)?;
        let (ty, _) = self.t.body_consts.get(&item).expect("evaluated local constant");
        Some((item, *ty))
    }

    fn lookup_local(&self, name: u32) -> Option<u32> {
        self.scopes.iter().rev().find(|(sym, _)| *sym == name).map(|(_, local)| *local)
    }

    fn infer_object_projections(&mut self, node: u32, concrete: Ty, object: Ty) -> R<()> {
        let concrete = self.resolve_vars(concrete);
        if self.world.tys.kind(concrete) != K::Adt {
            return Ok(());
        }
        let id = self.world.tys.a(object);
        let Some(predicates) = self.world.dyn_preds_of(id).map(|p| p.to_vec()) else {
            return Ok(());
        };
        for (kind, hash, args, term) in predicates {
            if kind != 1 {
                continue;
            }
            let Some(expected) = term else { continue };
            let Some(assoc) = self.world.def_for_hash(hash).or_else(|| {
                let local = u32::try_from(hash).ok()?;
                (self.world.def_kind.get(local as usize) == Some(&DefKind::AssocTy)).then_some(local)
            }) else {
                continue;
            };
            let mut prefix = vec![concrete];
            prefix.extend(args);
            let Some(projected) = self.world.normalize_assoc(assoc, &prefix) else {
                continue;
            };
            let actual = self.normalize(projected);
            if self.has_unresolved(actual) && self.world.tys.kind(actual) != K::Alias && !self.unify(actual, expected) {
                return self.mismatch(node, expected, actual);
            }
        }
        Ok(())
    }

    pub fn coerce(&mut self, node: u32, actual: Ty, expected: Ty) -> R<()> {
        if !expected.is_none() && self.world.tys.has_alias(expected) && self.world.tys.has_infer(expected) {
            let snapshot = self.snapshot();
            let result = self.coerce_inner(node, actual, expected);
            if matches!(result, Err(Error::Type(..))) && self.has_unresolved(expected) {
                self.rollback(snapshot);
                self.deferred_coercions.push((node, actual, expected));
                return Ok(());
            }
            return result;
        }
        self.coerce_inner(node, actual, expected)
    }

    fn coerce_inner(&mut self, node: u32, actual: Ty, expected: Ty) -> R<()> {
        if expected.is_none() {
            return Ok(());
        }
        let actual_s = self.normalize(actual);
        let expected_s = self.normalize(expected);
        let ka = self.world.tys.kind(actual_s);
        let ke = self.world.tys.kind(expected_s);
        if ka == K::Never {
            if ke != K::Never {
                self.adj_mut(node).coerce = Coerce::NeverToAny;
            }
            return Ok(());
        }
        if (ka.is_ref() && (ke.is_ref() || ke.is_ptr())) || (ka.is_ptr() && ke.is_ptr()) {
            let inner_a = self.normalize(self.world.tys.inner(actual_s));
            let inner_e = self.normalize(self.world.tys.inner(expected_s));
            let ia = self.world.tys.kind(inner_a);
            let ie = self.world.tys.kind(inner_e);
            if matches!(ka, K::Ref | K::Ptr) && matches!(ke, K::RefMut | K::PtrMut) {
                return self.mismatch(node, expected, actual);
            }
            if matches!(ia, K::Array | K::ArrayConst) && ie == K::Slice {
                let sa = self.shallow(inner_a);
                let se = self.shallow(inner_e);
                let elem_a = self.world.tys.inner(sa);
                let elem_e = self.world.tys.inner(se);
                if !self.unify(elem_a, elem_e) {
                    return self.mismatch(node, expected, actual);
                }
                self.adj_mut(node).coerce = Coerce::Unsize;
                return Ok(());
            }
            if ka.is_ptr() {
                if !self.unify(inner_a, inner_e) {
                    return self.mismatch(node, expected, actual);
                }
                if ka == K::PtrMut && ke == K::Ptr {
                    self.adj_mut(node).coerce = Coerce::MutToConst;
                }
                return Ok(());
            }
            if ia == K::Adt
                && ie == K::Adt
                && self.world.tys.has_dyn(inner_e)
                && crate::layout::dyn_unsize_tail(self.world, inner_a, inner_e).is_some()
            {
                self.adj_mut(node).coerce = Coerce::UnsizeDyn(expected_s);
                return Ok(());
            }
            if ie == K::Dyn
                && ia == K::Dyn
                && let (Some((ta, args_a)), Some((te, args_e))) = (
                    self.world.dyn_principal_trait(self.world.tys.a(inner_a)),
                    self.world.dyn_principal_trait(self.world.tys.a(inner_e)),
                )
            {
                let supplied = self.world.dyn_preds_of(self.world.tys.a(inner_a)).unwrap_or_default();
                let required = self.world.dyn_preds_of(self.world.tys.a(inner_e)).unwrap_or_default();
                if required
                    .iter()
                    .any(|pred| pred.0 == 0 && self.world.dyn_auto_bound(pred.1) && !supplied.contains(pred))
                {
                    return self.mismatch(node, expected, actual);
                }
                if ta == te && args_a.len() == args_e.len() && args_a.iter().zip(args_e.iter()).all(|(&a, &e)| self.unify(a, e)) {
                    if ka == K::RefMut && ke == K::Ref {
                        self.adj_mut(node).coerce = Coerce::MutToConst;
                    }
                    return Ok(());
                }
                let mut base_prefix = Vec::with_capacity(args_a.len() + 1);
                base_prefix.push(inner_a);
                base_prefix.extend_from_slice(&args_a);
                let mut stack = vec![(ta, base_prefix)];
                let mut visited = Vec::new();
                let mut upcast_ok = false;
                while let Some((cur_t, cur_p)) = stack.pop() {
                    if visited.contains(&cur_t) || visited.len() > 32 {
                        continue;
                    }
                    visited.push(cur_t);
                    for (st, sp) in self.world.supertraits(cur_t, &cur_p) {
                        if st == te {
                            let sargs = if sp.len() > 1 { &sp[1..] } else { &[] };
                            if sargs.len() == args_e.len() && sargs.iter().zip(args_e.iter()).all(|(&a, &e)| self.unify(a, e)) {
                                upcast_ok = true;
                                break;
                            }
                        }
                        stack.push((st, sp));
                    }
                    if upcast_ok {
                        break;
                    }
                }
                if upcast_ok {
                    let target_ref = if ke.is_ptr() {
                        self.world.tys.ptr(inner_e, ke == K::PtrMut)
                    } else {
                        self.world.tys.reference(inner_e, ke == K::RefMut)
                    };
                    self.adj_mut(node).coerce = Coerce::UnsizeDyn(target_ref);
                    return Ok(());
                }
            }
            if ie == K::Dyn && !matches!(ia, K::Dyn | K::Slice | K::Str | K::Var | K::IntVar | K::FloatVar) {
                if ia == K::Adt
                    && self.has_unresolved(inner_a)
                    && let Some((principal, mut args)) = self.world.dyn_principal_trait(self.world.tys.a(inner_e))
                {
                    args.insert(0, inner_a);
                    self.unify_unique_trait_impl(principal, &args)?;
                }
                if let Some((principal, _)) = self.world.dyn_principal_trait(self.world.tys.a(inner_e))
                    && self.world.lang_def("iterator") == Some(principal)
                    && let Some(expected_item) = self.iter_item_ty(inner_e, 0)
                    && let Some(actual_item) = self.iter_item_ty(inner_a, 0)
                    && !self.unify(expected_item, actual_item)
                {
                    return self.mismatch(node, expected_item, actual_item);
                }
                if ia == K::Closure {
                    let cid = self.world.tys.a(inner_a) as usize;
                    let cargs = self.world.tys.args_of(inner_a).to_vec();
                    let cparams: Vec<Ty> = self.world.closures[cid]
                        .params
                        .iter()
                        .map(|&p| self.world.tys.subst(p, &cargs))
                        .collect();
                    let cret = self.world.subst_ty(self.world.closures[cid].ret, &cargs);
                    let dyn_id = self.world.tys.a(inner_e);
                    if let Some((_, d_inputs, d_output)) = self.world.dyn_fn_sig(dyn_id) {
                        if cparams.len() == d_inputs.len() {
                            for (&cp, &dp) in cparams.iter().zip(&d_inputs) {
                                let _ = self.unify(cp, dp);
                            }
                            let _ = self.unify(cret, d_output);
                        }
                    } else if let Some((trait_def, pargs)) = self.world.dyn_principal_trait(dyn_id) {
                        let methods = self.world.trait_all_self_methods(trait_def);
                        if methods.len() == 1 {
                            let mdef = methods[0].1;
                            let msig = self.world.ext_def_ty(mdef);
                            if !msig.is_none() && self.world.tys.kind(msig) == K::FnPtr {
                                let mut targs = Vec::with_capacity(pargs.len() + 1);
                                targs.push(inner_a);
                                targs.extend_from_slice(&pargs);
                                let sub_sig = self.world.subst_ty(msig, &targs);
                                let parts = self.world.tys.args_of(sub_sig).to_vec();
                                if let Some((&mret, minputs)) = parts.split_last()
                                    && minputs.len() == cparams.len() + 1
                                {
                                    for (&cp, &mp) in cparams.iter().zip(&minputs[1..]) {
                                        let _ = self.unify(cp, mp);
                                    }
                                    let _ = self.unify(cret, mret);
                                }
                            }
                        }
                    }
                }
                self.adj_mut(node).coerce = Coerce::UnsizeDyn(expected_s);
                return Ok(());
            }
            if ke.is_ptr() {
                if !self.unify(inner_a, inner_e) {
                    return self.mismatch(node, expected, actual);
                }
                self.adj_mut(node).coerce = Coerce::RefToPtr;
                return Ok(());
            }
            if ka == K::RefMut && ke == K::Ref {
                let snapshot = self.snapshot();
                if self.unify(inner_a, inner_e) {
                    self.adj_mut(node).coerce = Coerce::MutToConst;
                    return Ok(());
                }
                self.rollback(snapshot);
            }
            if ke.is_ref() && !matches!(ia, K::Var | K::IntVar | K::FloatVar) {
                let snapshot = self.snapshot();
                if self.unify(inner_a, inner_e) {
                    return Ok(());
                }
                self.rollback(snapshot);
                let mut current = self.resolve_vars(inner_a);
                let mut overloaded = 0u8;
                for step in 1..6u8 {
                    let usage = if ke == K::RefMut { PlaceUse::Mutable } else { PlaceUse::Shared };
                    let step_target = self.unary_deref_target(current, usage).or_else(|| {
                        if self.world.ext.recs.is_empty()
                            && self.world.tys.kind(current) == K::Adt
                            && self.world.path_eq(self.world.tys.a(current), "crate::__sa_rt::Vec")
                            && self.world.tys.args_of(current).len() == 1
                        {
                            Some((self.world.tys.slice(self.world.tys.arg(current, 0)), true))
                        } else {
                            None
                        }
                    });
                    let Some((target, is_overloaded)) = step_target else {
                        break;
                    };
                    if is_overloaded {
                        overloaded |= 1 << step;
                    }
                    let snapshot = self.snapshot();
                    if self.unify(target, inner_e) {
                        let adj = self.adj_mut(node);
                        adj.derefs = step + 1;
                        adj.overloaded = overloaded;
                        adj.autoref = if ke == K::RefMut { 2 } else { 1 };
                        return Ok(());
                    }
                    self.rollback(snapshot);
                    current = target;
                }
            }
        }
        if ka == K::FnDef && ke == K::FnPtr {
            let def = self.world.tys.a(actual_s);
            let generic = self.world.tys.args_of(actual_s).to_vec();
            let sig = self.world.ext_def_ty(def);
            if !sig.is_none() && self.world.tys.kind(sig) == K::FnPtr {
                let sig = self.world.subst_ty(sig, &generic);
                if self.unify(sig, expected_s) {
                    self.adj_mut(node).coerce = Coerce::FnItemToFnPtr;
                    return Ok(());
                }
            }
            return self.mismatch(node, expected, actual);
        }
        if ka == K::Closure && ke == K::FnPtr {
            let id = self.world.tys.a(actual_s) as usize;
            if !self.world.closures[id].captures.is_empty() {
                return self.mismatch(node, expected, actual);
            }
            let cargs = self.world.tys.args_of(actual_s).to_vec();
            let mut sig_parts: Vec<Ty> = self.world.closures[id]
                .params
                .iter()
                .map(|p| self.world.tys.subst(*p, &cargs))
                .collect();
            sig_parts.push(self.world.subst_ty(self.world.closures[id].ret, &cargs));
            let closure_sig = self.world.tys.fn_ptr(&sig_parts, 0);
            if self.unify(closure_sig, expected_s) {
                self.adj_mut(node).coerce = Coerce::ClosureToFnPtr;
                return Ok(());
            }
            return self.mismatch(node, expected, actual);
        }
        if ka == K::Adt && ke == K::Adt && self.world.tys.a(actual_s) == self.world.tys.a(expected_s) {
            let a_args = self.world.tys.args_of(actual_s).to_vec();
            let e_args = self.world.tys.args_of(expected_s).to_vec();
            if !a_args.is_empty() && a_args.len() == e_args.len() {
                let def = self.world.tys.a(actual_s);
                let path = self.world.path(def);
                let a0 = self.shallow(a_args[0]);
                let e0 = self.shallow(e_args[0]);
                let a0_norm = self.normalize(a0);
                let e0_norm = self.normalize(e0);
                let non_null = self.world.path_eq(def, "core::ptr::non_null::NonNull");
                let is_smart_ptr = non_null || path.ends_with("::Box") || path.ends_with("::Arc") || path.ends_with("::Rc");
                if is_smart_ptr
                    && self.world.tys.kind(e0_norm) == K::Slice
                    && matches!(self.world.tys.kind(a0_norm), K::Array | K::ArrayConst)
                {
                    let elem_a = self.world.tys.inner(a0_norm);
                    let elem_e = self.world.tys.inner(e0_norm);
                    let snap = self.snapshot();
                    let mut rest_ok = true;
                    for (&aa, &ee) in a_args[1..].iter().zip(&e_args[1..]) {
                        if !self.unify(aa, ee) {
                            rest_ok = false;
                            break;
                        }
                    }
                    if rest_ok && self.unify(elem_a, elem_e) {
                        self.adj_mut(node).coerce = Coerce::Unsize;
                        return Ok(());
                    }
                    self.rollback(snap);
                }
                if is_smart_ptr
                    && self.world.tys.kind(e0_norm) == K::Dyn
                    && self.world.tys.kind(a0_norm) == K::Dyn
                    && let (Some((ta, args_a)), Some((te, args_e))) = (
                        self.world.dyn_principal_trait(self.world.tys.a(a0_norm)),
                        self.world.dyn_principal_trait(self.world.tys.a(e0_norm)),
                    )
                {
                    let mut matches_dyn =
                        ta == te && args_a.len() == args_e.len() && args_a.iter().zip(args_e.iter()).all(|(&a, &e)| self.unify(a, e));
                    if !matches_dyn {
                        let mut base_prefix = Vec::with_capacity(args_a.len() + 1);
                        base_prefix.push(a0_norm);
                        base_prefix.extend_from_slice(&args_a);
                        let mut stack = vec![(ta, base_prefix)];
                        let mut visited = Vec::new();
                        while let Some((cur_t, cur_p)) = stack.pop() {
                            if visited.contains(&cur_t) || visited.len() > 32 {
                                continue;
                            }
                            visited.push(cur_t);
                            for (st, sp) in self.world.supertraits(cur_t, &cur_p) {
                                if st == te {
                                    let sargs = if sp.len() > 1 { &sp[1..] } else { &[] };
                                    if sargs.len() == args_e.len() && sargs.iter().zip(args_e.iter()).all(|(&a, &e)| self.unify(a, e)) {
                                        matches_dyn = true;
                                        break;
                                    }
                                }
                                stack.push((st, sp));
                            }
                            if matches_dyn {
                                break;
                            }
                        }
                    }
                    if matches_dyn {
                        let snap = self.snapshot();
                        let mut rest_ok = ta != te || self.unify(a0_norm, e0_norm);
                        for (&aa, &ee) in a_args[1..].iter().zip(&e_args[1..]) {
                            if !self.unify(aa, ee) {
                                rest_ok = false;
                                break;
                            }
                        }
                        if rest_ok {
                            if ta != te {
                                self.adj_mut(node).coerce = Coerce::UnsizeDyn(expected_s);
                            }
                            return Ok(());
                        }
                        self.rollback(snap);
                    }
                }
                if self.world.tys.kind(e0) == K::Dyn
                    && !matches!(
                        self.world.tys.kind(a0),
                        K::Dyn | K::Slice | K::Str | K::Var | K::IntVar | K::FloatVar
                    )
                    && is_smart_ptr
                {
                    let mut rest_ok = true;
                    let snap = self.snapshot();
                    for (&aa, &ee) in a_args[1..].iter().zip(&e_args[1..]) {
                        if !self.unify(aa, ee) {
                            rest_ok = false;
                            break;
                        }
                    }
                    if rest_ok {
                        if let Some((principal, mut args)) = self.world.dyn_principal_trait(self.world.tys.a(e0)) {
                            if self
                                .world
                                .ext
                                .lang
                                .get("iterator")
                                .copied()
                                .is_some_and(|hash| self.world.def_for_hash(hash) == Some(principal))
                                && let Some(expected_item) = self.iter_item_ty(e0, 0)
                                && let Some(actual_item) = self.iter_item_ty(a0, 0)
                                && self.has_unresolved(actual_item)
                                && !self.unify(actual_item, expected_item)
                            {
                                return self.mismatch(node, expected_item, actual_item);
                            }
                            self.infer_object_projections(node, a0, e0)?;
                            args.insert(0, a0);
                            if self.world.tys.kind(a0) == K::Adt && self.has_unresolved(a0) && self.is_ext(principal) && args.len() == 1 {
                                self.infer_impl_predicates(principal, a0, 0)?;
                            }
                            if self.world.tys.kind(a0) == K::Adt && self.has_unresolved(a0) && !self.is_ext(principal) {
                                let snapshot = self.snapshot();
                                if !self.infer_local_predicate(principal, &args, 0)? {
                                    self.rollback(snapshot);
                                }
                            }
                            if args.len() > 1 {
                                self.unify_unique_trait_impl(principal, &args)?;
                            }
                            if non_null && !self.implemented(principal, &args, 0)? {
                                return self.mismatch(node, expected, actual);
                            }
                        }
                        self.adj_mut(node).coerce = Coerce::UnsizeDyn(expected_s);
                        return Ok(());
                    }
                    self.rollback(snap);
                }
                if path.ends_with("::Pin") && a_args.len() == 1 {
                    let a0n = self.normalize(a0);
                    let e0n = self.normalize(e0);
                    let a0k = self.world.tys.kind(a0n);
                    let e0k = self.world.tys.kind(e0n);
                    let pin_unsize = if a0k.is_ref() && e0k.is_ref() && !(a0k == K::Ref && e0k == K::RefMut) {
                        let ia = self.normalize(self.world.tys.inner(a0n));
                        let ie = self.normalize(self.world.tys.inner(e0n));
                        self.world.tys.kind(ie) == K::Dyn
                            && !matches!(
                                self.world.tys.kind(ia),
                                K::Dyn | K::Slice | K::Str | K::Var | K::IntVar | K::FloatVar
                            )
                    } else if a0k == K::Adt && e0k == K::Adt && self.world.tys.a(a0n) == self.world.tys.a(e0n) {
                        let inner_path = self.world.path(self.world.tys.a(a0n));
                        let ia_args = self.world.tys.args_of(a0n).to_vec();
                        let ie_args = self.world.tys.args_of(e0n).to_vec();
                        if !ia_args.is_empty()
                            && ia_args.len() == ie_args.len()
                            && (inner_path.ends_with("::Box") || inner_path.ends_with("::Arc") || inner_path.ends_with("::Rc"))
                        {
                            let ia0_s = self.shallow(ia_args[0]);
                            let ia0 = self.normalize(ia0_s);
                            let ie0_s = self.shallow(ie_args[0]);
                            let ie0 = self.normalize(ie0_s);
                            if self.world.tys.kind(ie0) == K::Slice && matches!(self.world.tys.kind(ia0), K::Array | K::ArrayConst) {
                                let snap = self.snapshot();
                                if self.unify(self.world.tys.inner(ia0), self.world.tys.inner(ie0))
                                    && ia_args[1..].iter().zip(&ie_args[1..]).all(|(&a, &e)| self.unify(a, e))
                                {
                                    self.adj_mut(node).coerce = Coerce::Unsize;
                                    return Ok(());
                                }
                                self.rollback(snap);
                            }
                            if self.world.tys.kind(ie0) == K::Dyn
                                && !matches!(
                                    self.world.tys.kind(ia0),
                                    K::Dyn | K::Slice | K::Str | K::Var | K::IntVar | K::FloatVar
                                )
                            {
                                let snap = self.snapshot();
                                let mut ok = true;
                                for (&aa, &ee) in ia_args[1..].iter().zip(&ie_args[1..]) {
                                    if !self.unify(aa, ee) {
                                        ok = false;
                                        break;
                                    }
                                }
                                if ok {
                                    self.infer_object_projections(node, ia0, ie0)?;
                                } else {
                                    self.rollback(snap);
                                }
                                ok
                            } else {
                                false
                            }
                        } else {
                            false
                        }
                    } else {
                        false
                    };
                    if pin_unsize {
                        if let Some((found, expected)) = self.pinned_future_output(actual_s, expected_s)
                            && !self.unify(found, expected)
                        {
                            return self.mismatch(node, expected, found);
                        }
                        self.adj_mut(node).coerce = Coerce::UnsizeDyn(expected_s);
                        return Ok(());
                    }
                }
            }
        }
        if !self.unify(actual, expected) {
            if (ke == K::Alias && self.world.tys.has_infer(expected_s)) || (ka == K::Alias && self.world.tys.has_infer(actual_s)) {
                self.deferred_projections.push((node, actual, expected));
                return Ok(());
            }
            return self.mismatch(node, expected, actual);
        }
        Ok(())
    }

    pub fn check_block(&mut self, block: u32, expect: Expect) -> R<Ty> {
        let scope = self.scopes.len();
        let const_scope = self.local_consts.len();
        let use_scope = self.local_uses.len();
        let glob_scope = self.local_globs.len();
        let type_scope = self.local_types.len();
        let outer_diverges = self.diverges;
        self.diverges = false;
        let stmts = self.src.children(block);
        for &stmt in &stmts {
            if self.src.kind(stmt) == N::StmtItem
                && let Some(&item) = self.src.children(stmt).first()
            {
                match self.src.kind(item) {
                    N::ItemExternCrate => {
                        let cfg = self.items.cfg_for(self.t.file);
                        if !crate::collect::cfg_off(&self.src, cfg, stmt)
                            && !crate::collect::cfg_off(&self.src, cfg, item)
                            && let Some((name, root)) = crate::collect::extern_binding(self.world, &self.src, item, self.tycx.module)
                        {
                            self.local_uses.push((name, root, true));
                        }
                    }
                    N::ItemMod => {
                        let cfg = self.items.cfg_for(self.t.file);
                        if crate::collect::cfg_off(&self.src, cfg, stmt) || crate::collect::cfg_off(&self.src, cfg, item) {
                            continue;
                        }
                        let Some(&def) = self.items.body_item_defs.get(&(self.t.file, item)) else {
                            return unsupported("uncollected block module", item);
                        };
                        assert_eq!(self.world.kind(def), DefKind::Mod);
                        self.local_uses.push((self.world.def_name[def as usize], def, true));
                    }
                    N::ItemStruct | N::ItemEnum | N::ItemUnion | N::ItemType | N::ItemTrait => {
                        if let Some(&def) = self.items.body_item_defs.get(&(self.t.file, item)) {
                            let sym = self.world.def_name[def as usize];
                            self.local_uses.push((sym, def, true));
                            if self.world.kind(def) == DefKind::Struct
                                && (self.world.def_ctor_fn.contains(def) || self.world.def_fields[def as usize].is_empty())
                            {
                                self.local_uses.push((sym, def, false));
                            }
                        }
                    }
                    N::ItemFn | N::ItemStatic => {
                        if let Some(&def) = self.items.body_item_defs.get(&(self.t.file, item)) {
                            let sym = self.world.def_name[def as usize];
                            self.local_uses.push((sym, def, false));
                        }
                    }
                    _ => {}
                }
            }
        }
        let mut tail = Tys::UNIT;
        let mut has_tail = false;
        let last_active = stmts
            .iter()
            .enumerate()
            .rev()
            .find(|(_, stmt)| {
                let k = self.src.kind(**stmt);
                !(matches!(k, N::StmtExpr | N::StmtSemi | N::StmtLet | N::StmtMac | N::StmtItem)
                    && crate::collect::cfg_off(&self.src, self.items.cfg_for(self.t.file), **stmt))
            })
            .map(|(idx, _)| idx);
        for (index, stmt) in stmts.iter().enumerate() {
            let last = Some(index) == last_active;
            match self.src.kind(*stmt) {
                N::StmtLet => {
                    if crate::collect::cfg_off(&self.src, self.items.cfg_for(self.t.file), *stmt) {
                        continue;
                    }
                    self.check_let(*stmt)?;
                    if index == 0
                        && let Expect::Has(exp_ty) = expect
                        && let Some(sym) = self.world.syms.get("__nr_v")
                        && let Some(&(_, local)) = self.scopes[scope..].iter().find(|&&(name, _)| name == sym)
                    {
                        let local_ty = self.t.locals[local as usize].ty;
                        let snap = self.snapshot();
                        if !self.unify(local_ty, exp_ty) {
                            self.rollback(snap);
                        }
                    }
                }
                N::StmtSemi => {
                    if crate::collect::cfg_off(&self.src, self.items.cfg_for(self.t.file), *stmt) {
                        continue;
                    }
                    let Some(expr) = self
                        .src
                        .children(*stmt)
                        .into_iter()
                        .find(|&c| self.src.kind(c).category() == Category::Expr)
                    else {
                        continue;
                    };
                    self.check_expr(expr, Expect::None)?;
                }
                N::StmtExpr => {
                    if crate::collect::cfg_off(&self.src, self.items.cfg_for(self.t.file), *stmt) {
                        continue;
                    }
                    let Some(expr) = self
                        .src
                        .children(*stmt)
                        .into_iter()
                        .find(|&c| self.src.kind(c).category() == Category::Expr)
                    else {
                        continue;
                    };
                    if last {
                        tail = self.check_expr(expr, expect)?;
                        has_tail = true;
                    } else {
                        let ty = self.check_expr(expr, Expect::Has(Tys::UNIT))?;
                        self.coerce(expr, ty, Tys::UNIT)?;
                    }
                }
                N::StmtEmpty => {}
                N::StmtItem => {
                    let item = self.src.children(*stmt)[0];
                    match self.src.kind(item) {
                        N::ItemType => {
                            if let Some(&def) = self.items.body_item_defs.get(&(self.t.file, item))
                                && !self.world.def_ty[def as usize].is_none()
                            {
                                continue;
                            }
                            if let Some(ty_node) = self
                                .src
                                .children(item)
                                .into_iter()
                                .find(|&c| self.src.kind(c).category() == Category::Ty)
                                && let Some(name_tok) = (self.src.lo(item)..self.src.lo(ty_node)).find(|&t| {
                                    self.src.tok(t).is_ident_like() && self.src.tok(t) != T::KwType && self.src.tok(t) != T::KwPub
                                })
                            {
                                let sym = self.sym(self.src.ident(name_tok));
                                let aliased = self.lower_body_ty(ty_node)?;
                                self.local_types.push((sym, aliased));
                            }
                        }
                        N::ItemUse => {
                            self.collect_local_use_item(item);
                        }
                        N::ItemConst => {
                            let children = self.src.children(item);
                            let mut ty_node = NONE;
                            let mut expr_node = NONE;
                            for child in children {
                                if ty_node == NONE && self.src.kind(child).category() == Category::Ty {
                                    ty_node = child;
                                } else if self.src.kind(child).category() == Category::Expr {
                                    expr_node = child;
                                }
                            }
                            if ty_node == NONE || expr_node == NONE {
                                return unsupported("local const shape", item);
                            }
                            let Some(keyword) = (self.src.after_attrs(item)..self.src.lo(ty_node)).find(|&t| self.src.tok(t) == T::KwConst)
                            else {
                                return unsupported("local const name", item);
                            };
                            let sym = match self.src.tok(keyword + 1) {
                                T::Ident | T::RawIdent => Some(self.sym(self.src.ident(keyword + 1))),
                                T::KwUnderscore => None,
                                _ => return unsupported("local const name", item),
                            };
                            let cty = self.lower_body_ty(ty_node)?;
                            let module = self.tycx.module;
                            let file = self.t.file;
                            let val =
                                crate::collect::eval_const_with_self(self.world, self.items, file, module, self.tycx.self_ty, expr_node, 0)
                                    .or_else(|| {
                                        let mut budget = 500_000u32;
                                        let mut env: Vec<(String, crate::world::ConstVal)> = Vec::new();
                                        for &(lsym, litem) in &self.local_consts {
                                            if let Some((_, lval)) = self.t.body_consts.get(&litem) {
                                                env.push((self.world.syms.str(lsym).to_string(), lval.clone()));
                                            }
                                        }
                                        crate::collect::eval_body_const_call(
                                            self.world,
                                            self.items,
                                            file,
                                            module,
                                            self.tycx.self_ty,
                                            expr_node,
                                            &env,
                                        )
                                        .or_else(|| {
                                            self.eval_const_expr_ext(file, module, self.tycx.self_ty, expr_node, &mut env, 0, &mut budget)
                                        })
                                    });
                            let Some(val) = val else {
                                return unsupported("local const value", item);
                            };
                            if let Some(sym) = sym {
                                self.t.body_consts.insert(item, (cty, val));
                                self.local_consts.push((sym, item));
                            } else {
                                let actual = self.check_expr(expr_node, Expect::Has(cty))?;
                                self.coerce(expr_node, actual, cty)?;
                            }
                        }
                        N::ItemStruct | N::ItemEnum | N::ItemUnion => {
                            let found = self.items.body_item_defs.get(&(self.t.file, item)).copied().or_else(|| {
                                (0..self.world.def_node.len() as u32).find(|&d| {
                                    self.world.def_node[d as usize] == item && self.items.def_file.get(&d).copied() == Some(self.t.file)
                                })
                            });
                            if let Some(def) = found {
                                let sym = self.world.def_name[def as usize];
                                self.local_uses.push((sym, def, true));
                                if self.world.kind(def) == DefKind::Struct
                                    && (self.world.def_ctor_fn.contains(def) || self.world.def_fields[def as usize].is_empty())
                                {
                                    self.local_uses.push((sym, def, false));
                                }
                            }
                        }
                        N::ItemFn => {
                            if let Some(&def) = self.items.body_item_defs.get(&(self.t.file, item)) {
                                let sym = self.world.def_name[def as usize];
                                self.local_uses.push((sym, def, false));
                            }
                        }
                        N::ItemStatic => {
                            if let Some(&def) = self.items.body_item_defs.get(&(self.t.file, item)) {
                                let sym = self.world.def_name[def as usize];
                                self.local_uses.push((sym, def, false));
                            } else {
                                let children = self.src.children(item);
                                let mut ty_node = NONE;
                                let mut expr_node = NONE;
                                for child in children {
                                    if ty_node == NONE && self.src.kind(child).category() == Category::Ty {
                                        ty_node = child;
                                    } else if self.src.kind(child).category() == Category::Expr {
                                        expr_node = child;
                                    }
                                }
                                if ty_node != NONE
                                    && expr_node != NONE
                                    && let Some(name_tok) = (self.src.lo(item)..self.src.lo(ty_node)).find(|&t| {
                                        self.src.tok(t).is_ident_like() && !matches!(self.src.tok(t), T::KwStatic | T::KwMut | T::KwPub)
                                    })
                                {
                                    let sym = self.sym(self.src.ident(name_tok));
                                    let cty = self.lower_body_ty(ty_node)?;
                                    let module = self.tycx.module;
                                    let file = self.t.file;
                                    let val = crate::collect::eval_const_with_self(
                                        self.world,
                                        self.items,
                                        file,
                                        module,
                                        self.tycx.self_ty,
                                        expr_node,
                                        0,
                                    )
                                    .or_else(|| {
                                        let mut budget = 500_000u32;
                                        let mut env: Vec<(String, crate::world::ConstVal)> = Vec::new();
                                        for &(lsym, litem) in &self.local_consts {
                                            if let Some((_, lval)) = self.t.body_consts.get(&litem) {
                                                env.push((self.world.syms.str(lsym).to_string(), lval.clone()));
                                            }
                                        }
                                        self.eval_const_expr_ext(file, module, self.tycx.self_ty, expr_node, &mut env, 0, &mut budget)
                                    });
                                    if let Some(val) = val {
                                        self.t.body_consts.insert(item, (cty, val));
                                        self.local_consts.push((sym, item));
                                    }
                                }
                            }
                        }
                        N::ItemExternBlock => {
                            for child in self.src.children(item) {
                                if let Some(&def) = self.items.body_item_defs.get(&(self.t.file, child)) {
                                    let sym = self.world.def_name[def as usize];
                                    self.local_uses.push((sym, def, false));
                                }
                            }
                        }
                        N::ItemExternCrate | N::ItemMod | N::ItemImpl | N::ItemTrait | N::ItemMacroRules | N::ItemMacro => {}
                        _ => return unsupported("item inside a body", *stmt),
                    }
                }
                N::StmtMac => {
                    if !crate::collect::cfg_off(&self.src, self.items.cfg_for(self.t.file), *stmt) {
                        return unsupported("macro statement", *stmt);
                    }
                }
                N::InnerAttr | N::Attr | N::DocAttr => {}
                k if k.category() == Category::Expr => {
                    self.check_expr(*stmt, Expect::None)?;
                }
                _ => return unsupported("statement kind", *stmt),
            }
        }
        let ty = if has_tail {
            tail
        } else if self.diverges {
            Tys::NEVER
        } else {
            Tys::UNIT
        };
        self.scopes.truncate(scope);
        self.local_consts.truncate(const_scope);
        self.local_uses.truncate(use_scope);
        self.local_globs.truncate(glob_scope);
        self.local_types.truncate(type_scope);
        self.diverges |= outer_diverges;
        self.set_ty(block, ty);
        Ok(ty)
    }

    fn check_let(&mut self, stmt: u32) -> R<()> {
        let children: Vec<u32> = self
            .src
            .children(stmt)
            .into_iter()
            .filter(|c| self.src.kind(*c) != N::Attr)
            .collect();
        let pat = children[0];
        let mut annotated = Ty::NONE;
        let mut init = None;
        let mut else_block = None;
        for child in &children[1..] {
            match self.src.kind(*child).category() {
                Category::Ty => annotated = self.lower_body_ty(*child)?,
                Category::Expr => init = Some(*child),
                _ => {
                    if self.src.kind(*child) == N::LetElse {
                        else_block = self
                            .src
                            .children(*child)
                            .into_iter()
                            .find(|inner| self.src.kind(*inner) == N::Block);
                        if else_block.is_none() {
                            return unsupported("let else shape", *child);
                        }
                    }
                }
            }
        }
        let ty = if annotated.is_none() { self.fresh(K::Var) } else { annotated };
        if let Some(init) = init {
            let expect = if annotated.is_none() {
                Expect::None
            } else {
                Expect::Has(annotated)
            };
            let actual = self.check_expr(init, expect)?;
            if annotated.is_none() {
                let actual_s = self.shallow(actual);
                if self.world.tys.kind(actual_s) == K::Never {
                    self.adj_mut(init).coerce = Coerce::NeverToAny;
                } else if !self.unify(ty, actual) {
                    return self.mismatch(init, ty, actual);
                }
            } else {
                self.coerce(init, actual, ty)?;
            }
        }
        if let Some(else_block) = else_block {
            let saved = self.diverges;
            let else_ty = self.check_block(else_block, Expect::Has(Tys::NEVER))?;
            if self.kind_of(else_ty) != K::Never {
                return type_error("let-else block must diverge", else_block);
            }
            self.diverges = saved;
        }
        self.check_pat(pat, ty, 0)?;
        self.set_ty(stmt, ty);
        Ok(())
    }

    pub fn lower_body_ty(&mut self, node: u32) -> R<Ty> {
        if self.src.kind(node) == N::TyInfer {
            return Ok(self.fresh(K::Var));
        }
        let has_local_imports = !self.local_uses.is_empty() || !self.local_globs.is_empty() || !self.local_types.is_empty();
        if !contains_infer(&self.src, node) && !has_local_imports {
            return self.tycx.lower_ty(self.world, node);
        }
        match self.src.kind(node) {
            N::TyParen => self.lower_body_ty(self.src.children(node)[0]),
            N::TyRef => {
                let children = self.src.children(node);
                let inner = self.lower_body_ty(*children.last().expect("ref target"))?;
                let mutable = (self.src.lo(node)..self.src.lo(*children.last().expect("ref target"))).any(|t| self.src.tok(t) == T::KwMut);
                Ok(self.world.tys.reference(inner, mutable))
            }
            N::TyPtr => {
                let children = self.src.children(node);
                let inner = self.lower_body_ty(*children.last().expect("ptr target"))?;
                let mutable = self.src.tok(self.src.lo(node) + 1) == T::KwMut;
                Ok(self.world.tys.ptr(inner, mutable))
            }
            N::TySlice => {
                let inner = self.lower_body_ty(self.src.children(node)[0])?;
                Ok(self.world.tys.slice(inner))
            }
            N::TyArray => {
                let children = self.src.children(node);
                let inner = self.lower_body_ty(children[0])?;
                let len = children[1];
                if self.src.kind(len) == N::ExprUnderscore {
                    let inferred = self.fresh(K::Var);
                    return Ok(self.world.tys.array_const(inner, inferred));
                }
                let mut found_len = crate::collect::eval_const_usize(self.world, self.items, self.t.file, self.tycx.module, len, 0);
                if found_len.is_none() && self.src.kind(len) == N::ExprPath {
                    let pnode = self.src.children(len).first().copied().unwrap_or(len);
                    let psegs = segments(&self.src, pnode);
                    if psegs.len() == 1
                        && let Some(sym) = self.world.syms.get(seg_name(&self.src, psegs[0]))
                        && let Some(&(_, item)) = self.local_consts.iter().rev().find(|(s, _)| *s == sym)
                        && let Some(&(_, crate::world::ConstVal::Int(v))) = self.t.body_consts.get(&item)
                    {
                        found_len = u32::try_from(v).ok();
                    }
                }
                if found_len.is_none() {
                    let mut budget = ARRAY_LEN_EVAL_STEPS_MAX;
                    let mut env: Vec<(String, crate::world::ConstVal)> = Vec::new();
                    for &(lsym, litem) in &self.local_consts {
                        if let Some((_, lval)) = self.t.body_consts.get(&litem) {
                            env.push((self.world.syms.str(lsym).to_string(), lval.clone()));
                        }
                    }
                    if let Some(crate::world::ConstVal::Int(v)) =
                        self.eval_const_expr_ext(self.t.file, self.tycx.module, self.tycx.self_ty, len, &mut env, 0, &mut budget)
                    {
                        found_len = u32::try_from(v).ok();
                    }
                }
                if let Some(value) = found_len {
                    return Ok(self.world.tys.array(inner, value));
                }
                let mut sym_env: Vec<(String, Ty)> = Vec::new();
                for &(lsym, litem) in &self.local_consts {
                    if let Some((_, lval)) = self.t.body_consts.get(&litem) {
                        let cty = match lval {
                            crate::world::ConstVal::Int(v) => Some(self.world.tys.const_int_u128(*v)),
                            crate::world::ConstVal::Bool(b) => Some(self.world.tys.const_int(u32::from(*b))),
                            crate::world::ConstVal::Char(c) => Some(self.world.tys.const_int(*c)),
                            _ => None,
                        };
                        if let Some(cty) = cty {
                            sym_env.push((self.world.syms.str(lsym).to_string(), cty));
                        }
                    }
                }
                if let Some(len_ty) = self.tycx.lower_const_arg_with_env(self.world, len, &mut sym_env) {
                    return Ok(self.world.tys.array_const(inner, len_ty));
                }
                unsupported("array length that is not a literal", node)
            }
            N::TyTuple => {
                let mut elems = Vec::new();
                for child in self.src.children(node) {
                    elems.push(self.lower_body_ty(child)?);
                }
                Ok(self.world.tys.tuple(&elems))
            }
            N::TyPath => {
                let path = self.src.children(node)[0];
                if self
                    .src
                    .children(path)
                    .first()
                    .is_some_and(|&c| self.src.kind(c).category() == nanorust_syntax::Category::Ty)
                {
                    let scoped = TyCx {
                        body_scope: &self.local_uses,
                        params: self.tycx.params.clone(),
                        ..self.tycx
                    };
                    return scoped.lower_ty(self.world, node);
                }
                let segs = segments(&self.src, path);
                let last = *segs.last().expect("segment");
                let Some(generic) = seg_generic_args(&self.src, last) else {
                    if segs.len() == 1 {
                        let name_text = seg_name(&self.src, segs[0]);
                        let sym = self.sym(name_text);
                        if let Some(&(_, aliased)) = self.local_types.iter().rev().find(|&&(s, _)| s == sym) {
                            return Ok(aliased);
                        }
                        if let Some(def) = self.lookup_local_use(sym, true) {
                            return match self.world.kind(def) {
                                DefKind::Struct | DefKind::Enum | DefKind::Union => Ok(self.world.tys.adt(def, &[])),
                                DefKind::TyAlias => {
                                    let alias_ty = self.world.ext_def_ty(def);
                                    if alias_ty.is_none() {
                                        self.tycx.lower_ty(self.world, node)
                                    } else {
                                        Ok(alias_ty)
                                    }
                                }
                                _ => self.tycx.lower_ty(self.world, node),
                            };
                        }
                    }
                    return self.tycx.lower_ty(self.world, node);
                };
                let resolved = if segs.len() == 1 {
                    let sym = self.sym(seg_name(&self.src, segs[0]));
                    let all_lt = self.src.children(generic).iter().all(|&a| self.src.kind(a) == N::Lifetime);
                    if all_lt && let Some(&(_, aliased)) = self.local_types.iter().rev().find(|&&(s, _)| s == sym) {
                        return Ok(aliased);
                    }
                    self.lookup_local_use(sym, true)
                        .map(PathRes::Def)
                        .or_else(|| self.tycx.resolve_path(self.world, path).map(|(r, _)| r))
                } else {
                    self.tycx.resolve_path(self.world, path).map(|(r, _)| r)
                };
                let Some(PathRes::Def(def)) = resolved else {
                    return unsupported("partially inferred type", node);
                };
                if !matches!(
                    self.world.kind(def),
                    DefKind::Struct | DefKind::Enum | DefKind::Union | DefKind::TyAlias
                ) {
                    return unsupported("partially inferred type", node);
                }
                let mut lowered = Vec::new();
                for arg in self.src.children(generic) {
                    let ak = self.src.kind(arg);
                    if ak == N::Lifetime {
                        continue;
                    }
                    if ak == N::ConstArg {
                        if let Some(cty) = self.lower_body_const_arg(arg) {
                            lowered.push(cty);
                        } else {
                            return unsupported("partially inferred type", node);
                        }
                    } else if ak.category() == Category::Ty {
                        let ty = match self.lower_body_ty(arg) {
                            Ok(t) => t,
                            Err(err) => match self.lower_body_const_arg(arg) {
                                Some(cty) => cty,
                                None => return Err(err),
                            },
                        };
                        lowered.push(ty);
                    } else {
                        return unsupported("partially inferred type", node);
                    }
                }
                let mut fresh = self.fresh_args(def)?;
                let kinds = self.world.param_kinds(def);
                let mut type_indices = Vec::new();
                for (idx, &param_ty) in fresh.iter().enumerate() {
                    let is_lt = kinds
                        .as_ref()
                        .and_then(|ks| ks.get(idx))
                        .is_some_and(|k| *k == nanorust_export::schema::PARAM_LIFETIME)
                        || self.world.tys.kind(param_ty) == K::Region;
                    if !is_lt {
                        type_indices.push(idx);
                    }
                }
                if lowered.len() > type_indices.len() {
                    return unsupported("partially inferred type", node);
                }
                let supplied = lowered.len();
                for (idx, ty) in type_indices.iter().copied().zip(lowered) {
                    let _ = self.unify(fresh[idx], ty);
                }
                for &idx in type_indices.iter().skip(supplied) {
                    let default = if self.is_ext(def) {
                        self.world.param_default(def, idx)
                    } else {
                        crate::collect::local_param_default(self.world, self.items, def, idx)
                    };
                    if let Some(default) = default {
                        let resolved = self.world.subst_ty(default, &fresh[..idx]);
                        fresh[idx] = resolved;
                    }
                }
                if self.world.kind(def) == DefKind::TyAlias {
                    self.t.read_defs.push(def);
                    let target = crate::collect::ensure_ty_alias_lowered(self.world, self.items, def).unwrap_or(Ty::NONE);
                    if target.is_none() {
                        return unsupported("partially inferred type", node);
                    }
                    return Ok(self.world.subst_ty(target, &fresh));
                }
                Ok(self.world.tys.adt(def, &fresh))
            }
            _ if !contains_infer(&self.src, node) => self.tycx.lower_ty(self.world, node),
            _ => unsupported("partially inferred type", node),
        }
    }

    fn check_pat(&mut self, pat: u32, expected: Ty, mode: u8) -> R<()> {
        let kind = self.src.kind(pat);
        let mut expected = expected;
        let mut mode = mode;
        let body_const = if kind == N::PatIdent && !self.local_consts.is_empty() && self.src.hi(pat) == self.src.lo(pat) + 1 {
            let sym = self.sym(self.src.ident(self.src.lo(pat)));
            self.lookup_body_const(sym)
        } else {
            None
        };
        let ident_def = if kind == N::PatIdent && body_const.is_none() {
            self.pat_ident_def(pat)?
        } else {
            None
        };
        let constant = match kind {
            N::PatIdent => match body_const {
                Some((item, ty)) => Some((Res::BodyConst(item), ty)),
                None => match ident_def {
                    Some(def) if self.world.kind(def) == DefKind::Const => Some(self.pattern_constant(def, pat)?),
                    Some(def) if self.world.kind(def) == DefKind::Static => return unsupported("constant pattern", pat),
                    _ => None,
                },
            },
            N::PatPath => match self.resolve_value_path(self.src.children(pat)[0])? {
                ValueRes::Def(def, _) if matches!(self.world.kind(def), DefKind::Const | DefKind::AssocConst) => {
                    Some(self.pattern_constant(def, pat)?)
                }
                ValueRes::Assoc(def, impl_self, self_ty) if !impl_self.is_none() && self.world.kind(def) == DefKind::AssocConst => {
                    let (res, raw) = self.pattern_constant(def, pat)?;
                    let args = self.inherent_item_args(def, impl_self, self_ty, pat)?;
                    let tuple = self.world.tys.tuple(&args);
                    self.set_args(pat, tuple);
                    Some((res, self.world.subst_ty(raw, &args)))
                }
                ValueRes::NonZeroConst(ty, value) => {
                    self.t.body_consts.insert(pat, (ty, value));
                    Some((Res::BodyConst(pat), ty))
                }
                ValueRes::PrimConst(kind, sym) => {
                    let Some((ty, _)) = crate::collect::prim_assoc_const(kind, self.world.syms.str(sym)) else {
                        return unsupported("primitive const pattern", pat);
                    };
                    Some((Res::PrimConst(kind, sym), ty))
                }
                _ => None,
            },
            _ => None,
        };
        if let Some((res, ty)) = constant {
            if !self.unify(ty, expected) {
                return self.mismatch(pat, expected, ty);
            }
            self.set_ty(pat, expected);
            self.set_res(pat, res);
            return Ok(());
        }
        if !matches!(kind, N::PatIdent | N::PatWild | N::PatRef | N::PatParen | N::PatOr) || ident_def.is_some() {
            let keep_ref = kind == N::PatLit && self.pat_lit_is_str(pat);
            let mut derefs = 0u8;
            loop {
                let s = self.normalize(expected);
                let k = self.world.tys.kind(s);
                if k.is_ref() && !keep_ref {
                    derefs += 1;
                    mode = if k == K::RefMut && mode != 1 { 2 } else { 1 };
                    expected = self.world.tys.inner(s);
                } else {
                    break;
                }
            }
            self.adj_mut(pat).derefs = derefs;
        }
        self.set_ty(pat, expected);
        match kind {
            N::PatWild | N::PatRest => Ok(()),
            N::PatParen => {
                let inner = self.src.children(pat)[0];
                self.check_pat(inner, expected, mode)
            }
            N::PatIdent => {
                if let Some(def) = ident_def {
                    let ty = self.ctor_self_ty(def)?;
                    if !self.unify(ty, expected) {
                        return self.mismatch(pat, expected, ty);
                    }
                    self.set_res(pat, Res::Def(def));
                    return Ok(());
                }
                let token = self.src.first_ident(pat).ok_or(Error::Unsupported("binding name", pat))?;
                let by_ref_kw = self.src.tok(self.src.lo(pat)) == T::KwRef;
                let mutable_kw = (self.src.lo(pat)..token).any(|tok| self.src.tok(tok) == T::KwMut);
                let name = self.sym(self.src.ident(token));
                let (by_ref, mutable, ty, sub_mode) = if by_ref_kw {
                    let by_ref = if mutable_kw { 2 } else { 1 };
                    (by_ref, false, self.world.tys.reference(expected, mutable_kw), mode)
                } else if mode != 0 {
                    if mutable_kw {
                        if self.world.needs_drop(expected) == Some(true) {
                            return unsupported("mut binding under a default binding mode", pat);
                        }
                        (0, true, expected, 0)
                    } else {
                        (mode, false, self.world.tys.reference(expected, mode == 2), mode)
                    }
                } else {
                    (0, mutable_kw, expected, mode)
                };
                if let Some(sub) = self.src.children(pat).first().copied() {
                    let prev_locals = self.t.locals.len();
                    self.check_pat(sub, expected, sub_mode)?;
                    if by_ref == 0 && self.world.needs_drop(expected) != Some(false) {
                        let sub_all_copy = self.t.locals[prev_locals..]
                            .iter()
                            .all(|l| l.by_ref != 0 || self.world.needs_drop(l.ty) == Some(false));
                        if !sub_all_copy {
                            return unsupported("binding by move with a subpattern", pat);
                        }
                    }
                }
                self.adj_mut(pat).autoref = by_ref;
                let local = self.add_local(name, ty, mutable, by_ref, pat);
                self.set_res(pat, Res::Local(local));
                Ok(())
            }
            N::PatLit => {
                let expr = self.src.children(pat)[0];
                let ty = self.check_expr(expr, Expect::Has(expected))?;
                if !self.unify(ty, expected) {
                    let s_exp0 = self.shallow(expected);
                    let s_exp = self.normalize(s_exp0);
                    let s_ty0 = self.shallow(ty);
                    let s_ty = self.normalize(s_ty0);
                    let exp_inner = if self.world.tys.kind(s_exp).is_ref() {
                        let i0 = self.shallow(self.world.tys.inner(s_exp));
                        Some(self.normalize(i0))
                    } else {
                        None
                    };
                    let ty_inner = if self.world.tys.kind(s_ty).is_ref() {
                        let i0 = self.shallow(self.world.tys.inner(s_ty));
                        Some(self.normalize(i0))
                    } else {
                        None
                    };
                    let exp_ok = if let Some(ei) = exp_inner
                        && self.world.tys.kind(ei) == K::Slice
                    {
                        let e0 = self.shallow(self.world.tys.inner(ei));
                        self.normalize(e0) == Tys::U8
                    } else {
                        false
                    };
                    let ty_ok = if let Some(ti) = ty_inner
                        && self.world.tys.kind(ti) == K::Array
                    {
                        let e0 = self.shallow(self.world.tys.inner(ti));
                        self.normalize(e0) == Tys::U8
                    } else {
                        false
                    };
                    let byte_slice_match = exp_ok && ty_ok;
                    if !byte_slice_match {
                        return self.mismatch(pat, expected, ty);
                    }
                }
                Ok(())
            }
            N::PatRange => {
                let expected = self.normalize(expected);
                for bound in self.src.children(pat) {
                    let ty = self.check_expr(bound, Expect::Has(expected))?;
                    if !self.unify(ty, expected) {
                        return self.mismatch(bound, expected, ty);
                    }
                }
                let expected = self.normalize(expected);
                let k = self.world.tys.kind(expected);
                if !(k.is_int() || k == K::Char || k.is_infer()) {
                    return unsupported("range pattern on this type", pat);
                }
                Ok(())
            }
            N::PatTuple => {
                let elems = self.src.children(pat);
                let rest = elems.iter().position(|elem| self.src.kind(*elem) == N::PatRest);
                let mut cur = expected;
                let mut mode = mode;
                let mut derefs = 0u8;
                loop {
                    let s0 = self.normalize(cur);
                    let k0 = self.world.tys.kind(s0);
                    if k0 == K::Ref {
                        cur = self.world.tys.inner(s0);
                        mode = 1;
                        derefs += 1;
                    } else if k0 == K::RefMut {
                        cur = self.world.tys.inner(s0);
                        if mode == 0 {
                            mode = 2;
                        }
                        derefs += 1;
                    } else {
                        break;
                    }
                }
                if derefs > 0 {
                    self.adj_mut(pat).derefs = derefs;
                }
                let expected = cur;
                let mut s = self.shallow(expected);
                if self.world.tys.kind(s) == K::Var {
                    for index in 0..self.try_err_defaults.len() {
                        let (target, source) = self.try_err_defaults[index];
                        if self.shallow(target) == s {
                            let tuple = self.shallow(source);
                            if self.world.tys.kind(tuple) == K::Tuple && self.unify(s, tuple) {
                                s = tuple;
                                break;
                            }
                        }
                    }
                }
                let count = if rest.is_some() {
                    if self.world.tys.kind(s) != K::Tuple {
                        return unsupported("rest pattern on an uninferred tuple", pat);
                    }
                    self.world.tys.args_of(s).len()
                } else {
                    elems.len()
                };
                let field_tys: Vec<Ty> = if self.world.tys.kind(s) == K::Tuple {
                    self.world.tys.args_of(s).to_vec()
                } else {
                    let vars: Vec<Ty> = (0..count).map(|_| self.fresh(K::Var)).collect();
                    let tuple = self.world.tys.tuple(&vars);
                    if !self.unify(tuple, expected) {
                        if self.world.tys.kind(s) == K::Alias && self.world.tys.has_infer(s) {
                            self.deferred_projections.push((pat, tuple, expected));
                        } else {
                            return self.mismatch(pat, expected, tuple);
                        }
                    }
                    vars
                };
                if field_tys.len() < elems.len() - rest.map_or(0, |_| 1) || (rest.is_none() && field_tys.len() != elems.len()) {
                    return type_error("tuple pattern arity", pat);
                }
                self.check_seq_pats(&elems, &field_tys, rest, mode)
            }
            N::PatRef => {
                let inner = self.src.children(pat)[0];
                let mutable = self.src.tok(self.src.lo(pat) + 1) == T::KwMut;
                let s = self.shallow(expected);
                let k = self.world.tys.kind(s);
                let pointee = if k.is_ref() {
                    if mutable && k != K::RefMut {
                        return type_error("mismatched &mut pattern", pat);
                    }
                    self.world.tys.inner(s)
                } else {
                    let var = self.fresh(K::Var);
                    let reference = self.world.tys.reference(var, mutable);
                    if !self.unify(reference, expected) {
                        return self.mismatch(pat, expected, reference);
                    }
                    var
                };
                let _ = mode;
                self.check_pat(inner, pointee, 0)
            }
            N::PatOr => {
                let alts = self.src.children(pat);
                let base_scope = self.scopes.len();
                self.check_pat(alts[0], expected, mode)?;
                let first_bindings: Vec<(u32, u32)> = self.scopes[base_scope..].to_vec();
                for alt in &alts[1..] {
                    let alt_start = self.scopes.len();
                    self.check_pat(*alt, expected, mode)?;
                    let alt_bindings: Vec<(u32, u32)> = self.scopes.drain(alt_start..).collect();
                    if alt_bindings.len() != first_bindings.len() {
                        return unsupported("bindings inside or-patterns", pat);
                    }
                    let mut remap: std::collections::BTreeMap<u32, u32> = std::collections::BTreeMap::new();
                    for (name, alt_local) in alt_bindings {
                        let Some(&(_, first_local)) = first_bindings.iter().find(|(n, _)| *n == name) else {
                            return unsupported("bindings inside or-patterns", pat);
                        };
                        let first_info = self.t.locals[first_local as usize];
                        let alt_info = self.t.locals[alt_local as usize];
                        let explicit_ref = |node| self.src.tok(self.src.lo(node)) == T::KwRef;
                        if first_info.mutable != alt_info.mutable
                            || explicit_ref(first_info.node) != explicit_ref(alt_info.node)
                            || !self.unify(first_info.ty, alt_info.ty)
                        {
                            return unsupported("bindings inside or-patterns", pat);
                        }
                        remap.insert(alt_local, first_local);
                    }
                    if !remap.is_empty() {
                        self.remap_pat_locals(*alt, &remap);
                    }
                }
                Ok(())
            }
            N::PatPath => {
                let def = self.resolve_ctor_path(self.src.children(pat)[0], expected, pat)?;
                self.set_res(pat, Res::Def(def));
                Ok(())
            }
            N::PatTupleStruct => {
                let children = self.src.children(pat);
                let path = children[0];
                let variant = self.resolve_ctor_path(path, expected, pat)?;
                let fields = self.world.def_fields[variant as usize].clone();
                let args = self.adt_args_of(expected);
                let field_tys: Vec<Ty> = fields.iter().map(|field| self.world.subst_ty(field.ty, &args)).collect();
                let elems = &children[1..];
                let rest = elems.iter().position(|elem| self.src.kind(*elem) == N::PatRest);
                if (rest.is_none() && elems.len() != field_tys.len()) || elems.len() - rest.map_or(0, |_| 1) > field_tys.len() {
                    return type_error("tuple struct pattern arity", pat);
                }
                self.set_res(pat, Res::Def(variant));
                self.check_seq_pats(elems, &field_tys, rest, mode)
            }
            N::PatStruct => {
                let children = self.src.children(pat);
                let path = children[0];
                let variant = self.resolve_ctor_path(path, expected, pat)?;
                self.set_res(pat, Res::Def(variant));
                let fields = self.world.def_fields[variant as usize].clone();
                let args = self.adt_args_of(expected);
                let mut seen = DenseBitSet::new_empty(fields.len());
                let mut rest = false;
                for field_pat in &children[1..] {
                    match self.src.kind(*field_pat) {
                        N::FieldsRest => rest = true,
                        N::FieldPat => {
                            let token = self.src.lo(*field_pat);
                            let shorthand = self.src.children(*field_pat);
                            let name_token =
                                if self.src.tok(token) == T::Ident || self.src.tok(token) == T::RawIdent || self.src.tok(token) == T::Int {
                                    if self.src.tok(token + 1) == T::Colon {
                                        token
                                    } else {
                                        self.src.first_ident(*field_pat).unwrap_or(token)
                                    }
                                } else {
                                    self.src.first_ident(*field_pat).unwrap_or(token)
                                };
                            let name = self.sym(self.src.ident(name_token));
                            let Some(index) = fields.iter().position(|field| field.name == name) else {
                                return type_error("no such field in pattern", *field_pat);
                            };
                            if !seen.insert(index) {
                                return type_error("duplicate field in pattern", *field_pat);
                            }
                            if self.world.kind(variant) != DefKind::Variant && !self.field_visible(variant, index) {
                                return type_error("private field in pattern", *field_pat);
                            }
                            let ty = self.world.subst_ty(fields[index].ty, &args);
                            self.set_res(*field_pat, Res::Field(index as u32));
                            let inner = shorthand[0];
                            self.check_pat(inner, ty, mode)?;
                        }
                        _ => return unsupported("struct pattern member", *field_pat),
                    }
                }
                if self.world.kind(variant) == DefKind::Union {
                    if rest || seen.count() != 1 {
                        return type_error("union pattern requires one field", pat);
                    }
                } else if !rest && seen.count() != seen.domain_size() {
                    return type_error("missing fields in pattern", pat);
                }
                Ok(())
            }
            N::PatSlice => {
                let elems = self.src.children(pat);
                let rest = elems.iter().position(|elem| {
                    let k = self.src.kind(*elem);
                    k == N::PatRest
                        || (k == N::PatIdent && self.src.children(*elem).first().is_some_and(|c| self.src.kind(*c) == N::PatRest))
                });
                let s = self.normalize(expected);
                let (elem_ty, fixed_len) = match self.world.tys.kind(s) {
                    K::Slice => (self.world.tys.inner(s), None),
                    K::Array => (self.world.tys.inner(s), Some(self.world.tys.b(s) as usize)),
                    K::ArrayConst => {
                        let inner = self.world.tys.inner(s);
                        let len_ty = self.shallow(Ty(self.world.tys.b(s)));
                        if rest.is_none() {
                            let want = self.world.tys.const_int(elems.len() as u32);
                            let _ = self.unify(len_ty, want);
                            (inner, Some(elems.len()))
                        } else if self.world.tys.kind(len_ty) == K::ConstInt {
                            (inner, Some(self.world.tys.const_int_val(len_ty) as usize))
                        } else {
                            (inner, None)
                        }
                    }
                    K::Var if rest.is_none() => {
                        let elem = self.fresh(K::Var);
                        let arr = self.world.tys.array(elem, elems.len() as u32);
                        let _ = self.unify(s, arr);
                        (elem, Some(elems.len()))
                    }
                    _ => return unsupported("slice pattern", pat),
                };
                if let Some(len) = fixed_len {
                    let min = elems.len() - usize::from(rest.is_some());
                    if (rest.is_none() && len != min) || len < min {
                        return type_error("slice pattern length", pat);
                    }
                }
                for (idx, &elem) in elems.iter().enumerate() {
                    if Some(idx) == rest {
                        if self.src.kind(elem) == N::PatIdent {
                            let rest_ty = self.world.tys.slice(elem_ty);
                            self.check_pat(elem, rest_ty, mode)?;
                        }
                        continue;
                    }
                    self.check_pat(elem, elem_ty, mode)?;
                }
                Ok(())
            }
            N::PatBox => unsupported("box pattern", pat),
            _ => unsupported("pattern kind", pat),
        }
    }

    fn check_seq_pats(&mut self, elems: &[u32], field_tys: &[Ty], rest: Option<usize>, mode: u8) -> R<()> {
        for (index, elem) in elems.iter().enumerate() {
            if Some(index) == rest {
                continue;
            }
            let field = match rest {
                Some(position) if index > position => field_tys.len() - (elems.len() - index),
                _ => index,
            };
            self.check_pat(*elem, field_tys[field], mode)?;
        }
        Ok(())
    }

    fn pat_lit_is_str(&self, pat: u32) -> bool {
        let expr = self.src.children(pat)[0];
        self.src.kind(expr) == N::ExprLit && matches!(self.src.tok(self.src.lo(expr)), T::Str | T::RawStr | T::ByteStr | T::RawByteStr)
    }

    fn pattern_constant(&mut self, def: u32, pat: u32) -> R<(Res, Ty)> {
        if !self.world.const_values.contains_key(&def) && self.world.ext_const_val(def).is_none() {
            let mut budget = 2_000_000u32;
            if self.eval_const_def_ext(def, 0, &mut budget).is_none() {
                return unsupported("constant pattern", pat);
            }
        }
        let ty = self.world.ext_def_ty(def);
        if ty.is_none() {
            return unsupported("constant pattern", pat);
        }
        Ok((Res::Def(def), ty))
    }

    fn pat_ident_def(&mut self, pat: u32) -> R<Option<u32>> {
        if !self.src.children(pat).is_empty() || self.src.hi(pat) != self.src.lo(pat) + 1 {
            return Ok(None);
        }
        let text = self.src.ident(self.src.lo(pat));
        let sym = self.sym(text);
        let Some(def) = self
            .lookup_local_use(sym, false)
            .or_else(|| crate::collect::lookup_in(self.world, self.items, self.tycx.module, sym, false, 0))
        else {
            return Ok(None);
        };
        Ok(match self.world.kind(def) {
            DefKind::Const | DefKind::Static => Some(def),
            DefKind::Struct | DefKind::Variant => {
                let adt = if self.world.kind(def) == DefKind::Variant {
                    self.world.def_parent[def as usize]
                } else {
                    def
                };
                self.require_ctor_fields(adt, pat)?;
                (!self.world.def_ctor_fn.contains(def) && self.world.def_fields[def as usize].is_empty()).then_some(def)
            }
            _ => None,
        })
    }

    fn adt_args_of(&mut self, ty: Ty) -> Vec<Ty> {
        let s = self.normalize(ty);
        if self.world.tys.kind(s) == K::Adt {
            self.world.tys.args_of(s).to_vec()
        } else {
            Vec::new()
        }
    }

    fn ctor_self_ty(&mut self, def: u32) -> R<Ty> {
        let adt = if self.world.kind(def) == DefKind::Variant {
            self.world.def_parent[def as usize]
        } else {
            def
        };
        self.require_ctor_fields(adt, NONE)?;
        let args = self.fresh_args(adt)?;
        Ok(self.world.tys.adt(adt, &args))
    }

    fn require_ctor_fields(&mut self, adt: u32, node: u32) -> R<()> {
        if self.is_ext(adt) && !self.world.load_adt(adt) {
            return unsupported("extern type whose fields did not import", node);
        }
        if self.world.def_ty[adt as usize] == Tys::ERROR {
            return unsupported("type whose fields did not lower", node);
        }
        Ok(())
    }

    pub fn is_ext(&self, def: u32) -> bool {
        !self.items.def_file.contains_key(&def) && self.world.ext.def_src.contains_key(&def)
    }

    fn is_lifetime_param(&self, def: u32, index: usize, name: Option<u32>) -> bool {
        if let Some(kind) = self.world.def_param_kinds.get(&def).and_then(|kinds| kinds.get(index)) {
            return *kind == nanorust_export::schema::PARAM_LIFETIME;
        }
        name.is_some_and(|sym| sym != NONE && self.world.syms.str(sym).starts_with('\''))
    }

    fn fresh_args_into(&mut self, def: u32, out: &mut Vec<Ty>) -> R<()> {
        out.clear();
        if self.world.ext.def_src.contains_key(&def) {
            if let Some((start, len)) = self.world.param_kinds_range(def) {
                let s = start as usize;
                let n = len as usize;
                out.reserve(n);
                for i in 0..n {
                    let kind = self.world.ext.param_kinds_pool[s + i];
                    match kind {
                        nanorust_export::schema::PARAM_LIFETIME => out.push(Tys::REGION),
                        nanorust_export::schema::PARAM_TYPE | nanorust_export::schema::PARAM_CONST => {
                            out.push(self.fresh(K::Var));
                        }
                        _ => return unsupported("const generic parameter", NONE),
                    }
                }
            }
            return Ok(());
        }
        let count = self.world.def_params[def as usize] as usize;
        let names = self.items.params.get(&def);
        out.reserve(count);
        for index in 0..count {
            let is_lifetime = self.is_lifetime_param(def, index, names.and_then(|list| list.get(index)).copied());
            if is_lifetime {
                out.push(Tys::REGION);
            } else {
                out.push(self.fresh(K::Var));
            }
        }
        Ok(())
    }

    fn fresh_args(&mut self, def: u32) -> R<Vec<Ty>> {
        let mut out = Vec::new();
        self.fresh_args_into(def, &mut out)?;
        Ok(out)
    }

    fn braced_ctor_ty(&mut self, path: u32) -> R<Option<Ty>> {
        let segs = segments(&self.src, path);
        let Some(&last) = segs.last() else { return Ok(None) };
        if self.src.tok(self.src.lo(path)) == T::Lt || seg_name(&self.src, segs[0]) == "Self" {
            if segs.len() > 1
                && let Ok(projected) = self.tycx.lower_ty(self.world, path)
                && let ty = self.normalize(projected)
                && self.world.tys.kind(ty) == K::Adt
                && matches!(self.world.kind(self.world.tys.a(ty)), DefKind::Struct | DefKind::Union)
            {
                return Ok(Some(ty));
            }
            return Ok(None);
        }
        if segs.len() == 1
            && let Some(sym) = self.world.syms.get(seg_name(&self.src, last))
            && let Some(&(_, ty)) = self.local_types.iter().rev().find(|&&(name, _)| name == sym)
        {
            if seg_generic_args(&self.src, last).is_some() {
                return unsupported("generic arguments on a block type alias", path);
            }
            return Ok(Some(ty));
        }
        let Some(PathRes::Def(def)) = self.resolve_body_path(&segs) else {
            return Ok(None);
        };
        match self.world.kind(def) {
            DefKind::Struct | DefKind::Union => {
                let args = self.type_path_args(def, last)?;
                Ok(Some(self.world.tys.adt(def, &args)))
            }
            DefKind::TyAlias => {
                self.t.read_defs.push(def);
                self.set_res(path, Res::Def(def));
                if let Some(&file) = self.items.def_file.get(&def) {
                    let src = self.items.files[file as usize].src();
                    let node = self.world.def_node[def as usize];
                    let owner = crate::collect::module_of(self.world, def);
                    if !self.declaration_visible(owner, src, node) {
                        return type_error("private type alias", path);
                    }
                    if let Some(generic) = seg_generic_args(&self.src, last) {
                        let supplied = self
                            .src
                            .children(generic)
                            .into_iter()
                            .filter(|&arg| self.src.kind(arg) == N::Lifetime)
                            .count();
                        if supplied != 0 {
                            let declared = src
                                .first_child_of_kind(node, N::Generics)
                                .map(|params| {
                                    src.children(params)
                                        .into_iter()
                                        .filter(|&p| src.kind(p) == N::LifetimeParam)
                                        .count()
                                })
                                .unwrap_or(0);
                            if supplied != declared {
                                return type_error("wrong number of lifetime arguments on type alias", path);
                            }
                        }
                    }
                }
                let target = crate::collect::ensure_ty_alias_lowered(self.world, self.items, def).unwrap_or(Ty::NONE);
                if target.is_none() || target == Tys::ERROR {
                    return unsupported("type alias used before it is lowered", path);
                }
                let args = self.type_path_args(def, last)?;
                Ok(Some(self.world.subst_ty(target, &args)))
            }
            _ => Ok(None),
        }
    }

    fn resolve_ctor_path(&mut self, path: u32, expected: Ty, node: u32) -> R<u32> {
        if matches!(self.src.kind(node), N::ExprStruct | N::PatStruct)
            && let Some(ty) = self.braced_ctor_ty(path)?
        {
            if self.world.tys.kind(ty) != K::Adt {
                return type_error("expected a struct or union", node);
            }
            let def = self.world.tys.a(ty);
            if !matches!(self.world.kind(def), DefKind::Struct | DefKind::Union) {
                return type_error("expected a struct or union", node);
            }
            self.require_ctor_fields(def, node)?;
            if !self.unify(ty, expected) {
                return self.mismatch(node, expected, ty);
            }
            return Ok(def);
        }
        let def = match self.resolve_value_path(path)? {
            ValueRes::Def(def, _) if matches!(self.world.kind(def), DefKind::Struct | DefKind::Variant | DefKind::Union) => def,
            ValueRes::TypeDef(def) if matches!(self.world.kind(def), DefKind::Struct | DefKind::Union) => def,
            ValueRes::SelfCtor(ty) => {
                if ty.is_none() || self.world.tys.kind(ty) != K::Adt {
                    return unsupported("Self constructor of a non-ADT", node);
                }
                let def = self.world.tys.a(ty);
                self.require_ctor_fields(def, node)?;
                if !self.unify(ty, expected) {
                    return self.mismatch(node, expected, ty);
                }
                return Ok(def);
            }
            _ => return unsupported("constructor path", node),
        };
        let ty = self.ctor_self_ty(def)?;
        if !self.unify(ty, expected) {
            return self.mismatch(node, expected, ty);
        }
        Ok(def)
    }

    fn dyn_inherent_value(&mut self, self_ty: Ty, name: u32, last: u32, path: u32) -> R<Option<ValueRes>> {
        let Some((principal, args)) = self.world.dyn_principal_trait(self.world.tys.a(self_ty)) else {
            return Ok(None);
        };
        let mut found = None;
        for &imp in &*self.world.inherent_owned(principal) {
            let Some(&item) = self.world.impl_items.get(&(imp, name)) else {
                continue;
            };
            let Some(&impl_self) = self.world.impl_self.get(&imp) else {
                continue;
            };
            let snapshot = self.snapshot();
            let generic = self.fresh_args(imp)?;
            let candidate = self.world.subst_ty(impl_self, &generic);
            let mut fits = self.same_object_bounds(candidate, self_ty) && self.unify(candidate, self_ty);
            if fits && let Some(bounds) = self.world.bounds.get(&imp).cloned() {
                for (ty, trait_def, args) in bounds {
                    let mut predicate = Vec::with_capacity(args.len() + 1);
                    for arg in std::iter::once(ty).chain(args) {
                        let sub = self.world.subst_ty(arg, &generic);
                        predicate.push(self.zonk(sub));
                    }
                    if !self.implemented(trait_def, &predicate, 0)? {
                        fits = false;
                        break;
                    }
                }
            }
            self.rollback(snapshot);
            if !fits {
                continue;
            }
            if found.is_some() {
                return unsupported("ambiguous inherent item on trait object", path);
            }
            let owner = crate::collect::module_of(self.world, imp);
            let Some(&file) = self.items.def_file.get(&item) else {
                return unsupported("inherent item without a local declaration", path);
            };
            let src = self.items.files[file as usize].src();
            if !self.declaration_visible(owner, src, self.world.def_node[item as usize]) {
                return type_error("private inherent item on trait object", path);
            }
            found = Some(match self.world.kind(item) {
                DefKind::AssocFn => ValueRes::Assoc(item, impl_self, self_ty),
                DefKind::AssocConst if generic.is_empty() && seg_generic_args(&self.src, last).is_none() => ValueRes::Def(item, last),
                _ => return unsupported("inherent item on trait object", path),
            });
        }
        if found.is_some() {
            let mut prefix = vec![self_ty];
            prefix.extend(args);
            if self.world.trait_method_sym(principal, name).is_some()
                || self
                    .world
                    .supertraits(principal, &prefix)
                    .iter()
                    .any(|&(td, _)| self.world.trait_method_sym(td, name).is_some())
            {
                return unsupported("ambiguous inherent item on trait object", path);
            }
        }
        Ok(found)
    }

    fn resolve_value_path(&mut self, path: u32) -> R<ValueRes> {
        let segs = segments(&self.src, path);
        self.resolve_value_segments(path, &segs)
    }

    fn resolve_value_segments(&mut self, path: u32, segs: &[u32]) -> R<ValueRes> {
        if self.src.tok(self.src.lo(path)) == T::Lt {
            let children = self.src.children(path);
            let ty_node = children.iter().copied().find(|&c| self.src.kind(c).category() == Category::Ty);
            let trait_path = children.iter().copied().find(|&c| self.src.kind(c) == N::Path);
            let Some(ty_node) = ty_node else {
                return unsupported("qualified path", path);
            };
            let Some(&last) = segs.last() else {
                return unsupported("qualified path", path);
            };
            let self_ty = self.lower_body_ty(ty_node)?;
            let name_text = seg_name(&self.src, last);
            let name = self.sym(name_text);
            if let Some(tp) = trait_path {
                if let Some((PathRes::Def(trait_def), _)) = self.tycx.resolve_path(self.world, tp)
                    && self.world.kind(trait_def) == DefKind::Trait
                {
                    if let &[projection, _] = segs
                        && let Some(assoc) = self.world.trait_assoc_ty(trait_def, seg_name(&self.src, projection))
                    {
                        let mut args = vec![self_ty];
                        if let Some(&seg) = segments(&self.src, tp).last()
                            && let Some(generic) = seg_generic_args(&self.src, seg)
                        {
                            args.extend(self.lower_generic_args(generic)?);
                        }
                        let alias = self.world.tys.intern(K::Alias, assoc, 0, &args);
                        let projected = self.normalize(alias);
                        if let Some((method, pattern)) = self.assoc_fn_candidates(projected, name, path)? {
                            return Ok(ValueRes::Assoc(method, pattern, projected));
                        }
                        self.world.load_ext_bounds_meta(assoc);
                        let mut constant = None;
                        for (bound, _) in self.param_bounds(alias) {
                            if let Some(item) = self.world.trait_assoc_const(bound, name_text) {
                                if constant.is_some_and(|previous| previous != item) {
                                    return type_error("ambiguous associated constant", path);
                                }
                                constant = Some(item);
                            }
                        }
                        if let Some(item) = constant {
                            return Ok(ValueRes::Assoc(item, Ty::NONE, projected));
                        }
                        return unsupported("qualified path", path);
                    }
                    if let Some(method) = self.world.trait_method(trait_def, name_text) {
                        return Ok(ValueRes::Assoc(method, Ty::NONE, self_ty));
                    }
                    if let Some(item) = self.world.trait_assoc_const(trait_def, name_text) {
                        return Ok(ValueRes::Assoc(item, Ty::NONE, self_ty));
                    }
                }
                return unsupported("qualified path", path);
            }
            let self_kind = self.world.tys.kind(self_ty);
            if self_kind == K::Adt
                && let Some((ty, value)) = crate::collect::scalar_assoc_const(self.world, self_ty, name_text)
            {
                return Ok(ValueRes::NonZeroConst(ty, value));
            }
            if crate::collect::prim_assoc_const(self_kind, name_text).is_some() {
                return Ok(ValueRes::PrimConst(self_kind, name));
            }
            if self_kind.is_int() || self_kind.is_float() {
                match name_text {
                    "to_le_bytes" => return Ok(ValueRes::PrimBytes(self_kind, 0)),
                    "to_be_bytes" => return Ok(ValueRes::PrimBytes(self_kind, 1)),
                    "to_ne_bytes" => return Ok(ValueRes::PrimBytes(self_kind, 2)),
                    "from_le_bytes" => return Ok(ValueRes::PrimBytes(self_kind, 3)),
                    "from_be_bytes" => return Ok(ValueRes::PrimBytes(self_kind, 4)),
                    "from_ne_bytes" => return Ok(ValueRes::PrimBytes(self_kind, 5)),
                    _ => {}
                }
            }
            if self_kind == K::Dyn
                && segs.len() == 1
                && let Some(value) = self.dyn_inherent_value(self_ty, name, last, path)?
            {
                return Ok(value);
            }
            if self_kind == K::Adt {
                let adt = self.world.tys.a(self_ty);
                for &imp in &*self.world.inherent_owned(adt) {
                    if let Some(item) = self.world.impl_items.get(&(imp, name)) {
                        if matches!(self.world.kind(*item), DefKind::AssocFn | DefKind::AssocConst)
                            && let Some(impl_self) = self.world.impl_self.get(&imp).copied()
                        {
                            let item = *item;
                            if !self.inherent_item_fits(item, impl_self, self_ty)? {
                                continue;
                            }
                            return Ok(ValueRes::Assoc(item, impl_self, self_ty));
                        }
                        return Ok(ValueRes::Def(*item, last));
                    }
                }
            }
            if !self.world.ext.recs.is_empty() {
                let mut candidates = self.world.ext_methods(self_ty, name_text, true);
                if candidates.is_empty() {
                    candidates = self.world.ext_methods(self_ty, name_text, false);
                }
                let mut applicable = Vec::new();
                for &(def, impl_self) in candidates.iter() {
                    if applicable.iter().any(|(seen, _)| *seen == def) || self.world.ext_def_ty(def).is_none() {
                        continue;
                    }
                    let snapshot = self.snapshot();
                    let fits = self.method_args(def, impl_self, &None, self_ty)?.is_some();
                    self.rollback(snapshot);
                    if fits {
                        applicable.push((def, impl_self));
                    }
                }
                if applicable.len() == 1 {
                    return Ok(ValueRes::Assoc(applicable[0].0, applicable[0].1, self_ty));
                }
            }
            if let Some((def, impl_self)) = self.assoc_fn_candidates(self_ty, name, path)? {
                return Ok(ValueRes::Assoc(def, impl_self, self_ty));
            }
            if matches!(self.world.tys.kind(self_ty), K::Param | K::Alias) {
                let mut cur = self.t.def;
                while cur != NONE {
                    let bounds: Vec<u32> = self
                        .world
                        .bounds
                        .get(&cur)
                        .map(|list| list.iter().filter(|(bty, _, _)| *bty == self_ty).map(|(_, td, _)| *td).collect())
                        .unwrap_or_default();
                    for td in bounds {
                        if let Some(method) = self.world.trait_method(td, name_text) {
                            return Ok(ValueRes::Assoc(method, Ty::NONE, self_ty));
                        }
                        if let Some(cdef) = self.world.trait_assoc_const(td, name_text) {
                            return Ok(ValueRes::Assoc(cdef, Ty::NONE, self_ty));
                        }
                        let mut stack = vec![td];
                        let mut seen = vec![td];
                        while let Some(ct) = stack.pop() {
                            for (st, _) in self.world.supertraits(ct, &[]) {
                                if !seen.contains(&st) {
                                    seen.push(st);
                                    if let Some(method) = self.world.trait_method(st, name_text) {
                                        return Ok(ValueRes::Assoc(method, Ty::NONE, self_ty));
                                    }
                                    if let Some(cdef) = self.world.trait_assoc_const(st, name_text) {
                                        return Ok(ValueRes::Assoc(cdef, Ty::NONE, self_ty));
                                    }
                                    stack.push(st);
                                }
                            }
                        }
                    }
                    let next = self.world.def_parent[cur as usize];
                    if next == cur {
                        break;
                    }
                    cur = next;
                }
            }
            let owner = self.world.def_parent[self.t.def as usize];
            if owner != NONE
                && self.world.kind(owner) == DefKind::Trait
                && self.world.def_params[owner as usize] == 1
                && let Some(method) = self.world.trait_method_sym(owner, name)
                && self.implemented(owner, &[self_ty], 0)?
            {
                return Ok(ValueRes::Assoc(method, Ty::NONE, self_ty));
            }
            if let Some(value) = self.concrete_trait_constant(self_ty, name_text, path)? {
                return Ok(value);
            }
            return unsupported("qualified path", path);
        }
        let global_root = crate::collect::global_root(self.world, self.items, self.tycx.file, self.tycx.module, &self.src, path);
        let global = global_root.is_some();
        let module = global_root.unwrap_or(self.tycx.module);
        if segs.len() == 1 {
            let text = seg_name(&self.src, segs[0]);
            if text == "self" {
                let sym = self.sym("self");
                if let Some(local) = self.lookup_local(sym) {
                    return Ok(ValueRes::Local(local));
                }
            }
            if text == "Self" {
                return Ok(ValueRes::SelfCtor(self.tycx.self_ty));
            }
            if !global
                && seg_generic_args(&self.src, segs[0]).is_none()
                && let Some(sym) = self.world.syms.get(text)
                && let Some(local) = self.lookup_local(sym)
            {
                return Ok(ValueRes::Local(local));
            }
            let sym = self.sym(text);
            if !global && let Some(def) = self.lookup_local_use(sym, false) {
                return Ok(ValueRes::Def(def, segs[0]));
            }
            if let Some(def) = crate::collect::lookup_in(self.world, self.items, module, sym, false, 0) {
                return Ok(ValueRes::Def(def, segs[0]));
            }
            if !global && let Some(def) = self.lookup_local_use(sym, true) {
                return Ok(ValueRes::TypeDef(def));
            }
            if let Some(def) = crate::collect::lookup_in(self.world, self.items, module, sym, true, 0) {
                return Ok(ValueRes::TypeDef(def));
            }
            if seg_generic_args(&self.src, segs[0]).is_none()
                && let Some(index) = self.tycx.params.iter().position(|p| *p == sym)
            {
                return Ok(ValueRes::ConstParam(index as u32));
            }
            return unsupported("unresolved name", path);
        }
        let (last, prefix) = segs.split_last().expect("segments");
        let prefix_text = seg_name(&self.src, prefix[0]);
        let parameter = !global && self.world.syms.get(prefix_text).is_some_and(|sym| self.tycx.params.contains(&sym));
        let module_res = if prefix.len() == 1 && (prefix_text == "Self" || parameter) {
            None
        } else {
            self.resolve_body_path_in(prefix, module, global)
        };
        let name_text = seg_name(&self.src, *last);
        let name = self.sym(name_text);
        let self_ty = match module_res {
            Some(PathRes::Def(parent)) | Some(PathRes::Module(parent)) => match self.world.kind(parent) {
                DefKind::Mod | DefKind::Crate => {
                    if let Some(def) = crate::collect::member(self.world, self.items, parent, name, false, 0) {
                        return Ok(ValueRes::Def(def, *last));
                    }
                    if let Some(def) = crate::collect::member(self.world, self.items, parent, name, true, 0) {
                        return Ok(ValueRes::TypeDef(def));
                    }
                    if prefix.len() == 1
                        && let Some(kind) = K::from_prim_name(prefix_text)
                    {
                        Tys::prim(kind)
                    } else {
                        return unsupported("unresolved path member", path);
                    }
                }
                DefKind::Enum => {
                    if let Some(def) = crate::collect::member(self.world, self.items, parent, name, false, 0) {
                        let owner = prefix[prefix.len() - 1];
                        if seg_generic_args(&self.src, owner).is_some() {
                            if seg_generic_args(&self.src, *last).is_some() {
                                return type_error("generic arguments on both enum and variant", path);
                            }
                            return Ok(ValueRes::Def(def, owner));
                        }
                        return Ok(ValueRes::Def(def, *last));
                    }
                    self.type_relative_self(parent, path)?
                }
                DefKind::Struct | DefKind::Union => self.type_relative_self(parent, path)?,
                DefKind::Trait => {
                    let Some(method) = self.world.trait_method(parent, name_text) else {
                        return unsupported("trait item not found", path);
                    };
                    return Ok(ValueRes::Def(method, *last));
                }
                DefKind::TyAlias => {
                    let aliased = crate::collect::ensure_ty_alias_lowered(self.world, self.items, parent).unwrap_or(Ty::NONE);
                    if aliased.is_none() || aliased == Tys::ERROR {
                        return unsupported("type alias used before it is lowered", path);
                    }
                    let param_count = self.world.def_params[parent as usize] as usize;
                    let mut subst = Vec::with_capacity(param_count);
                    let mut explicit = Vec::new();
                    if let Some(generic) = seg_generic_args(&self.src, prefix[prefix.len() - 1]) {
                        for arg in self.src.children(generic) {
                            if self.src.kind(arg).category() == nanorust_syntax::Category::Ty {
                                explicit.push(self.lower_body_ty(arg)?);
                            }
                        }
                    }
                    let has_explicit = !explicit.is_empty();
                    let mut given = explicit.into_iter();
                    if self.is_ext(parent) {
                        let kinds = self.world.param_kinds(parent).unwrap_or_default();
                        for (index, k) in kinds.into_iter().enumerate() {
                            if k == nanorust_export::schema::PARAM_LIFETIME {
                                subst.push(Tys::REGION);
                            } else if let Some(arg) = given.next() {
                                subst.push(arg);
                            } else if has_explicit && let Some(default) = self.world.param_default(parent, index) {
                                subst.push(self.world.subst_ty(default, &subst));
                            } else {
                                subst.push(self.fresh(K::Var));
                            }
                        }
                    } else {
                        let names = self.items.params.get(&parent).cloned().unwrap_or_default();
                        for (index, p) in names.iter().enumerate() {
                            if self.world.syms.str(*p).starts_with('\'') {
                                subst.push(Tys::REGION);
                            } else if let Some(arg) = given.next() {
                                subst.push(arg);
                            } else if has_explicit
                                && let Some(default) = crate::collect::local_param_default(self.world, self.items, parent, index)
                            {
                                subst.push(self.world.subst_ty(default, &subst));
                            } else {
                                subst.push(self.fresh(K::Var));
                            }
                        }
                    }
                    self.world.subst_ty(aliased, &subst)
                }
                DefKind::Fn | DefKind::Const | DefKind::Static
                    if !global
                        && prefix.len() == 1
                        && let Some(root) = crate::collect::extern_path(self.world, &self.src, prefix)
                        && let Some(member) = crate::collect::member(self.world, self.items, root, name, false, 0) =>
                {
                    return Ok(ValueRes::Def(member, *last));
                }
                DefKind::Fn | DefKind::Const | DefKind::Static
                    if prefix.len() == 1
                        && let Some(kind) = K::from_prim_name(prefix_text) =>
                {
                    Tys::prim(kind)
                }
                _ => return unsupported("path through this item kind", path),
            },
            Some(PathRes::Prim(kind)) if prefix.len() == 1 && seg_generic_args(&self.src, prefix[0]).is_none() => Tys::prim(kind),
            Some(PathRes::SelfTy) => {
                if self.tycx.self_ty.is_none() {
                    return unsupported("Self outside an impl", path);
                }
                self.tycx.self_ty
            }
            Some(PathRes::Prim(_)) | Some(PathRes::Param(_)) | Some(PathRes::SelfValue) => {
                return unsupported("associated item of a primitive or parameter", path);
            }
            None => {
                if prefix.len() == 1 && prefix_text == "Self" {
                    if self.tycx.self_ty.is_none() {
                        return unsupported("Self outside an impl", path);
                    }
                    self.tycx.self_ty
                } else if prefix.len() == 1
                    && let Some(kind) = K::from_prim_name(prefix_text)
                {
                    Tys::prim(kind)
                } else if prefix.len() == 1
                    && seg_generic_args(&self.src, prefix[0]).is_none()
                    && let Some(sym) = self.world.syms.get(prefix_text)
                    && let Some(index) = self.tycx.params.iter().position(|p| *p == sym)
                {
                    self.world.tys.intern(K::Param, index as u32, 0, &[])
                } else if prefix.len() == 2
                    && seg_name(&self.src, prefix[0]) == "Self"
                    && seg_generic_args(&self.src, prefix[0]).is_none()
                    && seg_generic_args(&self.src, prefix[1]).is_none()
                {
                    let assoc_name = seg_name(&self.src, prefix[1]);
                    let assoc_sym = self.sym(assoc_name);
                    let mut resolved_assoc = None;
                    let mut cur = self.t.def;
                    while cur != NONE && resolved_assoc.is_none() {
                        let ck = self.world.kind(cur);
                        if ck == DefKind::Impl {
                            if let Some(&item) = self.world.impl_items.get(&(cur, assoc_sym))
                                && self.world.kind(item) == DefKind::AssocTy
                            {
                                let aty = self.world.def_ty[item as usize];
                                if !aty.is_none() && aty != Tys::ERROR {
                                    resolved_assoc = Some(self.world.normalize_deep(aty));
                                    break;
                                }
                            }
                            if let Some(&(td, _)) = self.world.impl_trait.get(&cur)
                                && let Some(adef) = self.world.trait_assoc_ty(td, assoc_name)
                                && !self.tycx.self_ty.is_none()
                            {
                                let alias_ty = self.world.tys.intern(K::Alias, adef, 0, &[self.tycx.self_ty]);
                                resolved_assoc = Some(self.world.normalize_deep(alias_ty));
                                break;
                            }
                        } else if ck == DefKind::Trait
                            && let Some(adef) = self.world.trait_assoc_ty(cur, assoc_name)
                            && !self.tycx.self_ty.is_none()
                        {
                            let alias_ty = self.world.tys.intern(K::Alias, adef, 0, &[self.tycx.self_ty]);
                            resolved_assoc = Some(alias_ty);
                            break;
                        }
                        let next = self.world.def_parent[cur as usize];
                        if next == cur {
                            break;
                        }
                        cur = next;
                    }
                    if resolved_assoc.is_none() && !self.tycx.self_ty.is_none() {
                        for (td, args) in self.param_bounds(self.tycx.self_ty) {
                            if let Some(assoc) = self.world.trait_assoc_ty(td, assoc_name) {
                                let alias = self.world.tys.intern(K::Alias, assoc, 0, &args);
                                if resolved_assoc.is_some_and(|prior| prior != alias) {
                                    return type_error("ambiguous associated type", path);
                                }
                                resolved_assoc = Some(alias);
                            }
                        }
                    }
                    if resolved_assoc.is_none() && !self.tycx.self_ty.is_none() {
                        let mut selected = None;
                        for &td in self.traits_in_scope().iter() {
                            if self.world.def_params[td as usize] == 1
                                && self.param_trait_visible(td)
                                && let Some(assoc) = self.world.trait_assoc_ty(td, assoc_name)
                                && let Some(ty) = self.world.normalize_assoc(assoc, &[self.tycx.self_ty])
                            {
                                if selected.is_some_and(|prior| prior != assoc) {
                                    return type_error("ambiguous associated type", path);
                                }
                                selected = Some(assoc);
                                resolved_assoc = Some(self.normalize(ty));
                            }
                        }
                    }
                    let Some(aty) = resolved_assoc else {
                        return unsupported("unresolved path", path);
                    };
                    if self.world.tys.kind(aty) == K::Alias {
                        for (td, _) in self.param_bounds(aty) {
                            if let Some(method) = self.world.trait_method(td, name_text) {
                                return Ok(ValueRes::Assoc(method, Ty::NONE, aty));
                            }
                            if let Some(cdef) = self.world.trait_assoc_const(td, name_text) {
                                return Ok(ValueRes::Assoc(cdef, Ty::NONE, aty));
                            }
                        }
                    }
                    aty
                } else if prefix.len() == 2
                    && seg_generic_args(&self.src, prefix[0]).is_none()
                    && let Some(sym) = self.world.syms.get(seg_name(&self.src, prefix[0]))
                    && let Some(index) = self.tycx.params.iter().position(|p| *p == sym)
                {
                    let pty = self.world.tys.intern(K::Param, index as u32, 0, &[]);
                    let assoc_name = seg_name(&self.src, prefix[1]);
                    let mut found_alias = None;
                    for (trait_def, args) in self.param_bounds(pty) {
                        let Some(assoc) = self.world.trait_assoc_ty(trait_def, assoc_name) else {
                            continue;
                        };
                        let alias = self.world.tys.intern(K::Alias, assoc, 0, &args);
                        if found_alias.is_some_and(|prior| prior != alias) {
                            return type_error("ambiguous associated type", path);
                        }
                        found_alias = Some(alias);
                    }
                    let Some(alias_ty) = found_alias else {
                        return unsupported("unresolved path", path);
                    };
                    let adef = self.world.tys.a(alias_ty);
                    let mut assoc_traits: Vec<u32> = Vec::new();
                    let mut cur = self.t.def;
                    while cur != NONE {
                        if let Some(list) = self.world.bounds.get(&cur) {
                            for &(bty, td, _) in list {
                                if bty == alias_ty && !assoc_traits.contains(&td) {
                                    assoc_traits.push(td);
                                }
                            }
                        }
                        let next = self.world.def_parent[cur as usize];
                        if next == cur {
                            break;
                        }
                        cur = next;
                    }
                    if let Some(list) = self.world.bounds.get(&adef) {
                        for &(_, td, _) in list {
                            if !assoc_traits.contains(&td) {
                                assoc_traits.push(td);
                            }
                        }
                    }
                    for td in assoc_traits {
                        if let Some(method) = self.world.trait_method(td, name_text) {
                            return Ok(ValueRes::Assoc(method, Ty::NONE, alias_ty));
                        }
                        if let Some(cdef) = self.world.trait_assoc_const(td, name_text) {
                            return Ok(ValueRes::Assoc(cdef, Ty::NONE, alias_ty));
                        }
                        let mut stack = vec![td];
                        let mut seen = vec![td];
                        while let Some(ct) = stack.pop() {
                            for (st, _) in self.world.supertraits(ct, &[]) {
                                if !seen.contains(&st) {
                                    seen.push(st);
                                    if let Some(method) = self.world.trait_method(st, name_text) {
                                        return Ok(ValueRes::Assoc(method, Ty::NONE, alias_ty));
                                    }
                                    if let Some(cdef) = self.world.trait_assoc_const(st, name_text) {
                                        return Ok(ValueRes::Assoc(cdef, Ty::NONE, alias_ty));
                                    }
                                    stack.push(st);
                                }
                            }
                        }
                    }
                    alias_ty
                } else {
                    return unsupported("unresolved path", path);
                }
            }
        };
        if self.world.tys.kind(self_ty) == K::Adt {
            let adt = self.world.tys.a(self_ty);
            if self.world.kind(adt) == DefKind::Enum {
                self.world.load_adt(adt);
                if let Some(variant) = self.world.def_variants[adt as usize]
                    .iter()
                    .copied()
                    .find(|variant| self.world.def_name[*variant as usize] == name)
                {
                    return Ok(ValueRes::Def(variant, *last));
                }
            }
            for &imp in &*self.world.inherent_owned(adt) {
                if let Some(item) = self.world.impl_items.get(&(imp, name)) {
                    if matches!(self.world.kind(*item), DefKind::AssocFn | DefKind::AssocConst)
                        && let Some(impl_self) = self.world.impl_self.get(&imp).copied()
                        && !self.world.tys.args_of(self_ty).is_empty()
                    {
                        let item = *item;
                        if !self.inherent_item_fits(item, impl_self, self_ty)? {
                            continue;
                        }
                        return Ok(ValueRes::Assoc(item, impl_self, self_ty));
                    }
                    return Ok(ValueRes::Def(*item, *last));
                }
            }
        }
        let self_kind = self.world.tys.kind(self_ty);
        if self_kind == K::Adt
            && let Some((ty, value)) = crate::collect::scalar_assoc_const(self.world, self_ty, name_text)
        {
            return Ok(ValueRes::NonZeroConst(ty, value));
        }
        if crate::collect::prim_assoc_const(self_kind, name_text).is_some() {
            return Ok(ValueRes::PrimConst(self_kind, name));
        }
        if self_kind.is_int() || self_kind.is_float() {
            match name_text {
                "to_le_bytes" => return Ok(ValueRes::PrimBytes(self_kind, 0)),
                "to_be_bytes" => return Ok(ValueRes::PrimBytes(self_kind, 1)),
                "to_ne_bytes" => return Ok(ValueRes::PrimBytes(self_kind, 2)),
                "from_le_bytes" => return Ok(ValueRes::PrimBytes(self_kind, 3)),
                "from_be_bytes" => return Ok(ValueRes::PrimBytes(self_kind, 4)),
                "from_ne_bytes" => return Ok(ValueRes::PrimBytes(self_kind, 5)),
                _ => {}
            }
        }
        if self_kind == K::Str
            && name_text == "to_string"
            && let Some(ts_trait) = self.world.path_def("alloc::string::ToString")
            && let Some(ts_method) = self.world.trait_method(ts_trait, "to_string")
        {
            return Ok(ValueRes::Assoc(ts_method, Ty::NONE, Tys::STR));
        }
        {
            let mut local_const: Option<(u32, u32)> = None;
            for (&imp, &imp_self) in self.world.impl_self.iter() {
                if imp_self == self_ty
                    && let Some(&item) = self.world.impl_items.get(&(imp, name))
                    && self.world.kind(item) == DefKind::AssocConst
                    && local_const.is_none_or(|(bimp, _)| imp < bimp)
                {
                    local_const = Some((imp, item));
                }
            }
            if let Some((_, item)) = local_const {
                return Ok(ValueRes::Def(item, *last));
            }
        }
        if !self.world.ext.recs.is_empty() {
            let ext_consts = self.world.ext_assoc_consts(self_ty, name_text);
            if ext_consts.len() == 1 {
                return Ok(ValueRes::Assoc(ext_consts[0].0, ext_consts[0].1, self_ty));
            }
            let mut candidates = self.world.ext_methods(self_ty, name_text, false);
            if candidates.is_empty() {
                candidates = self.world.ext_methods(self_ty, name_text, true);
            }
            let mut applicable = Vec::new();
            for &(def, impl_self) in candidates.iter() {
                if applicable.iter().any(|(seen, _)| *seen == def) || self.world.ext_def_ty(def).is_none() {
                    continue;
                }
                let snapshot = self.snapshot();
                let fits = self.method_args(def, impl_self, &None, self_ty)?.is_some();
                self.rollback(snapshot);
                if fits {
                    applicable.push((def, impl_self));
                }
            }
            if applicable.len() == 1 {
                return Ok(ValueRes::Assoc(applicable[0].0, applicable[0].1, self_ty));
            }
        }
        if matches!(self.world.tys.kind(self_ty), K::Param | K::Alias) {
            let mut bound_matches: Vec<u32> = Vec::new();
            let mut cursor = self.t.def;
            while cursor != NONE {
                let blist = self.world.bounds.get(&cursor).cloned().unwrap_or_default();
                for (bty, btrait, _) in blist {
                    if bty != self_ty {
                        continue;
                    }
                    let is_local_fn = !self.world.ext.def_src.contains_key(&self.t.def);
                    if let Some(m) = self
                        .world
                        .trait_method(btrait, name_text)
                        .or_else(|| is_local_fn.then(|| self.world.trait_assoc_const(btrait, name_text)).flatten())
                        && !bound_matches.contains(&m)
                    {
                        bound_matches.push(m);
                    }
                    let mut supers = Vec::new();
                    let mut seen = Vec::new();
                    let mut stack = vec![btrait];
                    while let Some(cur_t) = stack.pop() {
                        if seen.contains(&cur_t) {
                            continue;
                        }
                        seen.push(cur_t);
                        for (st, _) in self.world.supertraits(cur_t, &[]) {
                            supers.push(st);
                            stack.push(st);
                        }
                    }
                    for st in supers {
                        if let Some(m) = self
                            .world
                            .trait_method(st, name_text)
                            .or_else(|| is_local_fn.then(|| self.world.trait_assoc_const(st, name_text)).flatten())
                            && !bound_matches.contains(&m)
                        {
                            bound_matches.push(m);
                        }
                    }
                }
                if matches!(self.world.kind(cursor), DefKind::Mod | DefKind::Crate) {
                    break;
                }
                cursor = self.world.def_parent[cursor as usize];
            }
            if bound_matches.is_empty() {
                for &trait_def in self.traits_in_scope().iter() {
                    if self.world.def_params[trait_def as usize] == 1
                        && self.param_trait_visible(trait_def)
                        && let Some(item) = self.world.trait_assoc_const(trait_def, name_text)
                        && (self.unconditional_blanket(trait_def, self_ty)
                            || (self.is_ext(trait_def)
                                && self.world.def_node[item as usize] != NONE
                                && self
                                    .world
                                    .imported_blanket(trait_def)
                                    .is_some_and(|(imp, pattern)| self.unconditional_pattern(imp, pattern, self_ty))))
                    {
                        bound_matches.push(item);
                    }
                }
            }
            if bound_matches.len() == 1 {
                return Ok(ValueRes::Assoc(bound_matches[0], Ty::NONE, self_ty));
            }
        }
        if let Some((def, impl_self)) = self.assoc_fn_candidates(self_ty, name, path)? {
            return Ok(ValueRes::Assoc(def, impl_self, self_ty));
        }
        if let Some(value) = self.concrete_trait_constant(self_ty, name_text, path)? {
            return Ok(value);
        }
        unsupported("associated item not found", path)
    }

    fn concrete_trait_constant(&mut self, self_ty: Ty, name_text: &str, path: u32) -> R<Option<ValueRes>> {
        if !matches!(self.world.tys.kind(self_ty), K::Param | K::Alias) {
            let mut found = None;
            for &trait_def in self.traits_in_scope().iter() {
                if self.world.def_params[trait_def as usize] == 1
                    && self.param_trait_visible(trait_def)
                    && let Some(item) = self.world.trait_assoc_const(trait_def, name_text)
                    && self.implemented(trait_def, &[self_ty], 0)?
                {
                    if found.is_some_and(|prior| prior != item) {
                        return type_error(format!("multiple applicable items named `{name_text}`"), path);
                    }
                    found = Some(item);
                }
            }
            if let Some(item) = found {
                return Ok(Some(ValueRes::Assoc(item, Ty::NONE, self_ty)));
            }
        }
        Ok(None)
    }

    fn type_relative_self(&mut self, parent: u32, path: u32) -> R<Ty> {
        let segs = segments(&self.src, path);
        let args = self.type_path_args(parent, segs[segs.len() - 2])?;
        Ok(self.world.tys.adt(parent, &args))
    }

    fn type_path_args(&mut self, parent: u32, segment: u32) -> R<Vec<Ty>> {
        let mut args = self.fresh_args(parent)?;
        if let Some(generic) = seg_generic_args(&self.src, segment) {
            let explicit = self.lower_generic_args(generic)?;
            if !explicit.is_empty() {
                let mut given = explicit.into_iter();
                for index in 0..args.len() {
                    if self.world.tys.kind(args[index]) == K::Region {
                        continue;
                    }
                    if let Some(ty) = given.next() {
                        args[index] = ty;
                        continue;
                    }
                    let default = if self.is_ext(parent) {
                        self.world.param_default(parent, index)
                    } else {
                        crate::collect::local_param_default(self.world, self.items, parent, index)
                    };
                    if let Some(default) = default {
                        args[index] = self.world.subst_ty(default, &args[..index]);
                    } else if self.world.kind(parent) == DefKind::TyAlias {
                        return type_error("missing generic argument on type alias", segment);
                    }
                }
                if given.next().is_some() {
                    return unsupported("generic arguments on a type path", segment);
                }
            }
        }
        Ok(args)
    }

    fn lower_body_const_arg(&mut self, arg: u32) -> Option<Ty> {
        let mut sym_env: Vec<(String, Ty)> = Vec::new();
        for &(lsym, litem) in &self.local_consts {
            if let Some((_, lval)) = self.t.body_consts.get(&litem) {
                let cty = match lval {
                    crate::world::ConstVal::Int(v) => Some(self.world.tys.const_int_u128(*v)),
                    crate::world::ConstVal::Bool(b) => Some(self.world.tys.const_int(u32::from(*b))),
                    crate::world::ConstVal::Char(c) => Some(self.world.tys.const_int(*c)),
                    _ => None,
                };
                if let Some(cty) = cty {
                    sym_env.push((self.world.syms.str(lsym).to_string(), cty));
                }
            }
        }
        self.tycx.lower_const_arg_with_env(self.world, arg, &mut sym_env)
    }

    fn lower_generic_args(&mut self, generic: u32) -> R<Vec<Ty>> {
        let mut given = Vec::new();
        for arg in self.src.children(generic) {
            if self.src.kind(arg) == N::Lifetime {
                continue;
            }
            if self.src.kind(arg) == N::TyInfer {
                given.push(self.fresh(K::Var));
                continue;
            }
            if self.src.kind(arg) == N::ConstArg {
                if let Some(cty) = self.lower_body_const_arg(arg) {
                    given.push(cty);
                    continue;
                }
                return unsupported("non-type generic argument", arg);
            }
            if self.src.kind(arg).category() != Category::Ty {
                return unsupported("non-type generic argument", arg);
            }
            let ty = match self.lower_body_ty(arg) {
                Ok(t) => t,
                Err(err) => match self.lower_body_const_arg(arg) {
                    Some(cty) => cty,
                    None => return Err(err),
                },
            };
            given.push(ty);
        }
        Ok(given)
    }

    fn apply_method_args(&mut self, method: u32, generic: &[Ty], explicit: &[Ty], expr: u32) -> R<()> {
        let parent = self.world.def_parent[method as usize];
        let inherited = if parent == NONE {
            0
        } else {
            self.world.def_params[parent as usize] as usize
        };
        let kinds = self.world.param_kinds(method).unwrap_or_default();
        let mut given = explicit.iter().copied().enumerate();
        let declared = self.items.params.get(&method).map_or(generic.len(), Vec::len);
        for (index, &param) in generic.iter().enumerate().take(declared).skip(inherited) {
            if kinds.get(index) == Some(&nanorust_export::schema::PARAM_LIFETIME) || self.world.tys.kind(param) == K::Region {
                continue;
            }
            let Some((position, arg)) = given.next() else {
                return unsupported("method turbofish", expr);
            };
            let is_const = match self.world.tys.kind(arg) {
                K::ConstInt | K::ConstExpr => true,
                K::Param => {
                    let params = self.world.def_param_kinds.get(&self.t.def);
                    params.and_then(|ks| ks.get(self.world.tys.a(arg) as usize)) == Some(&nanorust_export::schema::PARAM_CONST)
                }
                _ => false,
            };
            if self.world.tys.kind(arg) != K::Var && is_const != (kinds.get(index) == Some(&nanorust_export::schema::PARAM_CONST)) {
                return type_error("wrong kind of generic argument for method", expr);
            }
            if is_const && !self.is_ext(method) {
                let expected = crate::collect::const_param_ty(self.world, self.items, method, index as u32);
                let node = self
                    .src
                    .children(expr)
                    .into_iter()
                    .filter(|&node| self.src.kind(node) != N::Lifetime)
                    .nth(position)
                    .expect("lowered generic argument");
                let actual = if self.world.tys.kind(arg) == K::Param {
                    let caller_index = self.world.tys.a(arg);
                    crate::collect::const_param_ty(self.world, self.items, self.t.def, caller_index)
                } else if self.src.kind(node) == N::ConstArg {
                    let value = self.src.children(node)[0];
                    self.check_expr(value, Expect::Has(expected))?
                } else {
                    let path = self.src.children(node)[0];
                    let Some((PathRes::Def(def), _)) = self.tycx.resolve_path(self.world, path) else {
                        return unsupported("const argument type", node);
                    };
                    self.world.ext_def_ty(def)
                };
                if !self.unify(expected, actual) {
                    return self.mismatch(node, expected, actual);
                }
            }
            if !self.unify(param, arg) {
                return self.mismatch(expr, param, arg);
            }
        }
        if given.next().is_some() {
            return unsupported("method turbofish", expr);
        }
        Ok(())
    }

    fn apply_path_method_args(&mut self, method: u32, generic: &[Ty], seg: u32) -> R<()> {
        if let Some(args) = seg_generic_args(&self.src, seg) {
            let explicit = self.lower_generic_args(args)?;
            self.apply_method_args(method, generic, &explicit, args)?;
        }
        Ok(())
    }

    fn explicit_args(&mut self, def: u32, seg: u32) -> R<Vec<Ty>> {
        if let Some(generic) = seg_generic_args(&self.src, seg) {
            let given = self.lower_generic_args(generic)?;
            let total_params = self.world.def_params[def as usize] as usize;
            let names = self.items.params.get(&def).cloned().unwrap_or_default();
            if !names.is_empty() && names.len() <= total_params {
                let mut out = Vec::with_capacity(total_params);
                let mut iter = given.into_iter();
                for (index, name) in names.into_iter().enumerate() {
                    if self.is_lifetime_param(def, index, Some(name)) {
                        out.push(Tys::REGION);
                    } else if let Some(ty) = iter.next() {
                        out.push(ty);
                    } else {
                        out.push(self.fresh(K::Var));
                    }
                }
                while out.len() < total_params {
                    if let Some(ty) = iter.next() {
                        out.push(ty);
                    } else {
                        out.push(self.fresh(K::Var));
                    }
                }
                if iter.next().is_some() {
                    return unsupported("partial generic arguments", seg);
                }
                return Ok(out);
            }
            if given.len() <= total_params {
                let mut out = given;
                while out.len() < total_params {
                    out.push(self.fresh(K::Var));
                }
                return Ok(out);
            }
            unsupported("partial generic arguments", seg)
        } else {
            self.fresh_args(def)
        }
    }

    fn eval_repeat_count(&mut self, count: u32) -> Option<u64> {
        let nodes = self.src.first(count)..=count;
        let mut env = Vec::new();
        let mut budget = ARRAY_LEN_EVAL_STEPS_MAX;
        for node in nodes.clone() {
            match self.t.res(node) {
                Res::Local(local) if !nodes.contains(&self.t.locals[local as usize].node) => return None,
                Res::ConstParam(_) | Res::FnPtr => return None,
                Res::BodyConst(item) if self.src.kind(node) == N::ExprPath && self.src.hi(node) == self.src.lo(node) + 1 => {
                    let (_, value) = self.t.body_consts.get(&item)?;
                    env.push((self.src.ident(self.src.lo(node)).to_string(), value.clone()));
                }
                Res::Def(def) if self.src.kind(node) == N::ExprPath && self.src.hi(node) == self.src.lo(node) + 1 => {
                    let name = self.src.ident(self.src.lo(node));
                    if matches!(self.world.kind(def), DefKind::Const | DefKind::AssocConst)
                        && let Some(sym) = self.world.syms.get(name)
                        && self.lookup_local_use(sym, false) == Some(def)
                    {
                        env.push((name.to_string(), self.eval_const_def_ext(def, 0, &mut budget)?));
                    }
                }
                Res::Def(def) if matches!(self.src.kind(node), N::ExprCall | N::ExprMethod) && !self.is_ext(def) => {
                    let file = *self.items.def_file.get(&def)?;
                    let src = self.items.files[file as usize].src();
                    let item = self.world.def_node[def as usize];
                    if !(src.after_attrs(item)..src.hi(item))
                        .take_while(|&tok| src.tok(tok) != T::KwFn)
                        .any(|tok| src.tok(tok) == T::KwConst)
                    {
                        return None;
                    }
                }
                _ => {}
            }
        }
        self.eval_repeat_int(count, &mut env, &mut budget)
    }

    fn eval_repeat_int(&mut self, node: u32, env: &mut Vec<(String, crate::world::ConstVal)>, budget: &mut u32) -> Option<u64> {
        *budget = budget.checked_sub(1)?;
        if self.src.kind(node) == N::ExprParen {
            return self.eval_repeat_int(self.src.first_child(node)?, env, budget);
        }
        if self.src.kind(node) == N::ExprCast && self.shallow(self.t.ty(node)) == Tys::USIZE {
            let parts = self.src.children(node);
            if self.src.kind(parts[1]) == N::TyInfer && self.kind_of(self.t.ty(parts[0])).is_int() {
                return self.eval_repeat_int(parts[0], env, budget);
            }
        }
        if self.src.kind(node) == N::ExprPath
            && let Res::Def(def) = self.t.res(node)
            && self.world.kind(def) == DefKind::AssocConst
            && let Some(value) = self.lower_body_const_arg(node)
            && self.world.tys.kind(value) == K::ConstInt
        {
            return u64::try_from(self.world.tys.const_int_val(value)).ok();
        }
        if self.src.kind(node) == N::ExprBinary && self.t.ty(node) == Tys::USIZE {
            if self.t.res(node) != Res::Builtin {
                return None;
            }
            let children = self.src.children(node);
            let lhs = self.eval_repeat_int(children[0], env, budget)?;
            let rhs = self.eval_repeat_int(children[1], env, budget)?;
            return match self.binary_op(node).as_str() {
                "+" => lhs.checked_add(rhs),
                "-" => lhs.checked_sub(rhs),
                "*" => lhs.checked_mul(rhs),
                "/" => lhs.checked_div(rhs),
                "%" => lhs.checked_rem(rhs),
                "<<" => lhs.checked_shl(u32::try_from(rhs).ok()?),
                ">>" => lhs.checked_shr(u32::try_from(rhs).ok()?),
                "&" => Some(lhs & rhs),
                "|" => Some(lhs | rhs),
                "^" => Some(lhs ^ rhs),
                _ => None,
            };
        }
        let file = self.t.file;
        let module = self.tycx.module;
        let self_ty = self.tycx.self_ty;
        let value = if env.is_empty() {
            crate::collect::eval_const_with_self(self.world, self.items, file, module, self_ty, node, 0)
        } else {
            None
        };
        let crate::world::ConstVal::Int(len) = value.or_else(|| self.eval_const_expr_ext(file, module, self_ty, node, env, 0, budget))?
        else {
            return None;
        };
        u64::try_from(len).ok()
    }

    pub fn check_expr(&mut self, expr: u32, expect: Expect) -> R<Ty> {
        self.check_expr_for(expr, expect, PlaceUse::Value)
    }

    fn check_expr_for(&mut self, expr: u32, expect: Expect, usage: PlaceUse) -> R<Ty> {
        let ty = self.check_expr_kind(expr, expect, usage)?;
        let s = self.shallow(ty);
        if self.world.tys.kind(s) == K::Never {
            self.diverges = true;
        }
        self.set_ty(expr, ty);
        Ok(ty)
    }

    fn check_expr_kind(&mut self, expr: u32, expect: Expect, usage: PlaceUse) -> R<Ty> {
        let src = &self.src;
        match src.kind(expr) {
            N::ExprLit => self.check_lit(expr, expect),
            N::ExprParen => {
                let inner = self.src.children(expr)[0];
                self.check_expr_for(inner, expect, usage)
            }
            N::ExprPath => self.check_path_expr(expr),
            N::ExprBlock | N::ExprConstBlock => {
                let children = self.src.children(expr);
                let has_label = children.iter().any(|child| self.src.kind(*child) == N::Label);
                if has_label {
                    let (label, rest) = self.split_label(&children);
                    let mut block = rest[0];
                    if self.src.kind(block) == N::ExprBlock {
                        block = *self.src.children(block).last().expect("block");
                    }
                    let var = match expect {
                        Expect::Has(e) => e,
                        _ => self.fresh(K::Var),
                    };
                    self.loops.push(LoopCx {
                        label,
                        ty: var,
                        breaks: false,
                        is_loop: true,
                        is_block: true,
                    });
                    let saved = self.diverges;
                    let body_ty = self.check_block(block, expect)?;
                    let cx = self.loops.pop().expect("loop");
                    if cx.breaks {
                        if !self.diverges {
                            self.coerce(block, body_ty, var)?;
                        }
                        self.diverges = false;
                        Ok(var)
                    } else {
                        self.diverges = saved || self.diverges;
                        Ok(body_ty)
                    }
                } else {
                    let mut block = *children.last().expect("block");
                    if self.src.kind(block) == N::ExprBlock {
                        block = *self.src.children(block).last().expect("block");
                    }
                    self.check_block(block, expect)
                }
            }
            N::ExprTuple => {
                let elems = self.src.children(expr);
                let expected_elems: Vec<Ty> = {
                    let e = expect.ty();
                    if e.is_none() {
                        Vec::new()
                    } else {
                        let s = self.shallow(e);
                        if self.world.tys.kind(s) == K::Tuple {
                            self.world.tys.args_of(s).to_vec()
                        } else {
                            Vec::new()
                        }
                    }
                };
                let mut tys = Vec::new();
                for (index, elem) in elems.iter().enumerate() {
                    let want = expected_elems.get(index).copied().unwrap_or(Ty::NONE);
                    let ty = self.check_expr(*elem, if want.is_none() { Expect::None } else { Expect::Has(want) })?;
                    if !want.is_none() {
                        self.coerce(*elem, ty, want)?;
                        tys.push(want);
                    } else {
                        tys.push(ty);
                    }
                }
                Ok(self.world.tys.tuple(&tys))
            }
            N::ExprArray => {
                let elems = self.src.children(expr);
                if elems.len() >= BATCH_ARRAY_ELEMS_MIN
                    && let Some(batch_ty) = self.try_check_batch_array(expr, &elems, expect)
                {
                    return Ok(batch_ty);
                }
                let e = expect.ty();
                let constrained = !e.is_none() && matches!(self.kind_of(e), K::Array | K::ArrayConst | K::Slice);
                let mut elem_ty = if constrained {
                    let s = self.shallow(e);
                    self.world.tys.inner(s)
                } else {
                    self.fresh(K::Var)
                };
                for (index, elem) in elems.iter().enumerate() {
                    let ty = self.check_expr(*elem, Expect::Has(elem_ty))?;
                    if !constrained
                        && index != 0
                        && self.kind_of(elem_ty) == K::FnDef
                        && self.shallow(ty) != self.shallow(elem_ty)
                        && let Some(common) = self.lub_ref(elem_ty, ty)
                    {
                        for &prior in &elems[..index] {
                            self.coerce(prior, self.t.ty(prior), common)?;
                        }
                        elem_ty = common;
                    }
                    if !constrained && index != 0 && self.kind_of(ty).is_ref() && self.kind_of(elem_ty).is_ref() {
                        let current = self.shallow(elem_ty);
                        let next = self.shallow(ty);
                        if matches!(self.kind_of(self.world.tys.inner(current)), K::Array | K::ArrayConst)
                            && self.kind_of(self.world.tys.inner(next)) == K::Slice
                            && let Some(common) = self.lub_ref(current, next)
                        {
                            for &prior in &elems[..index] {
                                self.coerce(prior, self.t.ty(prior), common)?;
                            }
                            elem_ty = common;
                        }
                    }
                    self.coerce(*elem, ty, elem_ty)?;
                }
                Ok(self.world.tys.array(elem_ty, elems.len() as u32))
            }
            N::ExprRepeat => {
                let children = self.src.children(expr);
                let e = expect.ty();
                let elem_ty = if !e.is_none() && matches!(self.kind_of(e), K::Array | K::ArrayConst | K::Slice) {
                    let s = self.shallow(e);
                    self.world.tys.inner(s)
                } else {
                    self.fresh(K::Var)
                };
                let ty = self.check_expr(children[0], Expect::Has(elem_ty))?;
                self.coerce(children[0], ty, elem_ty)?;
                let count = children[1];
                if self.src.kind(count) == N::ExprUnderscore {
                    if !e.is_none() && matches!(self.kind_of(e), K::Array | K::ArrayConst) {
                        self.set_ty(count, Tys::USIZE);
                        return Ok(self.shallow(e));
                    }
                    return unsupported("array length requires a known array type", count);
                }
                let count_ty = self.check_expr(count, Expect::Has(Tys::USIZE))?;
                self.coerce(count, count_ty, Tys::USIZE)?;
                if let Res::ConstParam(index) = self.t.res(count) {
                    let kinds = self.world.def_param_kinds.get(&self.t.def);
                    if kinds.and_then(|ks| ks.get(index as usize)) != Some(&nanorust_export::schema::PARAM_CONST) {
                        return type_error("expected a const parameter for array repeat count", count);
                    }
                    let param = self.world.tys.param(index);
                    return Ok(self.world.tys.array_const(elem_ty, param));
                }
                if let Some(len) = self.eval_repeat_count(count) {
                    let length = self.world.tys.const_int_u128(u128::from(len));
                    return Ok(self.world.tys.array_const(elem_ty, length));
                }
                if let Some(len_ty) = self.lower_body_const_arg(count)
                    && self.world.tys.kind(len_ty) != K::ConstInt
                {
                    return Ok(self.world.tys.array_const(elem_ty, len_ty));
                }
                unsupported("array repeat count must be a representable constant usize", count)
            }
            N::ExprUnary => self.check_unary(expr, expect, usage),
            N::ExprBinary => self.check_binary(expr, expect),
            N::ExprAssign => {
                let children = self.src.children(expr);
                match self.src.kind(children[0]) {
                    N::ExprTuple => {
                        let elems = self.src.children(children[0]);
                        let mut elem_tys = Vec::with_capacity(elems.len());
                        for &el in &elems {
                            if self.src.kind(el) == N::ExprUnderscore {
                                let v = self.fresh(K::Var);
                                self.set_ty(el, v);
                                elem_tys.push(v);
                            } else {
                                if matches!(self.src.kind(el), N::ExprTuple | N::ExprCall | N::ExprStruct | N::ExprArray) {
                                    return unsupported("destructuring assignment", expr);
                                }
                                let t = self.check_expr_for(el, Expect::None, PlaceUse::Mutable)?;
                                self.mark_place_mut_capture(el);
                                elem_tys.push(t);
                            }
                        }
                        let lhs = self.world.tys.tuple(&elem_tys);
                        self.set_ty(children[0], lhs);
                        let rhs = self.check_expr(children[1], Expect::Has(lhs))?;
                        self.coerce(children[1], rhs, lhs)?;
                        Ok(Tys::UNIT)
                    }
                    N::ExprUnderscore => {
                        let rhs = self.check_expr(children[1], Expect::None)?;
                        self.set_ty(children[0], rhs);
                        Ok(Tys::UNIT)
                    }
                    N::ExprCall | N::ExprStruct | N::ExprArray => unsupported("destructuring assignment", expr),
                    _ => {
                        let lhs = self.check_expr_for(children[0], Expect::None, PlaceUse::Mutable)?;
                        self.mark_place_mut_capture(children[0]);
                        let rhs = self.check_expr(children[1], Expect::Has(lhs))?;
                        self.coerce(children[1], rhs, lhs)?;
                        Ok(Tys::UNIT)
                    }
                }
            }
            N::ExprAssignOp => {
                let children = self.src.children(expr);
                let lhs_raw = self.check_expr_for(children[0], Expect::None, PlaceUse::Mutable)?;
                let mut lhs = self.normalize(lhs_raw);
                self.mark_place_mut_capture(children[0]);
                let op = self.binary_op(expr);
                let is_shift = op == "<<" || op == ">>";
                let rhs_expect = if is_shift { Expect::None } else { Expect::Has(lhs) };
                let rhs = self.check_expr(children[1], rhs_expect)?;
                let rhs = self.deref_prim_operand(children[1], rhs);
                let mut rhs = self.normalize(rhs);
                lhs = self.normalize(lhs);
                let kl = self.kind_of(lhs);
                let kr = self.kind_of(rhs);
                if !(kl.is_numeric() || kl == K::Bool || kl.is_infer()) || !(kr.is_numeric() || kr == K::Bool || kr.is_infer()) {
                    if kl == K::Adt
                        && kr == K::Adt
                        && self.world.tys.a(lhs) == self.world.tys.a(rhs)
                        && (self.has_unresolved(lhs) || self.has_unresolved(rhs))
                    {
                        let snap = self.snapshot();
                        if !self.unify(lhs, rhs) {
                            self.rollback(snap);
                        }
                        lhs = self.normalize(lhs);
                        rhs = self.normalize(rhs);
                    }
                    let trait_path = match op.as_str() {
                        "+" => Some(("core::ops::arith::AddAssign", "add_assign")),
                        "-" => Some(("core::ops::arith::SubAssign", "sub_assign")),
                        "*" => Some(("core::ops::arith::MulAssign", "mul_assign")),
                        "/" => Some(("core::ops::arith::DivAssign", "div_assign")),
                        "%" => Some(("core::ops::arith::RemAssign", "rem_assign")),
                        "&" => Some(("core::ops::bit::BitAndAssign", "bitand_assign")),
                        "|" => Some(("core::ops::bit::BitOrAssign", "bitor_assign")),
                        "^" => Some(("core::ops::bit::BitXorAssign", "bitxor_assign")),
                        "<<" => Some(("core::ops::bit::ShlAssign", "shl_assign")),
                        ">>" => Some(("core::ops::bit::ShrAssign", "shr_assign")),
                        _ => None,
                    };
                    if let Some((tp, mname)) = trait_path
                        && let Some(trait_def) = self
                            .world
                            .path_def(tp)
                            .or_else(|| self.world.path_def(&tp.replace("::arith::", "::").replace("::bit::", "::")))
                        && let Some(method) = self.world.trait_method(trait_def, mname)
                    {
                        let lhs_z = self.zonk(lhs);
                        if is_shift && self.kind_of(rhs) == K::IntVar {
                            self.unify_unique_trait_impl(trait_def, &[lhs_z, rhs])?;
                        }
                        let rhs_z = self.zonk(rhs);
                        if !self.has_unresolved(lhs_z) && !self.has_unresolved(rhs_z) {
                            if self.implemented(trait_def, &[lhs_z, rhs_z], 0)? {
                                let args = self.world.tys.tuple(&[lhs_z, rhs_z]);
                                self.set_res(expr, Res::Def(method));
                                self.set_args(expr, args);
                                return Ok(Tys::UNIT);
                            }
                            if self.world.tys.kind(rhs_z).is_ref() {
                                let inner = self.world.tys.inner(rhs_z);
                                if let Some((target, _)) = self.world.deref_target(inner) {
                                    let coerced_rhs = self.world.tys.reference(target, false);
                                    if self.implemented(trait_def, &[lhs_z, coerced_rhs], 0)? {
                                        self.coerce(children[1], rhs, coerced_rhs)?;
                                        let args = self.world.tys.tuple(&[lhs_z, coerced_rhs]);
                                        self.set_res(expr, Res::Def(method));
                                        self.set_args(expr, args);
                                        return Ok(Tys::UNIT);
                                    }
                                }
                            }
                        }
                    }
                    return unsupported("compound assignment through a trait", expr);
                }
                if is_shift {
                    if !(kr.is_int() || kr == K::IntVar) {
                        return type_error("shift by a non-integer", expr);
                    }
                } else if !self.unify(lhs, rhs) {
                    return self.mismatch(expr, lhs, rhs);
                }
                self.set_res(expr, Res::Builtin);
                Ok(Tys::UNIT)
            }
            N::ExprCast => {
                let children = self.src.children(expr);
                let target = self.lower_body_ty(children[1])?;
                let kind = self.world.tys.kind(target);
                let infer_pointee = kind.is_ptr() && self.world.tys.kind(self.world.tys.inner(target)) == K::Var;
                if let Expect::Has(exp) = expect
                    && (kind.is_infer() || infer_pointee)
                {
                    let _ = self.unify(target, exp);
                }
                let ty = self.check_expr(children[0], Expect::Cast(target))?;
                let source = self.kind_of(ty);
                if (source == K::Var && self.kind_of(target).is_numeric())
                    || ((infer_pointee || kind == K::Var) && source.is_ptr())
                    || (self.kind_of(target) == K::Var && (source == K::Adt || source.is_ref()))
                {
                    self.deferred_casts.push((expr, children[0]));
                } else {
                    self.check_cast(expr, children[0], ty, target)?;
                }
                Ok(target)
            }
            N::ExprRef => {
                let children = self.src.children(expr);
                let inner = children[0];
                let lo = self.src.lo(expr);
                let raw = self.src.tok(lo + 1) == T::Ident
                    && self.src.text(lo + 1) == "raw"
                    && matches!(self.src.tok(lo + 2), T::KwConst | T::KwMut);
                if raw {
                    let mutable = self.src.tok(lo + 2) == T::KwMut;
                    let usage = if mutable { PlaceUse::Mutable } else { PlaceUse::Shared };
                    let ty = self.check_expr_for(inner, Expect::None, usage)?;
                    if mutable {
                        self.mark_place_mut_capture(inner);
                    }
                    return Ok(self.world.tys.ptr(ty, mutable));
                }
                let mutable = self.src.tok(lo + 1) == T::KwMut;
                let inner_expect = match expect {
                    Expect::Has(e) => {
                        let s = self.shallow(e);
                        let k = self.world.tys.kind(s);
                        if k.is_ref() {
                            let pointee = self.world.tys.inner(s);
                            let pk = self.kind_of(pointee);
                            if (pk == K::Slice && !matches!(self.src.kind(inner), N::ExprArray | N::ExprRepeat))
                                || pk == K::Str
                                || (pk == K::Dyn && self.src.kind(inner) != N::ExprClosure)
                            {
                                Expect::None
                            } else {
                                Expect::Has(pointee)
                            }
                        } else {
                            Expect::None
                        }
                    }
                    _ => Expect::None,
                };
                let usage = if mutable { PlaceUse::Mutable } else { PlaceUse::Shared };
                let ty = self.check_expr_for(inner, inner_expect, usage)?;
                if mutable {
                    self.mark_place_mut_capture(inner);
                }
                Ok(self.world.tys.reference(ty, mutable))
            }
            N::ExprIf => self.check_if(expr, expect),
            N::ExprLet => unsupported("let expression outside an if or while condition", expr),
            N::ExprWhile => {
                let children = self.src.children(expr);
                let (label, rest) = self.split_label(&children);
                let cond = rest[0];
                let body = rest[1];
                let scope = self.scopes.len();
                self.check_cond(cond)?;
                self.loops.push(LoopCx {
                    label,
                    ty: Tys::UNIT,
                    breaks: false,
                    is_loop: false,
                    is_block: false,
                });
                let saved = self.diverges;
                let ty = self.check_block(body, Expect::Has(Tys::UNIT))?;
                self.coerce(body, ty, Tys::UNIT)?;
                self.diverges = saved;
                self.loops.pop();
                self.scopes.truncate(scope);
                Ok(Tys::UNIT)
            }
            N::ExprLoop => {
                let children = self.src.children(expr);
                let (label, rest) = self.split_label(&children);
                let body = rest[0];
                let var = match expect {
                    Expect::Has(e) => e,
                    _ => self.fresh(K::Var),
                };
                self.loops.push(LoopCx {
                    label,
                    ty: var,
                    breaks: false,
                    is_loop: true,
                    is_block: false,
                });
                let saved = self.diverges;
                let ty = self.check_block(body, Expect::Has(Tys::UNIT))?;
                self.coerce(body, ty, Tys::UNIT)?;
                self.diverges = saved;
                let cx = self.loops.pop().expect("loop");
                if cx.breaks { Ok(var) } else { Ok(Tys::NEVER) }
            }
            N::ExprFor => {
                let children = self.src.children(expr);
                let (label, rest) = self.split_label(&children);
                if rest.len() != 3 {
                    return unsupported("for loop shape", expr);
                }
                let (pat, iter, body) = (rest[0], rest[1], rest[2]);
                if let Some(chain) = self.try_check_iter_pipeline_for(body, iter)? {
                    let item = chain.out_item_ty;
                    self.t.iter_chains.insert(expr, chain);
                    let scope = self.scopes.len();
                    self.check_pat(pat, item, 0)?;
                    self.loops.push(LoopCx {
                        label,
                        ty: Tys::UNIT,
                        breaks: false,
                        is_loop: false,
                        is_block: false,
                    });
                    let saved = self.diverges;
                    let ty = self.check_block(body, Expect::Has(Tys::UNIT))?;
                    self.coerce(body, ty, Tys::UNIT)?;
                    self.diverges = saved;
                    self.loops.pop();
                    self.scopes.truncate(scope);
                    self.set_res(expr, Res::Combinator(60));
                    return Ok(Tys::UNIT);
                }
                let raw_iter_ty = self.check_expr(iter, Expect::None)?;
                let shallow_iter = self.shallow(raw_iter_ty);
                let standalone = self.world.standalone_iterator(shallow_iter);
                let deferred_iter = if let Some(iter) = standalone {
                    Some((iter.item, false))
                } else if self.world.tys.kind(shallow_iter) == K::Adt {
                    let adt = self.world.tys.a(shallow_iter);
                    let is_range = self.world.lang_def("Range") == Some(adt)
                        || self.world.lang_def("RangeInclusive") == Some(adt)
                        || self.world.path_def("core::ops::range::Range") == Some(adt)
                        || self.world.path_def("core::ops::range::RangeInclusive") == Some(adt);
                    if is_range && self.world.tys.args_of(shallow_iter).len() == 1 {
                        let arg0 = self.shallow(self.world.tys.arg(shallow_iter, 0));
                        if self.world.tys.kind(arg0).is_infer() {
                            Some((arg0, false))
                        } else {
                            None
                        }
                    } else {
                        None
                    }
                } else if matches!(self.world.tys.kind(shallow_iter), K::Array | K::ArrayConst) {
                    Some((self.world.tys.inner(shallow_iter), true))
                } else {
                    None
                };
                let (iter_ty, item, builtin_for) = if let Some((elem, builtin)) = deferred_iter {
                    (shallow_iter, elem, builtin)
                } else {
                    let iter_ty = self.resolve_vars(raw_iter_ty);
                    if self.world.tys.kind(iter_ty).is_infer() {
                        return unsupported("for loop over a generic or uninferred iterator", expr);
                    }
                    let (item, builtin_for) = if self.world.tys.kind(iter_ty) == K::Array {
                        (self.world.tys.inner(iter_ty), true)
                    } else if self.world.tys.kind(iter_ty).is_ref()
                        && matches!(self.world.tys.kind(self.world.tys.inner(iter_ty)), K::Slice | K::Array)
                    {
                        let pointee = self.world.tys.inner(iter_ty);
                        let elem = self.world.tys.inner(pointee);
                        let mutable = self.world.tys.kind(iter_ty) == K::RefMut;
                        (self.world.tys.reference(elem, mutable), true)
                    } else if let Some(elem) = self.world.standalone_vec_ref_element(iter_ty) {
                        let mutable = self.world.tys.kind(iter_ty) == K::RefMut;
                        (self.world.tys.reference(elem, mutable), true)
                    } else if self.world.tys.kind(iter_ty) == K::Adt
                        && self.world.path_eq(self.world.tys.a(iter_ty), "crate::__sa_rt::Vec")
                        && self.world.tys.args_of(iter_ty).len() == 1
                    {
                        (self.world.tys.arg(iter_ty, 0), true)
                    } else if self.world.tys.kind(iter_ty) == K::Param
                        || (self.world.tys.kind(iter_ty).is_ref()
                            && self.world.tys.kind(self.world.tys.inner(iter_ty)) == K::Param
                            && self
                                .world
                                .path_def("core::iter::IntoIterator")
                                .is_some_and(|into| self.param_bounds(iter_ty).iter().any(|(bound, _)| *bound == into)))
                    {
                        let item_sym = self.world.syms.intern("Item");
                        let mut found = None;
                        let mut cursor = self.t.def;
                        while cursor != NONE {
                            if let Some(list) = self.world.proj_bounds.get(&cursor) {
                                for &(bty, _, asym, rhs) in list {
                                    if bty == iter_ty && asym == item_sym {
                                        found = Some(rhs);
                                        break;
                                    }
                                }
                            }
                            if found.is_some() {
                                break;
                            }
                            let next = self.world.def_parent[cursor as usize];
                            if next == cursor {
                                break;
                            }
                            cursor = next;
                        }
                        if found.is_none() {
                            let mut cur = self.t.def;
                            while cur != NONE && found.is_none() {
                                let bounds: Vec<u32> = self
                                    .world
                                    .bounds
                                    .get(&cur)
                                    .map(|list| list.iter().filter(|(bty, _, _)| *bty == iter_ty).map(|(_, td, _)| *td).collect())
                                    .unwrap_or_default();
                                for td in bounds {
                                    let tp = self.world.path_small(td);
                                    if (tp.ends_with("::IntoIterator") || tp.ends_with("::Iterator"))
                                        && let Some(item_def) = self.world.trait_assoc_ty(td, "Item")
                                    {
                                        found = Some(self.world.tys.intern(K::Alias, item_def, 0, &[iter_ty]));
                                        break;
                                    }
                                }
                                let next = self.world.def_parent[cur as usize];
                                if next == cur {
                                    break;
                                }
                                cur = next;
                            }
                        }
                        if let Some(item) = found {
                            (item, false)
                        } else {
                            return unsupported("for loop iterator types", expr);
                        }
                    } else if let Some((_, item)) = self.world.for_types(iter_ty) {
                        (item, false)
                    } else if let Some(item) = self.iter_item_ty(iter_ty, 0) {
                        (item, false)
                    } else {
                        return unsupported("for loop iterator types", expr);
                    };
                    (iter_ty, item, builtin_for)
                };
                let loop_method = if let Some(iter) = standalone {
                    iter.next
                } else if builtin_for {
                    NONE
                } else {
                    let Some(into_iter) = self.world.lang_def("into_iter") else {
                        return unsupported("IntoIterator::into_iter lang item", expr);
                    };
                    into_iter
                };
                let scope = self.scopes.len();
                self.check_pat(pat, item, 0)?;
                self.loops.push(LoopCx {
                    label,
                    ty: Tys::UNIT,
                    breaks: false,
                    is_loop: false,
                    is_block: false,
                });
                let saved = self.diverges;
                let ty = self.check_block(body, Expect::Has(Tys::UNIT))?;
                self.coerce(body, ty, Tys::UNIT)?;
                self.diverges = saved;
                self.loops.pop();
                self.scopes.truncate(scope);
                if builtin_for {
                    self.set_res(expr, Res::Builtin);
                } else {
                    self.set_res(expr, Res::Def(loop_method));
                    let args = if standalone.is_some() {
                        let params = self.world.tys.args_small(iter_ty);
                        self.world.tys.tuple(&params)
                    } else {
                        self.world.tys.tuple(&[iter_ty])
                    };
                    self.set_args(expr, args);
                }
                Ok(Tys::UNIT)
            }
            N::ExprBreak => {
                let children = self.src.children(expr);
                let (label, rest) = self.split_label(&children);
                let target = self.find_loop(label, expr)?;
                let value = rest.first().copied();
                let (is_loop, ty) = (self.loops[target].is_loop, self.loops[target].ty);
                if let Some(value) = value {
                    if !is_loop {
                        return type_error("break with a value inside a while or for loop", expr);
                    }
                    let actual = self.check_expr(value, Expect::Has(ty))?;
                    self.coerce(value, actual, ty)?;
                } else if is_loop && !self.unify(ty, Tys::UNIT) {
                    return self.mismatch(expr, ty, Tys::UNIT);
                }
                self.loops[target].breaks = true;
                self.set_res(expr, Res::Field(target as u32));
                Ok(Tys::NEVER)
            }
            N::ExprContinue => {
                let children = self.src.children(expr);
                let (label, _) = self.split_label(&children);
                let target = self.find_loop(label, expr)?;
                if self.loops[target].is_block {
                    return type_error("continue cannot target a labeled block", expr);
                }
                self.set_res(expr, Res::Field(target as u32));
                Ok(Tys::NEVER)
            }
            N::ExprReturn => {
                let children = self.src.children(expr);
                let ret = self.t.ret;
                if let Some(value) = children.first() {
                    let ty = self.check_expr(*value, Expect::Has(ret))?;
                    self.coerce(*value, ty, ret)?;
                } else if !self.unify(ret, Tys::UNIT) {
                    return self.mismatch(expr, ret, Tys::UNIT);
                }
                Ok(Tys::NEVER)
            }
            N::ExprMatch => self.check_match(expr, expect),
            N::ExprCall => self.check_call(expr, expect),
            N::ExprMethod => self.check_method(expr, expect),
            N::ExprField => self.check_field(expr),
            N::ExprIndex => {
                let children = self.src.children(expr);
                let base = self.check_expr(children[0], Expect::None)?;
                let mut derefs = 0u8;
                let mut current = base;
                loop {
                    let s = self.normalize(current);
                    let k = self.world.tys.kind(s);
                    match k {
                        K::Array | K::ArrayConst | K::Slice => {
                            let index = self.check_expr(children[1], Expect::None)?;
                            if self.kind_of(index) == K::IntVar {
                                self.unify(index, Tys::USIZE);
                            }
                            self.unify_range_intvar(index);
                            let snap = self.snapshot();
                            if self.unify(index, Tys::USIZE) {
                                self.adj_mut(children[0]).derefs = derefs;
                                self.set_res(expr, Res::Builtin);
                                return Ok(self.world.tys.inner(s));
                            }
                            self.rollback(snap);
                            let slice_ty = if matches!(k, K::Array | K::ArrayConst) {
                                self.world.tys.slice(self.world.tys.inner(s))
                            } else {
                                s
                            };
                            let base_ty = self.zonk(slice_ty);
                            let index_ty = self.zonk(index);
                            if !self.has_unresolved(index_ty) && self.is_usize_range_ty(index_ty) {
                                self.adj_mut(children[0]).derefs = derefs;
                                self.set_res(expr, Res::Builtin);
                                return Ok(slice_ty);
                            }
                            if self.has_unresolved(base_ty) || self.has_unresolved(index_ty) {
                                return unsupported("builtin index by a range or a non-usize", expr);
                            }
                            let output = if !self.world.tys.has_param(base_ty) && !self.world.tys.has_param(index_ty) {
                                let Some(out) = self.world.index_output(base_ty, index_ty) else {
                                    return unsupported("builtin index by a range or a non-usize", expr);
                                };
                                out
                            } else if let Some(index_trait) = self.world.lang_def("index")
                                && let Some(output) = self.world.trait_assoc_def(index_trait, "Output")
                                && let Some(ty) = self.world.normalize_assoc(output, &[base_ty, index_ty])
                            {
                                self.normalize(ty)
                            } else if let Some(slice_idx_trait) = self
                                .world
                                .path_def("core::slice::index::SliceIndex")
                                .or_else(|| self.world.path_def("core::slice::SliceIndex"))
                                && let Some(out_assoc) = self.world.trait_assoc_def(slice_idx_trait, "Output")
                            {
                                let alias = self.world.tys.intern(K::Alias, out_assoc, 0, &[index_ty, base_ty]);
                                self.normalize(alias)
                            } else {
                                return unsupported("builtin index by a range or a non-usize", expr);
                            };
                            let Some(method) = self
                                .world
                                .lang_def("index")
                                .and_then(|trait_def| self.world.trait_method(trait_def, "index"))
                            else {
                                return unsupported("Index lang item", expr);
                            };
                            self.adj_mut(children[0]).derefs = derefs;
                            self.set_res(expr, Res::Def(method));
                            let args = self.world.tys.tuple(&[base_ty, index_ty]);
                            self.set_args(expr, args);
                            return Ok(output);
                        }
                        K::Ref | K::RefMut => {
                            derefs += 1;
                            current = self.world.tys.inner(s);
                        }
                        K::Adt | K::Str | K::Param | K::Alias => {
                            let index = self.check_expr(children[1], Expect::None)?;
                            let index_kind = self.kind_of(index);
                            if k == K::Adt
                                && !self.world.tys.args_of(s).is_empty()
                                && matches!(self.world.name(self.world.tys.a(s)), "BTreeMap" | "HashMap")
                                && index_kind.is_ref()
                            {
                                let k_ty = self.resolve_vars(self.world.tys.arg(s, 0));
                                let idx_s = self.shallow(index);
                                let q_ty = self.shallow(self.world.tys.inner(idx_s));
                                if self.world.tys.kind(k_ty).is_int() && self.world.tys.kind(q_ty) == K::IntVar {
                                    let _ = self.unify(q_ty, k_ty);
                                }
                            }
                            if index_kind == K::IntVar {
                                self.unify(index, Tys::USIZE);
                            }
                            self.unify_range_intvar(index);
                            let mut base_ty = self.resolve_vars(s);
                            let mut index_ty = self.zonk(index);
                            if k == K::Adt
                                && (self.has_unresolved(base_ty) || self.has_unresolved(index_ty))
                                && let Some(idx_trait) = self.world.lang_def("index")
                            {
                                self.unify_unique_trait_impl(idx_trait, &[base_ty, index_ty])?;
                                base_ty = self.resolve_vars(base_ty);
                                index_ty = self.zonk(index_ty);
                            }
                            if self.has_unresolved(index_ty) {
                                return unsupported("overloaded index on an uninferred or generic type", expr);
                            }
                            let output = if (k == K::Str
                                || (k == K::Adt && Some(self.world.tys.a(base_ty)) == self.world.prelude_def("String", true)))
                                && self.is_usize_range_ty(index_ty)
                            {
                                Tys::STR
                            } else if k == K::Adt
                                && Some(self.world.tys.a(base_ty)) == self.world.prelude_def("Vec", true)
                                && !self.world.tys.args_of(base_ty).is_empty()
                                && (index_ty == Tys::USIZE || self.is_usize_range_ty(index_ty))
                            {
                                if index_ty == Tys::USIZE {
                                    self.world.tys.arg(base_ty, 0)
                                } else {
                                    self.world.tys.slice(self.world.tys.arg(base_ty, 0))
                                }
                            } else if !self.world.tys.kind(base_ty).is_infer()
                                && (self.world.tys.has_param(index_ty) || self.world.tys.has_param(base_ty) || self.has_unresolved(base_ty))
                                && let Some(idx_trait) = self.world.lang_def("index")
                                && let Some(out_assoc) = self.world.trait_assoc_def(idx_trait, "Output")
                                && self.implemented(idx_trait, &[base_ty, index_ty], 0)?
                            {
                                let out = self.world.tys.intern(K::Alias, out_assoc, 0, &[base_ty, index_ty]);
                                self.normalize(out)
                            } else if !self.has_unresolved(base_ty)
                                && !self.world.tys.has_param(base_ty)
                                && let Some(out) = self.world.index_output(base_ty, index_ty)
                            {
                                out
                            } else if !self.has_unresolved(base_ty)
                                && self.world.tys.kind(index_ty) == K::Ref
                                && self.world.tys.args_of(base_ty).len() >= 2
                                && (self
                                    .world
                                    .path_eq(self.world.tys.a(base_ty), "alloc::collections::btree::map::BTreeMap")
                                    || self
                                        .world
                                        .path_eq(self.world.tys.a(base_ty), "std::collections::hash::map::HashMap"))
                            {
                                self.world.tys.arg(base_ty, 1)
                            } else if derefs < 7
                                && let Some((target, overloaded)) = self.world.deref_target(base_ty)
                            {
                                if overloaded {
                                    self.adj_mut(children[0]).overloaded |= 1 << derefs;
                                }
                                derefs += 1;
                                current = target;
                                continue;
                            } else if self.has_unresolved(base_ty) || self.world.tys.has_param(base_ty) {
                                return unsupported("overloaded index on an uninferred or generic type", expr);
                            } else {
                                return unsupported("overloaded index without a unique Index impl", expr);
                            };
                            let Some(method) = self
                                .world
                                .lang_def("index")
                                .and_then(|trait_def| self.world.trait_method(trait_def, "index"))
                            else {
                                return unsupported("Index lang item", expr);
                            };
                            self.adj_mut(children[0]).derefs = derefs;
                            self.set_res(expr, Res::Def(method));
                            let args = self.world.tys.tuple(&[base_ty, index_ty]);
                            self.set_args(expr, args);
                            return Ok(output);
                        }
                        _ => return unsupported("index of this type", expr),
                    }
                }
            }
            N::ExprStruct => self.check_struct_expr(expr, expect),
            N::ExprRange => {
                let children = self.src.children(expr);
                let inclusive =
                    (self.src.lo(expr)..self.src.hi(expr)).any(|token| self.src.tok(token) == T::Eq && self.src.tok(token - 1) == T::Dot);
                let (lo, hi) = match children.len() {
                    2 => (Some(children[0]), Some(children[1])),
                    1 if self.src.lo(children[0]) == self.src.lo(expr) => (Some(children[0]), None),
                    1 => (None, Some(children[0])),
                    _ => (None, None),
                };
                let elem = match expect {
                    Expect::Has(e) => {
                        let s = self.shallow(e);
                        if self.world.tys.kind(s) == K::Adt && self.world.tys.args_of(s).len() == 1 {
                            self.world.tys.arg(s, 0)
                        } else {
                            self.fresh(K::Var)
                        }
                    }
                    _ => self.fresh(K::Var),
                };
                for bound in [lo, hi].into_iter().flatten() {
                    let ty = self.check_expr(bound, Expect::Has(elem))?;
                    self.coerce(bound, ty, elem)?;
                }
                let lang = match (lo.is_some(), hi.is_some(), inclusive) {
                    (false, false, false) => "RangeFull",
                    (true, true, false) => "Range",
                    (true, false, false) => "RangeFrom",
                    (false, true, false) => "RangeTo",
                    (false, true, true) => "RangeToInclusive",
                    (true, true, true) => "RangeInclusive",
                    _ => return unsupported("range kind", expr),
                };
                let Some(def) = self.world.lang_def(lang) else {
                    return unsupported("range lang item", expr);
                };
                if !self.world.load_adt(def) {
                    return unsupported("range type from the records", expr);
                }
                if lang == "RangeFull" {
                    self.set_res(expr, Res::Def(def));
                    return Ok(self.world.tys.adt(def, &[]));
                }
                if inclusive && lo.is_some() {
                    let Some(new) = self.world.lang_def("range_inclusive_new") else {
                        return unsupported("RangeInclusive::new lang item", expr);
                    };
                    self.set_res(expr, Res::Def(new));
                    let args = self.world.tys.tuple(&[elem]);
                    self.set_args(expr, args);
                } else {
                    self.set_res(expr, Res::Def(def));
                }
                Ok(self.world.tys.adt(def, &[elem]))
            }
            N::ExprTry => {
                let inner = self.src.children(expr)[0];
                let inner_expect = if let Expect::Has(exp_ty) = expect {
                    let ret_s = self.shallow(self.t.ret);
                    if self.world.tys.kind(ret_s) == K::Adt {
                        let rdef = self.world.tys.a(ret_s);
                        if self.world.prelude_def("Option", true) == Some(rdef) {
                            Expect::Has(self.world.tys.adt(rdef, &[exp_ty]))
                        } else if self.world.prelude_def("Result", true) == Some(rdef) {
                            let ev = self.fresh(K::Var);
                            Expect::Has(self.world.tys.adt(rdef, &[exp_ty, ev]))
                        } else if self.world.is_control_flow(rdef) && self.world.tys.args_of(ret_s).len() == 2 {
                            let break_ty = self.world.tys.arg(ret_s, 0);
                            Expect::Has(self.world.tys.adt(rdef, &[break_ty, exp_ty]))
                        } else {
                            Expect::None
                        }
                    } else {
                        Expect::None
                    }
                } else {
                    Expect::None
                };
                let ty = self.check_expr(inner, inner_expect)?;
                let mut s = self.resolve_vars(ty);
                let Some((output, residual)) = self.world.try_parts(s) else {
                    return unsupported("? on a type other than Option or Result", expr);
                };
                let mut ret = self.shallow(self.t.ret);
                let opt_def = self.world.prelude_def("Option", true);
                let res_def = self.world.prelude_def("Result", true);
                if self.world.tys.kind(ret) == K::Var {
                    if self.world.tys.kind(s) == K::Adt {
                        let s_def = self.world.tys.a(s);
                        if Some(s_def) == opt_def {
                            let ok_var = self.fresh(K::Var);
                            let opt_ty = self.world.tys.adt(s_def, &[ok_var]);
                            let _ = self.unify(ret, opt_ty);
                            ret = self.shallow(self.t.ret);
                        } else if Some(s_def) == res_def {
                            let ok_var = self.fresh(K::Var);
                            let err_ty = self.world.tys.arg(s, 1);
                            let err_var = self.fresh(K::Var);
                            let res_ty = self.world.tys.adt(s_def, &[ok_var, err_var]);
                            let _ = self.unify(ret, res_ty);
                            self.try_err_defaults.push((err_var, err_ty));
                            ret = self.shallow(self.t.ret);
                        } else if self.world.is_control_flow(s_def) {
                            let cont = self.fresh(K::Var);
                            let break_ty = self.world.tys.arg(s, 0);
                            let flow = self.world.tys.adt(s_def, &[break_ty, cont]);
                            let _ = self.unify(ret, flow);
                            ret = self.shallow(self.t.ret);
                        }
                    }
                } else if self.world.tys.kind(s) == K::Adt
                    && self.world.tys.kind(ret) == K::Adt
                    && Some(self.world.tys.a(s)) == res_def
                    && Some(self.world.tys.a(ret)) == res_def
                    && self.world.tys.args_of(s).len() >= 2
                    && self.world.tys.args_of(ret).len() >= 2
                {
                    let inner_ok = self.resolve_vars(self.world.tys.arg(s, 0));
                    if self.world.tys.kind(inner_ok) == K::Var {
                        self.try_ok_defaults.push(inner_ok);
                    }
                    let inner_err = self.resolve_vars(self.world.tys.arg(s, 1));
                    let ret_err = self.resolve_vars(self.world.tys.arg(ret, 1));
                    if self.has_unresolved(inner_err) {
                        let snap = self.snapshot();
                        if self.unify(inner_err, ret_err) {
                            s = self.resolve_vars(ty);
                        } else {
                            self.rollback(snap);
                            if let Some(from) = self.world.path_def("core::convert::From") {
                                self.unify_unique_trait_impl(from, &[ret_err, inner_err])?;
                                s = self.resolve_vars(ty);
                            }
                        }
                    } else if self.has_unresolved(ret_err) {
                        self.try_err_defaults.push((ret_err, inner_err));
                    }
                }
                let source_flow = self.world.is_control_flow(self.world.tys.a(residual));
                let target_flow = self.world.tys.kind(ret) == K::Adt && self.world.is_control_flow(self.world.tys.a(ret));
                if source_flow || target_flow {
                    if !source_flow
                        || !target_flow
                        || self.world.tys.args_of(ret).len() != 2
                        || !self.unify(self.world.tys.arg(residual, 0), self.world.tys.arg(ret, 0))
                    {
                        return type_error("incompatible ControlFlow residual", expr);
                    }
                    s = self.resolve_vars(ty);
                } else if self.world.tys.kind(ret) == K::Adt
                    && self.world.path_small(self.world.tys.a(ret)) == "core::task::poll::Poll"
                    && Some(self.world.tys.a(residual)) == res_def
                {
                    let source_err = self.world.tys.arg(residual, 1);
                    let ret = self.resolve_vars(ret);
                    if let Some((_, target)) = self.world.try_parts(ret) {
                        let target_err = self.world.tys.arg(target, 1);
                        if self.has_unresolved(source_err) {
                            let snap = self.snapshot();
                            if self.unify(source_err, target_err) {
                                s = self.resolve_vars(ty);
                            } else {
                                self.rollback(snap);
                            }
                        }
                    } else if self.has_unresolved(ret) {
                        self.deferred_poll_tries.push((expr, ret, source_err));
                    } else {
                        return unsupported("? in a fn that does not return Option or Result", expr);
                    }
                } else if self.world.try_parts(ret).is_none() {
                    return unsupported("? in a fn that does not return Option or Result", expr);
                }
                let Some(branch) = self.world.lang_def("branch") else {
                    return unsupported("Try::branch lang item", expr);
                };
                self.set_res(expr, Res::Def(branch));
                let args = self.world.tys.tuple(&[s]);
                self.set_args(expr, args);
                Ok(output)
            }
            N::ExprClosure => {
                let (exp_params, exp_ret) = match expect {
                    Expect::Has(e) => {
                        let s = self.shallow(e);
                        match self.world.tys.kind(s) {
                            K::FnPtr => {
                                let parts = self.world.tys.args_of(s).to_vec();
                                let (ret, inputs) = parts.split_last().expect("fn ptr output");
                                (Some(inputs.to_vec()), Expect::Has(*ret))
                            }
                            K::Closure => {
                                let id = self.world.tys.a(s) as usize;
                                let cargs = self.world.tys.args_of(s).to_vec();
                                let inputs: Vec<Ty> = self.world.closures[id]
                                    .params
                                    .iter()
                                    .map(|p| self.world.tys.subst(*p, &cargs))
                                    .collect();
                                let ret = self.world.subst_ty(self.world.closures[id].ret, &cargs);
                                (Some(inputs), Expect::Has(ret))
                            }
                            K::Dyn => {
                                if let Some((_, inputs, ret)) = self.world.dyn_fn_sig(self.world.tys.a(s)) {
                                    (Some(inputs), Expect::Has(ret))
                                } else {
                                    (None, Expect::None)
                                }
                            }
                            _ => {
                                if e == self.t.ret
                                    && let Some((ins, out)) = self.opaque_ret_fn.clone()
                                {
                                    (Some(ins), Expect::Has(out))
                                } else {
                                    (None, Expect::None)
                                }
                            }
                        }
                    }
                    _ => (None, Expect::None),
                };
                self.check_closure(expr, exp_params.as_deref(), exp_ret)
            }
            N::ExprMac => self.check_expr_mac(expr),
            N::ExprUnderscore => unsupported("underscore expression", expr),
            N::ExprAwait => self.check_await(expr),
            N::ExprAsync => self.check_async_block(expr, expect),
            N::ExprGen | N::ExprYield => unsupported("async or generator", expr),
            _ => unsupported("expression kind", expr),
        }
    }

    fn check_expr_mac(&mut self, expr: u32) -> R<Ty> {
        let mname = self.src.text(self.src.lo(expr));
        if mname == "i"
            && let Some(args_node) = self.src.children(expr).into_iter().find(|&c| self.src.kind(c) == N::MacArgs)
        {
            let lo = self.src.lo(args_node) + 1;
            let hi = self.src.hi(args_node).saturating_sub(1);
            let mut comma = None;
            for t in lo..hi {
                if self.src.tok(t) == T::Comma {
                    comma = Some(t);
                    break;
                }
            }
            if let Some(c) = comma
                && c == lo + 1
                && self.src.tok(lo).is_ident_like()
                && c + 1 < hi
                && self.src.tok(c + 1).is_ident_like()
            {
                let arr_sym = self.sym(self.src.ident(lo));
                let idx_sym = self.sym(self.src.ident(c + 1));
                let rest_ok = c + 2 == hi || (c + 4 == hi && self.src.tok(c + 2) == T::KwAs && self.src.ident(c + 3) == "usize");
                if rest_ok
                    && let Some(arr_def) = crate::collect::lookup_in(self.world, self.items, self.tycx.module, arr_sym, false, 0)
                    && matches!(self.world.kind(arr_def), DefKind::Const | DefKind::Static)
                    && let Some(idx_local) = self.lookup_local(idx_sym)
                {
                    let arr_ty = self.world.def_ty[arr_def as usize];
                    if !arr_ty.is_none() && self.world.tys.kind(arr_ty) == K::Array {
                        let elem_ty = self.world.tys.inner(arr_ty);
                        self.set_res(expr, Res::MacroIndex(arr_def, idx_local));
                        return Ok(elem_ty);
                    }
                }
            }
        }
        unsupported("macro call", expr)
    }

    fn check_async_block(&mut self, expr: u32, expect: Expect) -> R<Ty> {
        self.check_async_body(expr, expect, None, None)
    }

    fn check_async_body(&mut self, expr: u32, expect: Expect, params: Option<u32>, annotated: Option<Ty>) -> R<Ty> {
        let is_move = params.is_none() && self.src.kind(expr) == N::ExprAsync && self.src.has_token(expr, T::KwMove, 3);
        let Some(block) = self.src.children(expr).into_iter().find(|c| self.src.kind(*c) == N::Block) else {
            return unsupported("async block without body", expr);
        };
        let mut ret_ty = annotated.unwrap_or_else(|| self.fresh(K::Var));
        if let Expect::Has(exp_ty) = expect {
            let exp_sh = self.shallow(exp_ty);
            let exp_s = self.normalize(exp_sh);
            if let Some(out) = self.future_output_of(exp_s) {
                let snap = self.snapshot();
                if self.unify(ret_ty, out) {
                    ret_ty = self.shallow(ret_ty);
                } else {
                    self.rollback(snap);
                }
            }
        }
        let min_local = self.t.locals.len() as u32;
        let saved_scope = self.scopes.len();
        let saved_ret = self.t.ret;
        let saved_div = self.diverges;
        let saved_loops = std::mem::take(&mut self.loops);
        self.t.ret = ret_ty;
        self.diverges = false;
        self.closure_stack.push(ClosureFrame {
            min_local,
            is_move,
            kind: ClosureKind::Async,
            captures: (params.unwrap_or(min_local)..min_local)
                .map(|local| (local, CaptureMode::ByValue))
                .collect(),
        });
        let body_res = (|| -> R<()> {
            let actual_ret = self.check_block(block, Expect::Has(ret_ty))?;
            self.coerce(block, actual_ret, ret_ty)?;
            Ok(())
        })();
        let frame = self.closure_stack.pop().expect("async block frame");
        self.scopes.truncate(saved_scope);
        self.t.ret = saved_ret;
        self.diverges = saved_div;
        self.loops = saved_loops;
        body_res?;
        for &(local, mode) in &frame.captures {
            if mode == CaptureMode::ByValue {
                let local_ty = self.resolve_vars(self.t.locals[local as usize].ty);
                let is_copy = !local_ty.is_scratch()
                    && !self.world.tys.has_infer(local_ty)
                    && crate::borrowck::is_copy_type(self.world, self.src, local_ty, self.t.def);
                if !is_copy {
                    for outer in self.closure_stack.iter_mut().rev() {
                        if local >= outer.min_local {
                            break;
                        }
                        if outer.kind != ClosureKind::Async {
                            outer.kind = ClosureKind::FnOnce;
                        }
                        if let Some(entry) = outer.captures.iter_mut().find(|(l, _)| *l == local) {
                            entry.1 = CaptureMode::ByValue;
                        }
                    }
                }
            }
        }
        let (_, captures) = self.closure_captures(frame, block);
        let resolved_ret = self.resolve_vars(ret_ty);
        let id = self.world.closures.len() as u32;
        self.world.closures_by_parent.entry(self.t.def).or_default().push(id);
        self.world.closures.push(ClosureInfo {
            parent_def: self.t.def,
            node: expr,
            kind: ClosureKind::Async,
            is_move,
            captures,
            params: Vec::new(),
            ret: resolved_ret,
            body: block,
            param_nodes: Vec::new(),
        });
        self.set_res(expr, Res::Closure(id));
        let pcount = self.world.def_params[self.t.def as usize];
        let p_args: Vec<Ty> = (0..pcount).map(|i| self.world.tys.param(i)).collect();
        Ok(self.world.tys.closure(id, &p_args))
    }

    fn future_output_of(&mut self, fut_s: Ty) -> Option<Ty> {
        thread_local! {
            static FUT_DEPTH: std::cell::Cell<u32> = const { std::cell::Cell::new(0) };
        }
        let d = FUT_DEPTH.with(|c| c.get());
        if d > 32 {
            return None;
        }
        FUT_DEPTH.with(|c| c.set(d + 1));
        let res = self.future_output_of_inner(fut_s);
        FUT_DEPTH.with(|c| c.set(d));
        res
    }

    fn future_output_of_inner(&mut self, fut_s: Ty) -> Option<Ty> {
        let fk = self.world.tys.kind(fut_s);
        if fk == K::Closure {
            let id = self.world.tys.a(fut_s) as usize;
            if id < self.world.closures.len() && self.world.closures[id].kind == ClosureKind::Async {
                let cargs = self.world.tys.args_of(fut_s).to_vec();
                let r = self.world.closures[id].ret;
                return Some(self.world.tys.subst(r, &cargs));
            }
        }
        if fk == K::Adt {
            let adt_def = self.world.tys.a(fut_s);
            let p = self.world.path_small(adt_def);
            if matches!(p.as_str(), "core::future::ready::Ready" | "core::future::pending::Pending")
                && !self.world.tys.args_of(fut_s).is_empty()
            {
                return Some(self.normalize(self.world.tys.arg(fut_s, 0)));
            }
            if p == "core::future::poll_fn::PollFn" && !self.world.tys.args_of(fut_s).is_empty() {
                let f_sh = self.shallow(self.world.tys.arg(fut_s, 0));
                let f_ty = self.normalize(f_sh);
                if let Some(r) = self.world.poll_fn_return(f_ty) {
                    let r_sh = self.shallow(r);
                    let r = self.normalize(r_sh);
                    if self.world.tys.kind(r) == K::Adt
                        && self.world.path_small(self.world.tys.a(r)) == "core::task::poll::Poll"
                        && !self.world.tys.args_of(r).is_empty()
                    {
                        return Some(self.normalize(self.world.tys.arg(r, 0)));
                    }
                }
            }
            if p.ends_with("::Pin") && self.world.tys.args_of(fut_s).len() == 1 {
                let inner = self.normalize(self.world.tys.arg(fut_s, 0));
                let ik = self.world.tys.kind(inner);
                if ik.is_ref() {
                    let target = self.normalize(self.world.tys.inner(inner));
                    if let Some(o) = self.future_output_of(target) {
                        return Some(o);
                    }
                } else if ik == K::Adt && !self.world.tys.args_of(inner).is_empty() {
                    let ip = self.world.path_small(self.world.tys.a(inner));
                    if ip.ends_with("::Box") {
                        let target = self.normalize(self.world.tys.arg(inner, 0));
                        if let Some(o) = self.future_output_of(target) {
                            return Some(o);
                        }
                    }
                }
            }
        }
        if fk.is_ref() {
            let target = self.normalize(self.world.tys.inner(fut_s));
            if let Some(o) = self.future_output_of(target) {
                return Some(o);
            }
        }
        let fut_def = self
            .world
            .lang_def("future_trait")
            .or_else(|| self.world.path_def("core::future::future::Future"))
            .or_else(|| self.world.path_def("core::future::Future"));
        if let Some(fd) = fut_def {
            if let Some(fh) = self.world.def_hash.get(&fd).copied()
                && let Some(out) = self.world.normalize(fh, fut_s, "Output")
            {
                return Some(self.normalize(out));
            }
            if matches!(fk, K::Param | K::Alias) {
                let out_sym = self.sym("Output");
                let mut scope = self.t.def;
                while scope != NONE {
                    if let Some(list) = self.world.proj_bounds.get(&scope) {
                        for &(pty, td, asym, eq_ty) in list {
                            if pty == fut_s && td == fd && asym == out_sym {
                                return Some(self.normalize(eq_ty));
                            }
                        }
                    }
                    let next = self.world.def_parent[scope as usize];
                    if next == scope {
                        break;
                    }
                    scope = next;
                }
                if let Some(adef) = self.world.trait_assoc_ty(fd, "Output") {
                    return Some(self.world.tys.intern(K::Alias, adef, 0, &[fut_s]));
                }
            }
        }
        let into_fut_def = self
            .world
            .lang_def("into_future")
            .or_else(|| self.world.path_def("core::future::into_future::IntoFuture"))
            .or_else(|| self.world.path_def("core::future::IntoFuture"));
        if let Some(ifd) = into_fut_def
            && let Some(ifh) = self.world.def_hash.get(&ifd).copied()
            && let Some(out) = self.world.normalize(ifh, fut_s, "Output")
        {
            return Some(self.normalize(out));
        }
        None
    }

    fn check_await(&mut self, expr: u32) -> R<Ty> {
        let Some(&inner) = self.src.children(expr).first() else {
            return unsupported("await without operand", expr);
        };
        let fut_ty = self.check_expr(inner, Expect::None)?;
        let fut_sh = self.shallow(fut_ty);
        let fut_s = self.normalize(fut_sh);
        let Some(out_ty) = self.future_output_of(fut_s) else {
            return unsupported("await on non-Future type", expr);
        };
        if self.world.tys.kind(fut_s) == K::Adt
            && self.world.kind(self.world.tys.a(fut_s)) != DefKind::Opaque
            && let Some(trait_def) = self
                .world
                .lang_def("into_future")
                .or_else(|| self.world.path_def("core::future::into_future::IntoFuture"))
            && let Some(hash) = self.world.def_hash.get(&trait_def).copied()
            && let Some(converted) = self.world.normalize(hash, fut_s, "IntoFuture")
        {
            let converted = self.normalize(converted);
            if converted != fut_s {
                let args = self.world.tys.tuple(&[converted]);
                self.set_args(expr, args);
            }
        }
        self.set_res(expr, Res::Await);
        Ok(out_ty)
    }

    fn split_label(&mut self, children: &[u32]) -> (u32, Vec<u32>) {
        if let Some(first) = children.first()
            && self.src.kind(*first) == N::Label
        {
            let text = self.src.text(self.src.lo(*first)).to_string();
            let sym = self.world.syms.intern(&text);
            return (sym, children[1..].to_vec());
        }
        (NONE, children.to_vec())
    }

    fn find_loop(&mut self, label: u32, expr: u32) -> R<usize> {
        if label == NONE {
            return self
                .loops
                .iter()
                .rposition(|cx| !cx.is_block)
                .ok_or(Error::Type("break outside a loop".to_string(), expr));
        }
        let _ = self.src.children(expr);
        self.loops
            .iter()
            .rposition(|cx| cx.label == label)
            .ok_or(Error::Type("undeclared label".to_string(), expr))
    }

    fn op_text(&self, expr: u32, lhs: u32) -> String {
        let children = self.src.children(expr);
        let rhs = children
            .iter()
            .copied()
            .find(|child| *child != lhs && self.src.lo(*child) >= self.src.hi(lhs))
            .unwrap_or(lhs);
        let mut out = String::new();
        for token in self.src.hi(lhs)..self.src.lo(rhs) {
            out.push_str(self.src.text(token));
        }
        out
    }

    pub fn binary_op(&self, expr: u32) -> String {
        let lhs = self.src.children(expr)[0];
        let mut text = self.op_text(expr, lhs);
        if self.src.kind(expr) == N::ExprAssignOp {
            text.pop();
        }
        text
    }

    fn deref_prim_operand(&mut self, node: u32, ty: Ty) -> Ty {
        let mut current = self.normalize(ty);
        let mut derefs = 0u8;
        let mut probe = current;
        let mut probe_derefs = 0u8;
        loop {
            let sh = self.shallow(probe);
            let s = self.normalize(sh);
            if !self.world.tys.kind(s).is_ref() {
                let k = self.kind_of(s);
                if probe_derefs > 0 && (k.is_numeric() || matches!(k, K::Bool | K::Char | K::IntVar | K::FloatVar)) {
                    current = s;
                    derefs = probe_derefs;
                }
                break;
            }
            probe = self.world.tys.inner(s);
            probe_derefs += 1;
        }
        if derefs > 0 {
            self.adj_mut(node).derefs = derefs;
        }
        current
    }

    fn scalar_tuple_comparable(&self, ty: Ty) -> bool {
        const CORE_TUPLE_IMPL_MAX_ARITY: usize = 12;
        let kind = self.world.tys.kind(ty);
        if kind != K::Tuple {
            return kind.is_scalar_prim();
        }
        let fields = self.world.tys.args_of(ty);
        fields.len() <= CORE_TUPLE_IMPL_MAX_ARITY && fields.iter().all(|&field| self.scalar_tuple_comparable(field))
    }

    fn operator_output(&mut self, trait_def: u32, args: &[Ty]) -> R<Ty> {
        let Some(assoc) = self.world.trait_assoc_def(trait_def, "Output") else {
            return unsupported("operator output type", NONE);
        };
        let projection = self.world.tys.intern(K::Alias, assoc, 0, args);
        Ok(self.normalize(projection))
    }

    fn check_binary(&mut self, expr: u32, expect: Expect) -> R<Ty> {
        let children = self.src.children(expr);
        let op = self.binary_op(expr);
        let (lhs, rhs) = (children[0], children[1]);
        self.set_res(expr, Res::Builtin);
        match op.as_str() {
            "&&" | "||" => {
                let l = self.check_expr(lhs, Expect::Has(Tys::BOOL))?;
                self.coerce(lhs, l, Tys::BOOL)?;
                let saved = self.diverges;
                let r = self.check_expr(rhs, Expect::Has(Tys::BOOL))?;
                self.coerce(rhs, r, Tys::BOOL)?;
                self.diverges = saved;
                Ok(Tys::BOOL)
            }
            "==" | "!=" | "<" | ">" | "<=" | ">=" => {
                let l = self.check_expr(lhs, Expect::None)?;
                let l = self.deref_prim_operand(lhs, l);
                let r = self.check_expr(rhs, Expect::Has(l))?;
                if self.kind_of(l).is_ptr() && (self.kind_of(r).is_ref() || (self.kind_of(l) == K::Ptr && self.kind_of(r) == K::PtrMut)) {
                    self.coerce(rhs, r, l)?;
                    return Ok(Tys::BOOL);
                }
                let r = self.deref_prim_operand(rhs, r);
                let (kl, kr) = (self.kind_of(l), self.kind_of(r));
                let prim = |k: K| k.is_numeric() || k == K::Bool || k == K::Char || k.is_infer() || k == K::Ptr || k == K::PtrMut;
                if !prim(kl) || !prim(kr) {
                    if kl == K::Adt
                        && kr == K::Adt
                        && self.world.tys.a(l) == self.world.tys.a(r)
                        && (self.has_unresolved(l) || self.has_unresolved(r))
                    {
                        let snap = self.snapshot();
                        if !self.unify(l, r) {
                            self.rollback(snap);
                        }
                    }
                    if kl == K::Tuple && kr == K::Tuple && self.world.ext.recs.is_empty() {
                        if !self.unify(l, r) {
                            return self.mismatch(expr, l, r);
                        }
                        let tuple = self.zonk(l);
                        if self.scalar_tuple_comparable(tuple) {
                            return Ok(Tys::BOOL);
                        }
                    }
                    if !self.world.ext.recs.is_empty() {
                        if op == "==" || op == "!=" {
                            return self.overloaded_cmp(expr, "eq", "core::cmp::PartialEq", if op == "==" { "eq" } else { "ne" }, l, r);
                        }
                        if matches!(op.as_str(), "<" | "<=" | ">" | ">=") {
                            let m = match op.as_str() {
                                "<" => "lt",
                                "<=" => "le",
                                ">" => "gt",
                                _ => "ge",
                            };
                            return self.overloaded_cmp(expr, "partial_ord", "core::cmp::PartialOrd", m, l, r);
                        }
                    }
                    return unsupported("comparison through PartialEq or PartialOrd", expr);
                }
                if !self.unify(l, r) {
                    return self.mismatch(expr, l, r);
                }
                if kl == K::Var && kr == K::Var {
                    let (lang, path, method) = match op.as_str() {
                        "==" => ("eq", "core::cmp::PartialEq", "eq"),
                        "!=" => ("eq", "core::cmp::PartialEq", "ne"),
                        "<" => ("partial_ord", "core::cmp::PartialOrd", "lt"),
                        "<=" => ("partial_ord", "core::cmp::PartialOrd", "le"),
                        ">" => ("partial_ord", "core::cmp::PartialOrd", "gt"),
                        ">=" => ("partial_ord", "core::cmp::PartialOrd", "ge"),
                        _ => unreachable!(),
                    };
                    self.deferred_cmps.push((expr, lang, path, method, l, r));
                    return Ok(Tys::BOOL);
                }
                Ok(Tys::BOOL)
            }
            "<<" | ">>" => {
                let l = self.check_expr(lhs, expect_int(expect))?;
                let l = self.deref_prim_operand(lhs, l);
                let r = self.check_expr(rhs, Expect::None)?;
                let r = self.deref_prim_operand(rhs, r);
                let (kl, kr) = (self.kind_of(l), self.kind_of(r));
                if !(kl.is_int() || kl == K::IntVar) || !(kr.is_int() || kr == K::IntVar) {
                    let (tp, mname) = if op == "<<" {
                        ("core::ops::bit::Shl", "shl")
                    } else {
                        ("core::ops::bit::Shr", "shr")
                    };
                    if let Some(trait_def) = self
                        .world
                        .path_def(tp)
                        .or_else(|| self.world.path_def(&tp.replace("::bit::", "::")))
                        && let Some(method) = self.world.trait_method(trait_def, mname)
                    {
                        let lz = self.zonk(l);
                        let r_norm = self.normalize(r);
                        if !self.has_unresolved(lz) && self.world.tys.kind(r_norm) == K::IntVar {
                            let _ = self.unify_unique_trait_impl(trait_def, &[lz, r_norm]);
                        }
                        let rz = self.zonk(r);
                        if !self.has_unresolved(lz) && !self.has_unresolved(rz) && self.implemented(trait_def, &[lz, rz], 0)? {
                            let out_ty = self.operator_output(trait_def, &[lz, rz])?;
                            let args = self.world.tys.tuple(&[lz, rz]);
                            self.set_res(expr, Res::Def(method));
                            self.set_args(expr, args);
                            return Ok(out_ty);
                        }
                    }
                    return unsupported("shift through a trait", expr);
                }
                Ok(l)
            }
            "+" | "-" | "*" | "/" | "%" | "&" | "|" | "^" => {
                let l = self.check_expr(lhs, expect_int(expect))?;
                let l = self.deref_prim_operand(lhs, l);
                let r = self.check_expr(rhs, Expect::Has(l))?;
                let r = self.deref_prim_operand(rhs, r);
                let (kl, kr) = (self.kind_of(l), self.kind_of(r));
                let bitwise = matches!(op.as_str(), "&" | "|" | "^");
                let ok = |k: K| k.is_numeric() || k == K::IntVar || k == K::FloatVar || (bitwise && k == K::Bool);
                let infer_integer =
                    (kl == K::Var && (kr.is_int() || kr == K::IntVar)) || (kr == K::Var && (kl.is_int() || kl == K::IntVar));
                if !infer_integer && (!ok(kl) || !ok(kr)) {
                    if kl == K::Adt
                        && kr == K::Adt
                        && self.world.tys.a(l) == self.world.tys.a(r)
                        && (self.has_unresolved(l) || self.has_unresolved(r))
                    {
                        let snap = self.snapshot();
                        if !self.unify(l, r) {
                            self.rollback(snap);
                        }
                    }
                    let trait_info = match op.as_str() {
                        "+" => Some(("core::ops::arith::Add", "add")),
                        "-" => Some(("core::ops::arith::Sub", "sub")),
                        "*" => Some(("core::ops::arith::Mul", "mul")),
                        "/" => Some(("core::ops::arith::Div", "div")),
                        "%" => Some(("core::ops::arith::Rem", "rem")),
                        "&" => Some(("core::ops::bit::BitAnd", "bitand")),
                        "|" => Some(("core::ops::bit::BitOr", "bitor")),
                        "^" => Some(("core::ops::bit::BitXor", "bitxor")),
                        _ => None,
                    };
                    if let Some((tp, mname)) = trait_info
                        && let Some(trait_def) = self
                            .world
                            .path_def(tp)
                            .or_else(|| self.world.path_def(&tp.replace("::arith::", "::").replace("::bit::", "::")))
                        && let Some(method) = self.world.trait_method(trait_def, mname)
                    {
                        let lz = self.zonk(l);
                        let r_norm = self.normalize(r);
                        if !self.has_unresolved(lz) && matches!(self.world.tys.kind(r_norm), K::Var | K::IntVar) {
                            let _ = self.unify_unique_trait_impl(trait_def, &[lz, r_norm]);
                        }
                        let rz = self.zonk(r);
                        if !self.has_unresolved(lz) && !self.has_unresolved(rz) {
                            let mut final_rz = if self.implemented(trait_def, &[lz, rz], 0)? {
                                Some(rz)
                            } else {
                                None
                            };
                            if final_rz.is_none() && self.world.tys.kind(rz).is_ref() {
                                let inner = self.world.tys.inner(rz);
                                if let Some((target, _)) = self.world.deref_target(inner) {
                                    let coerced_rhs = self.world.tys.reference(target, false);
                                    if self.implemented(trait_def, &[lz, coerced_rhs], 0)? {
                                        self.coerce(children[1], r, coerced_rhs)?;
                                        final_rz = Some(coerced_rhs);
                                    }
                                }
                            }
                            if let Some(final_rz) = final_rz {
                                let out_ty = self.operator_output(trait_def, &[lz, final_rz])?;
                                let args = self.world.tys.tuple(&[lz, final_rz]);
                                self.set_res(expr, Res::Def(method));
                                self.set_args(expr, args);
                                return Ok(out_ty);
                            }
                        }
                    }
                    return unsupported("arithmetic through a trait", expr);
                }
                if bitwise && (kl.is_float() || kl == K::FloatVar) {
                    return type_error("bitwise operation on floats", expr);
                }
                if !self.unify(l, r) {
                    return self.mismatch(expr, l, r);
                }
                Ok(l)
            }
            _ => unsupported("binary operator", expr),
        }
    }

    fn autoderef_step(&mut self, ty: Ty) -> Option<(Ty, bool)> {
        if self.world.tys.kind(ty) != K::Param {
            return self.world.deref_target(ty);
        }
        let deref = self.world.lang_def("deref")?;
        if !self.param_bounds(ty).iter().any(|(bound, _)| *bound == deref) {
            return None;
        }
        let assoc = self.world.trait_assoc_ty(deref, "Target")?;
        let alias = self.world.tys.intern(K::Alias, assoc, 0, &[ty]);
        let target = self.normalize(alias);
        (target != alias).then_some((target, true))
    }

    fn unary_deref_target(&mut self, ty: Ty, usage: PlaceUse) -> Option<(Ty, bool)> {
        if self.world.tys.kind(ty) != K::Param {
            return self.world.deref_target(ty);
        }
        let deref = self.world.lang_def("deref")?;
        let required = if usage == PlaceUse::Mutable {
            self.world.lang_def("deref_mut")?
        } else {
            deref
        };
        if !self.param_bounds(ty).iter().any(|(bound, _)| *bound == required) {
            return None;
        }
        let assoc = self.world.trait_assoc_ty(deref, "Target")?;
        let alias = self.world.tys.intern(K::Alias, assoc, 0, &[ty]);
        let target = self.normalize(alias);
        if usage == PlaceUse::Value && !crate::borrowck::is_copy_type(self.world, self.src, target, self.t.def) {
            return None;
        }
        Some((target, true))
    }

    fn check_unary(&mut self, expr: u32, expect: Expect, usage: PlaceUse) -> R<Ty> {
        let inner = self.src.children(expr)[0];
        let op = self.src.tok(self.src.lo(expr));
        match op {
            T::Star => {
                let ty = self.check_expr(inner, Expect::None)?;
                let s = self.normalize(ty);
                let k = self.world.tys.kind(s);
                if k.is_ref() || k.is_ptr() {
                    self.set_res(expr, Res::Builtin);
                    Ok(self.world.tys.inner(s))
                } else {
                    let zonked = self.zonk(s);
                    if let Some((target, overloaded)) = self.unary_deref_target(zonked, usage) {
                        if !overloaded {
                            self.set_res(expr, Res::Builtin);
                            Ok(target)
                        } else if usage != PlaceUse::Value
                            && let Some((method, view)) = self.world.standalone_path_view(zonked)
                        {
                            assert_eq!(view, target);
                            self.set_res(expr, Res::Def(method));
                            Ok(target)
                        } else if let Some(method) = self
                            .world
                            .lang_def("deref")
                            .and_then(|trait_def| self.world.trait_method(trait_def, "deref"))
                        {
                            self.set_res(expr, Res::Def(method));
                            Ok(target)
                        } else {
                            unsupported("overloaded deref", expr)
                        }
                    } else {
                        unsupported("overloaded deref", expr)
                    }
                }
            }
            T::Minus => {
                let ty = self.check_expr(inner, expect_int(expect))?;
                let ty = self.deref_prim_operand(inner, ty);
                let k = self.kind_of(ty);
                if k.is_signed() || k.is_float() || k == K::IntVar || k == K::FloatVar {
                    self.set_res(expr, Res::Builtin);
                    Ok(ty)
                } else if k.is_int() {
                    type_error("cannot negate an unsigned integer", expr)
                } else {
                    if let Some(trait_def) = self
                        .world
                        .path_def("core::ops::arith::Neg")
                        .or_else(|| self.world.path_def("core::ops::Neg"))
                        && let Some(method) = self.world.trait_method(trait_def, "neg")
                    {
                        let tz = self.zonk(ty);
                        if !self.has_unresolved(tz) && self.implemented(trait_def, &[tz], 0)? {
                            let out_ty = self.operator_output(trait_def, &[tz])?;
                            let args = self.world.tys.tuple(&[tz]);
                            self.set_res(expr, Res::Def(method));
                            self.set_args(expr, args);
                            return Ok(out_ty);
                        }
                    }
                    unsupported("negation through a trait", expr)
                }
            }
            T::Bang => {
                let ty = self.check_expr(inner, expect_int(expect))?;
                let ty = self.deref_prim_operand(inner, ty);
                let k = self.kind_of(ty);
                if k.is_int() || k == K::Bool || k == K::IntVar {
                    self.set_res(expr, Res::Builtin);
                    Ok(ty)
                } else {
                    if let Some(trait_def) = self
                        .world
                        .path_def("core::ops::bit::Not")
                        .or_else(|| self.world.path_def("core::ops::Not"))
                        && let Some(method) = self.world.trait_method(trait_def, "not")
                    {
                        let tz = self.zonk(ty);
                        if !self.has_unresolved(tz) && self.implemented(trait_def, &[tz], 0)? {
                            let out_ty = self.operator_output(trait_def, &[tz])?;
                            let args = self.world.tys.tuple(&[tz]);
                            self.set_res(expr, Res::Def(method));
                            self.set_args(expr, args);
                            return Ok(out_ty);
                        }
                    }
                    unsupported("not through a trait", expr)
                }
            }
            _ => unsupported("unary operator", expr),
        }
    }

    fn try_check_batch_array(&mut self, expr: u32, elems: &[u32], expect: Expect) -> Option<Ty> {
        if elems.len() < BATCH_ARRAY_ELEMS_MIN {
            return None;
        }
        let e = expect.ty();
        let mut hinted = None;
        let mut expected_inner = Ty::NONE;
        if !e.is_none() && matches!(self.kind_of(e), K::Array | K::ArrayConst | K::Slice) {
            let s = self.shallow(e);
            let inner = self.shallow(self.world.tys.inner(s));
            let ik = self.world.tys.kind(inner);
            if is_batch_array_prim(ik) {
                hinted = Some(ik);
            } else if ik.is_infer() {
                expected_inner = inner;
            } else {
                return None;
            }
        }
        if let Some(k) = hinted {
            let raw = try_pack_batch_array(&self.src, elems, k)?;
            self.t.batch_arrays.insert(expr, raw);
            return Some(self.world.tys.array(Tys::prim(k), elems.len() as u32));
        }
        let mut found_suffix: Option<K> = None;
        let mut all_int = true;
        let mut all_float = true;
        for &el in elems {
            let lit = match self.src.kind(el) {
                N::ExprLit => el,
                N::ExprUnary => {
                    if self.src.tok(self.src.lo(el)) != T::Minus {
                        return None;
                    }
                    let ch = self.src.children(el);
                    if ch.len() != 1 || self.src.kind(ch[0]) != N::ExprLit {
                        return None;
                    }
                    ch[0]
                }
                _ => return None,
            };
            let token = self.src.lo(lit);
            let text = self.src.text(token);
            match self.src.tok(token) {
                T::Byte => {
                    all_float = false;
                    if found_suffix.is_some_and(|s| s != K::U8) {
                        return None;
                    }
                    found_suffix = Some(K::U8);
                }
                T::Int => {
                    if let Some(suf) = int_suffix(text) {
                        if !is_batch_array_prim(suf) {
                            return None;
                        }
                        if suf.is_float() {
                            all_int = false;
                        } else {
                            all_float = false;
                        }
                        if found_suffix.is_some_and(|s| s != suf) {
                            return None;
                        }
                        found_suffix = Some(suf);
                    } else {
                        all_float = false;
                    }
                }
                T::Float => {
                    all_int = false;
                    if let Some(suf) = float_suffix(text) {
                        if found_suffix.is_some_and(|s| s != suf) {
                            return None;
                        }
                        found_suffix = Some(suf);
                    }
                }
                _ => return None,
            }
        }
        if let Some(k) = found_suffix {
            let raw = try_pack_batch_array(&self.src, elems, k)?;
            if !expected_inner.is_none() && !self.unify(expected_inner, Tys::prim(k)) {
                return None;
            }
            self.t.batch_arrays.insert(expr, raw);
            return Some(self.world.tys.array(Tys::prim(k), elems.len() as u32));
        }
        let var_kind = if all_int {
            K::IntVar
        } else if all_float {
            K::FloatVar
        } else {
            return None;
        };
        let elem_ty = self.fresh(var_kind);
        if !expected_inner.is_none() && !self.unify(expected_inner, elem_ty) {
            return None;
        }
        self.pending_batch_arrays.push(expr);
        Some(self.world.tys.array(elem_ty, elems.len() as u32))
    }

    fn check_lit(&mut self, expr: u32, expect: Expect) -> R<Ty> {
        let token = self.src.lo(expr);
        let text = self.src.text(token);
        match self.src.tok(token) {
            T::Int => {
                if let Some(kind) = int_suffix(text) {
                    if kind.is_float() {
                        return Ok(Tys::prim(kind));
                    }
                    return Ok(Tys::prim(kind));
                }
                let hint = match expect {
                    Expect::Has(e) | Expect::Cast(e) => {
                        let s = self.shallow(e);
                        let k = self.world.tys.kind(s);
                        if k.is_int() || k == K::IntVar || (k == K::Char && false) {
                            s
                        } else {
                            Ty::NONE
                        }
                    }
                    Expect::None => Ty::NONE,
                };
                if !hint.is_none() {
                    return Ok(hint);
                }
                if let Expect::Has(e) | Expect::Cast(e) = expect {
                    let s = self.shallow(e);
                    let k = self.world.tys.kind(s);
                    if k.is_float() || k == K::FloatVar {
                        return Ok(self.fresh(K::IntVar));
                    }
                }
                Ok(self.fresh(K::IntVar))
            }
            T::Float => {
                if text.ends_with("f32") {
                    return Ok(Tys::prim(K::F32));
                }
                if text.ends_with("f64") {
                    return Ok(Tys::F64);
                }
                if let Expect::Has(e) | Expect::Cast(e) = expect {
                    let s = self.shallow(e);
                    let k = self.world.tys.kind(s);
                    if k.is_float() || k == K::FloatVar {
                        return Ok(s);
                    }
                }
                Ok(self.fresh(K::FloatVar))
            }
            T::KwTrue | T::KwFalse => Ok(Tys::BOOL),
            T::Char => Ok(Tys::CHAR),
            T::Byte => Ok(Tys::U8),
            T::Str | T::RawStr => Ok(self.world.tys.reference(Tys::STR, false)),
            T::ByteStr | T::RawByteStr => {
                let bytes = crate::lower::unescape_bytes(text).ok_or(Error::Unsupported("byte string escape", expr))?;
                let array = self.world.tys.array(Tys::U8, bytes.len() as u32);
                Ok(self.world.tys.reference(array, false))
            }
            T::CStr | T::RawCStr => {
                let _ = crate::lower::unescape_bytes(text).ok_or(Error::Unsupported("c-string escape", expr))?;
                let cstr_def = self
                    .world
                    .path_def("core::ffi::c_str::CStr")
                    .or_else(|| self.world.path_def("core::ffi::CStr"))
                    .or_else(|| self.world.path_def("std::ffi::CStr"))
                    .ok_or(Error::Unsupported("CStr type", expr))?;
                let cstr = self.world.tys.adt(cstr_def, &[]);
                Ok(self.world.tys.reference(cstr, false))
            }
            _ => unsupported("literal kind", expr),
        }
    }

    fn eval_const_def_ext(&mut self, def: u32, depth: u32, budget: &mut u32) -> Option<crate::world::ConstVal> {
        if depth > 96 || *budget == 0 {
            return None;
        }
        if let Some(val) = self.world.const_values.get(&def) {
            return Some(val.clone());
        }
        if self.is_ext(def) {
            if let Some(v) = self.world.ext_const_val(def) {
                return Some(v);
            }
            return crate::collect::eval_ext_std_const(self.world, def);
        }
        let file = *self.items.def_file.get(&def)?;
        let item_node = self.world.def_node[def as usize];
        let mut cursor = self.world.def_parent[def as usize];
        let mut self_ty = Ty::NONE;
        while cursor != NONE {
            if self.world.kind(cursor) == DefKind::Impl
                && let Some(&sty) = self.world.impl_self.get(&cursor)
                && self_ty.is_none()
            {
                self_ty = sty;
            }
            if matches!(self.world.kind(cursor), DefKind::Mod | DefKind::Crate) {
                break;
            }
            cursor = self.world.def_parent[cursor as usize];
        }
        let module = if cursor == NONE { 0 } else { cursor };
        let src = self.items.files[file as usize].src();
        let expr_node = src
            .children(item_node)
            .into_iter()
            .find(|&c| src.kind(c).category() == Category::Expr)?;
        let mut env = Vec::new();
        let mut val = self.eval_const_expr_ext(file, module, self_ty, expr_node, &mut env, depth + 1, budget)?;
        let item_ty = self.world.def_ty[def as usize];
        if !item_ty.is_none()
            && self.world.tys.kind(item_ty) == K::Array
            && self.world.tys.inner(item_ty) == Tys::U8
            && let crate::world::ConstVal::Array(ref mut elems) = val
        {
            let target_len = self.world.tys.b(item_ty) as usize;
            if elems.len() > target_len {
                elems.truncate(target_len);
            }
        }
        std::sync::Arc::make_mut(&mut self.world.const_values).insert(def, val.clone());
        Some(val)
    }

    fn eval_const_fn_ext(
        &mut self,
        def: u32,
        args: Vec<crate::world::ConstVal>,
        depth: u32,
        budget: &mut u32,
    ) -> Option<crate::world::ConstVal> {
        if depth > 96 || *budget == 0 {
            return None;
        }
        let file = *self.items.def_file.get(&def)?;
        let fn_node = self.world.def_node[def as usize];
        let mut cursor = self.world.def_parent[def as usize];
        let mut self_ty = Ty::NONE;
        while cursor != NONE {
            if self.world.kind(cursor) == DefKind::Impl
                && let Some(&sty) = self.world.impl_self.get(&cursor)
                && self_ty.is_none()
            {
                self_ty = sty;
            }
            if matches!(self.world.kind(cursor), DefKind::Mod | DefKind::Crate) {
                break;
            }
            cursor = self.world.def_parent[cursor as usize];
        }
        let module = if cursor == NONE { 0 } else { cursor };
        let src = self.items.files[file as usize].src();
        if self.items.const_fn_items.get(&(file, fn_node)) == Some(&def)
            && src.kind(fn_node) == N::ItemFn
            && src.tok(src.after_attrs(fn_node)) == T::KwConst
            && let Some(value) = crate::collect::eval_const_fn(self.world, self.items, def, args.clone(), depth, budget)
        {
            return Some(value);
        }
        let mut param_names: Vec<String> = Vec::new();
        let mut const_param_names: Vec<String> = Vec::new();
        let mut param_array_lens: Vec<Option<String>> = Vec::new();
        let mut body = NONE;
        for child in src.children(fn_node) {
            match src.kind(child) {
                N::Generics => {
                    for gp in src.children(child) {
                        if src.kind(gp) == N::ConstParam
                            && let Some(tok) = src.keyword_ident(gp, T::KwConst)
                        {
                            const_param_names.push(src.ident(tok).to_string());
                        }
                    }
                }
                N::SelfParam => {
                    param_names.push("self".to_string());
                    param_array_lens.push(None);
                }
                N::Param => {
                    let pchildren = src.children(child);
                    let pat = *pchildren.first()?;
                    if src.kind(pat) == N::PatIdent {
                        let mut tok = src.lo(pat);
                        while tok < src.hi(pat) && matches!(src.tok(tok), T::KwMut | T::KwRef) {
                            tok += 1;
                        }
                        param_names.push(src.ident(tok).to_string());
                    } else if src.kind(pat) == N::PatWild {
                        param_names.push("_".to_string());
                    } else {
                        return None;
                    }
                    let mut len_name = None;
                    if let Some(&ty_n) = pchildren.get(1)
                        && src.kind(ty_n) == N::TyArray
                        && let Some(&len_n) = src.children(ty_n).get(1)
                        && src.kind(len_n) == N::ExprPath
                        && let Some(&p) = src.children(len_n).first()
                    {
                        let segs = segments(&src, p);
                        if segs.len() == 1 {
                            len_name = Some(seg_name(&src, segs[0]).to_string());
                        }
                    }
                    param_array_lens.push(len_name);
                }
                N::Block | N::ExprBlock => body = child,
                _ => {}
            }
        }
        if body == NONE || param_names.len() != args.len() {
            return None;
        }
        let fn_sig = self.world.def_ty[def as usize];
        let sig_params: Vec<Ty> = if !fn_sig.is_none() && self.world.tys.kind(fn_sig) == K::FnPtr {
            let parts = self.world.tys.args_of(fn_sig);
            if parts.len() > 1 {
                parts[..parts.len() - 1].to_vec()
            } else {
                Vec::new()
            }
        } else {
            Vec::new()
        };
        let mut env: Vec<(String, crate::world::ConstVal)> = Vec::new();
        for (i, (name, mut arg)) in param_names.into_iter().zip(args).enumerate() {
            if let Some(Some(len_nm)) = param_array_lens.get(i)
                && let crate::world::ConstVal::Array(ref elems) = arg
            {
                env.push((len_nm.clone(), crate::world::ConstVal::Int(elems.len() as u128)));
                if const_param_names.len() == 2 && &const_param_names[1] == len_nm {
                    env.push((const_param_names[0].clone(), crate::world::ConstVal::Int((elems.len() / 2) as u128)));
                }
            }
            if let Some(&pty) = sig_params.get(i) {
                arg = self.mask_const_val_to_ty(arg, pty);
            }
            env.push((name, arg));
        }
        self.eval_const_expr_ext(file, module, self_ty, body, &mut env, depth + 1, budget)
    }

    fn mask_const_val_to_ty(&self, val: crate::world::ConstVal, ty: Ty) -> crate::world::ConstVal {
        let mut ty = ty;
        while self.world.tys.kind(ty).is_ref() {
            ty = self.world.tys.inner(ty);
        }
        match (self.world.tys.kind(ty), val) {
            (K::U8, crate::world::ConstVal::Int(n)) => crate::world::ConstVal::Int((n as u8) as u128),
            (K::U16, crate::world::ConstVal::Int(n)) => crate::world::ConstVal::Int((n as u16) as u128),
            (K::U32, crate::world::ConstVal::Int(n)) => crate::world::ConstVal::Int((n as u32) as u128),
            (K::U64 | K::Usize, crate::world::ConstVal::Int(n)) => crate::world::ConstVal::Int((n as u64) as u128),
            (K::I8, crate::world::ConstVal::Int(n)) => crate::world::ConstVal::Int((n as i8) as i128 as u128),
            (K::I16, crate::world::ConstVal::Int(n)) => crate::world::ConstVal::Int((n as i16) as i128 as u128),
            (K::I32, crate::world::ConstVal::Int(n)) => crate::world::ConstVal::Int((n as i32) as i128 as u128),
            (K::I64 | K::Isize, crate::world::ConstVal::Int(n)) => crate::world::ConstVal::Int((n as i64) as i128 as u128),
            (K::Array | K::ArrayConst | K::Slice, crate::world::ConstVal::Array(elems)) => {
                let inner = self.world.tys.inner(ty);
                crate::world::ConstVal::Array(elems.into_iter().map(|e| self.mask_const_val_to_ty(e, inner)).collect())
            }
            (_, other) => other,
        }
    }

    fn const_val_to_u128_in(world: &World, val: &crate::world::ConstVal) -> Option<u128> {
        match val {
            crate::world::ConstVal::Int(n) => Some(*n),
            crate::world::ConstVal::Bool(b) => Some(u128::from(*b)),
            crate::world::ConstVal::Char(c) => Some(*c as u128),
            crate::world::ConstVal::Struct(def, fields) if fields.is_empty() && world.kind(*def) == DefKind::Variant => {
                Some(world.def_discr[*def as usize])
            }
            _ => None,
        }
    }

    fn const_val_to_u128(val: &crate::world::ConstVal) -> Option<u128> {
        match val {
            crate::world::ConstVal::Int(n) => Some(*n),
            crate::world::ConstVal::Bool(b) => Some(u128::from(*b)),
            crate::world::ConstVal::Char(c) => Some(*c as u128),
            _ => None,
        }
    }

    fn const_cast_val(world: &World, val: crate::world::ConstVal, ty_name: &str) -> Option<crate::world::ConstVal> {
        let n = Self::const_val_to_u128_in(world, &val)?;
        let out = match ty_name {
            "u8" => (n as u8) as u128,
            "u16" => (n as u16) as u128,
            "u32" => (n as u32) as u128,
            "u64" => (n as u64) as u128,
            "usize" => (n as usize) as u128,
            "u128" => n,
            "i8" => (n as i8) as i128 as u128,
            "i16" => (n as i16) as i128 as u128,
            "i32" => (n as i32) as i128 as u128,
            "i64" => (n as i64) as i128 as u128,
            "isize" => (n as isize) as i128 as u128,
            "i128" => n,
            "char" => return Some(crate::world::ConstVal::Char(n as u32)),
            _ => return None,
        };
        Some(crate::world::ConstVal::Int(out))
    }

    fn resolve_const_type_def(&mut self, file: u32, module: u32, self_ty: Ty, path_segs: &[u32]) -> Option<Ty> {
        let src = self.items.files[file as usize].src();
        if path_segs.len() == 1 {
            let text = seg_name(&src, path_segs[0]);
            if text == "Self" && !self_ty.is_none() {
                return Some(self_ty);
            }
            if file == self.t.file
                && self.t.body != NONE
                && (self.src.first(self.t.body)..=self.t.body).contains(&path_segs[0])
                && let Some(sym) = self.world.syms.get(text)
            {
                if let Some(&(_, ty)) = self.local_types.iter().rev().find(|&&(name, _)| name == sym) {
                    return Some(ty);
                }
                if let Some(def) = self.lookup_local_use(sym, true)
                    && self.world.kind(def) == DefKind::TyAlias
                    && self.world.def_params[def as usize] == 0
                {
                    let ty = self.world.ext_def_ty(def);
                    return (!ty.is_none()).then_some(ty);
                }
            }
            if let Some(k) = K::from_prim_name(text) {
                return Some(Tys::prim(k));
            }
        }
        if path_segs.len() == 2
            && matches!(seg_name(&src, path_segs[0]), "core" | "std")
            && let Some(k) = K::from_prim_name(seg_name(&src, path_segs[1]))
        {
            return Some(Tys::prim(k));
        }
        match crate::collect::resolve_module_path(self.world, self.items, module, &src, path_segs, 1) {
            Some(PathRes::Def(d)) if matches!(self.world.kind(d), DefKind::Struct | DefKind::Enum | DefKind::Union) => {
                Some(self.world.tys.adt(d, &[]))
            }
            Some(PathRes::Def(d)) if self.world.kind(d) == DefKind::TyAlias => {
                let t = self.world.def_ty[d as usize];
                if t.is_none() { None } else { Some(t) }
            }
            Some(PathRes::Prim(k)) => Some(Tys::prim(k)),
            Some(PathRes::SelfTy) if !self_ty.is_none() => Some(self_ty),
            _ => None,
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn eval_const_expr_ext(
        &mut self,
        file: u32,
        module: u32,
        self_ty: Ty,
        node: u32,
        env: &mut Vec<(String, crate::world::ConstVal)>,
        depth: u32,
        budget: &mut u32,
    ) -> Option<crate::world::ConstVal> {
        if depth > 128 || *budget == 0 {
            return None;
        }
        *budget -= 1;
        let src = self.items.files[file as usize].src();
        let kind = src.kind(node);
        if env.is_empty()
            && matches!(kind, N::ExprLit)
            && let Some(v) = crate::collect::eval_const(self.world, self.items, file, module, node, depth)
        {
            return Some(v);
        }
        match kind {
            N::ExprParen => {
                let inner = *src.children(node).first()?;
                self.eval_const_expr_ext(file, module, self_ty, inner, env, depth + 1, budget)
            }
            N::ExprLit => crate::collect::eval_const(self.world, self.items, file, module, node, depth),
            N::ExprPath => {
                let Some(&path) = src.children(node).first() else {
                    let name = src.ident(src.lo(node));
                    return env.iter().rev().find(|(k, _)| k == name).map(|(_, v)| v.clone());
                };
                let segs = segments(&src, path);
                if segs.is_empty() {
                    return None;
                }
                if segs.len() == 1 {
                    let name = seg_name(&src, segs[0]);
                    if let Some((_, val)) = env.iter().rev().find(|(k, _)| k == name) {
                        return Some(val.clone());
                    }
                    if let Some(PathRes::Def(def)) = crate::collect::resolve_module_path(self.world, self.items, module, &src, &segs, 0) {
                        if matches!(self.world.kind(def), DefKind::Const | DefKind::AssocConst) {
                            return self.eval_const_def_ext(def, depth + 1, budget);
                        }
                        if self.world.kind(def) == DefKind::Fn {
                            return Some(crate::world::ConstVal::Struct(def, Vec::new()));
                        }
                    }
                }
                if file == self.t.file
                    && (self.t.base..=self.t.body).contains(&node)
                    && src.tok(src.lo(path)) != T::Colon
                    && let Some((&first, tail)) = segs.split_first()
                    && let Some(sym) = self.world.syms.get(seg_name(&src, first))
                    && let Some(root) = self.lookup_local_use(sym, !tail.is_empty())
                    && let Some(def) = tail.iter().enumerate().try_fold(root, |parent, (index, &segment)| {
                        let name = self.sym(seg_name(&src, segment));
                        crate::collect::member(self.world, self.items, parent, name, index + 1 != tail.len(), 0)
                    })
                {
                    match self.world.kind(def) {
                        DefKind::Const | DefKind::AssocConst => return self.eval_const_def_ext(def, depth + 1, budget),
                        DefKind::Variant if self.world.def_fields[def as usize].is_empty() => {
                            return Some(crate::world::ConstVal::Struct(def, Vec::new()));
                        }
                        _ => {}
                    }
                }
                if segs.len() >= 2 {
                    let last = seg_name(&src, *segs.last()?);
                    let prefix = &segs[..segs.len() - 1];
                    if let Some(pty) = self.resolve_const_type_def(file, module, self_ty, prefix) {
                        let pk = self.world.tys.kind(pty);
                        if let Some((_, val)) = crate::collect::prim_assoc_const(pk, last) {
                            return Some(val);
                        }
                        if pk == K::Adt {
                            let adt = self.world.tys.a(pty);
                            if let Some(sym) = self.world.syms.get(last) {
                                for &imp in &*self.world.inherent_owned(adt) {
                                    if let Some(&item) = self.world.impl_items.get(&(imp, sym))
                                        && self.world.kind(item) == DefKind::AssocConst
                                    {
                                        return self.eval_const_def_ext(item, depth + 1, budget);
                                    }
                                }
                                for (&imp, &imp_self) in self.world.impl_self.iter() {
                                    if imp_self == pty
                                        && let Some(&item) = self.world.impl_items.get(&(imp, sym))
                                        && self.world.kind(item) == DefKind::AssocConst
                                    {
                                        return self.eval_const_def_ext(item, depth + 1, budget);
                                    }
                                }
                            }
                        }
                    }
                }
                if let Some(PathRes::Def(def)) = crate::collect::resolve_module_path(self.world, self.items, module, &src, &segs, 0) {
                    if matches!(self.world.kind(def), DefKind::Const | DefKind::AssocConst) {
                        return self.eval_const_def_ext(def, depth + 1, budget);
                    }
                    if matches!(self.world.kind(def), DefKind::Fn | DefKind::AssocFn) {
                        return Some(crate::world::ConstVal::Struct(def, Vec::new()));
                    }
                }
                crate::collect::eval_const(self.world, self.items, file, module, node, depth)
            }
            N::ExprRef => {
                let inner = *src.children(node).first()?;
                let val = self.eval_const_expr_ext(file, module, self_ty, inner, env, depth + 1, budget)?;
                if matches!(val, crate::world::ConstVal::Array(_)) {
                    Some(crate::world::ConstVal::Ref(Box::new(val)))
                } else {
                    Some(val)
                }
            }
            N::ExprMac => Some(crate::world::ConstVal::Tuple(Vec::new())),
            N::ExprUnary => {
                let op = src.tok(src.lo(node));
                let inner = *src.children(node).first()?;
                let val = self.eval_const_expr_ext(file, module, self_ty, inner, env, depth + 1, budget)?;
                match op {
                    T::Minus => Some(crate::world::ConstVal::Int(0u128.wrapping_sub(Self::const_val_to_u128(&val)?))),
                    T::Bang => match val {
                        crate::world::ConstVal::Bool(b) => Some(crate::world::ConstVal::Bool(!b)),
                        crate::world::ConstVal::Int(n) => Some(crate::world::ConstVal::Int(!n)),
                        _ => None,
                    },
                    T::Star => match val {
                        crate::world::ConstVal::Ref(r) => Some(*r),
                        other => Some(other),
                    },
                    _ => None,
                }
            }
            N::ExprBinary => {
                let children = src.children(node);
                let (&lhs_n, &rhs_n) = (children.first()?, children.get(1)?);
                let mut op_str = String::new();
                for tok in src.hi(lhs_n)..src.lo(rhs_n) {
                    op_str.push_str(src.text(tok));
                }
                let lhs = self.eval_const_expr_ext(file, module, self_ty, lhs_n, env, depth + 1, budget)?;
                if op_str == "&&" {
                    let crate::world::ConstVal::Bool(lb) = lhs else { return None };
                    if !lb {
                        return Some(crate::world::ConstVal::Bool(false));
                    }
                    return self.eval_const_expr_ext(file, module, self_ty, rhs_n, env, depth + 1, budget);
                }
                if op_str == "||" {
                    let crate::world::ConstVal::Bool(lb) = lhs else { return None };
                    if lb {
                        return Some(crate::world::ConstVal::Bool(true));
                    }
                    return self.eval_const_expr_ext(file, module, self_ty, rhs_n, env, depth + 1, budget);
                }
                let rhs = self.eval_const_expr_ext(file, module, self_ty, rhs_n, env, depth + 1, budget)?;
                let l = Self::const_val_to_u128(&lhs)?;
                let r = Self::const_val_to_u128(&rhs)?;
                match op_str.as_str() {
                    "+" => Some(crate::world::ConstVal::Int(l.wrapping_add(r))),
                    "-" => Some(crate::world::ConstVal::Int(l.wrapping_sub(r))),
                    "*" => Some(crate::world::ConstVal::Int(l.wrapping_mul(r))),
                    "/" if r != 0 => Some(crate::world::ConstVal::Int(l / r)),
                    "%" if r != 0 => Some(crate::world::ConstVal::Int(l % r)),
                    "<<" => Some(crate::world::ConstVal::Int(l.wrapping_shl(r as u32))),
                    ">>" => Some(crate::world::ConstVal::Int(l.wrapping_shr(r as u32))),
                    "&" => Some(crate::world::ConstVal::Int(l & r)),
                    "|" => Some(crate::world::ConstVal::Int(l | r)),
                    "^" => Some(crate::world::ConstVal::Int(l ^ r)),
                    "==" => Some(crate::world::ConstVal::Bool(l == r)),
                    "!=" => Some(crate::world::ConstVal::Bool(l != r)),
                    "<" => Some(crate::world::ConstVal::Bool((l as i128) < (r as i128))),
                    "<=" => Some(crate::world::ConstVal::Bool((l as i128) <= (r as i128))),
                    ">" => Some(crate::world::ConstVal::Bool((l as i128) > (r as i128))),
                    ">=" => Some(crate::world::ConstVal::Bool((l as i128) >= (r as i128))),
                    _ => None,
                }
            }
            N::ExprCast => {
                let children = src.children(node);
                let (&val_n, &ty_node) = (children.first()?, children.get(1)?);
                let val = self.eval_const_expr_ext(file, module, self_ty, val_n, env, depth + 1, budget)?;
                let ty_text = src.text(src.lo(ty_node));
                if let Some(c) = Self::const_cast_val(self.world, val.clone(), ty_text) {
                    return Some(c);
                }
                if src.kind(ty_node) == N::TyPath
                    && let Some(&p) = src.children(ty_node).first()
                {
                    let segs = segments(&src, p);
                    if let Some(&last) = segs.last() {
                        return Self::const_cast_val(self.world, val, seg_name(&src, last));
                    }
                }
                None
            }
            N::ExprField => {
                let children = src.children(node);
                let &base_n = children.first()?;
                let mut base = self.eval_const_expr_ext(file, module, self_ty, base_n, env, depth + 1, budget)?;
                while let crate::world::ConstVal::Ref(inner) = base {
                    base = *inner;
                }
                let field_tok = src.hi(node) - 1;
                let field_text = src.text(field_tok);
                match base {
                    crate::world::ConstVal::Struct(def, fields) => {
                        if let Ok(idx) = field_text.parse::<usize>() {
                            return fields.get(idx).cloned();
                        }
                        let sym = self.world.syms.get(field_text)?;
                        let idx = self.world.def_fields[def as usize].iter().position(|f| f.name == sym)?;
                        fields.get(idx).cloned()
                    }
                    crate::world::ConstVal::Tuple(elems) => {
                        let idx = field_text.parse::<usize>().ok()?;
                        elems.get(idx).cloned()
                    }
                    _ => None,
                }
            }
            N::ExprTuple => {
                let mut elems = Vec::new();
                for c in src.children(node) {
                    elems.push(self.eval_const_expr_ext(file, module, self_ty, c, env, depth + 1, budget)?);
                }
                Some(crate::world::ConstVal::Tuple(elems))
            }
            N::ExprRepeat => {
                let children = src.children(node);
                if children.len() != 2 {
                    return None;
                }
                let val = self.eval_const_expr_ext(file, module, self_ty, children[0], env, depth + 1, budget)?;
                let cnt_v = self.eval_const_expr_ext(file, module, self_ty, children[1], env, depth + 1, budget)?;
                let count = Self::const_val_to_u128_in(self.world, &cnt_v)? as usize;
                if count > 65536 {
                    return None;
                }
                Some(crate::world::ConstVal::Array(vec![val; count]))
            }
            N::ExprArray => {
                let children = src.children(node);
                if children.len() == 2 && src.tok(src.hi(children[0])) == T::Semi {
                    let val = self.eval_const_expr_ext(file, module, self_ty, children[0], env, depth + 1, budget)?;
                    let cnt_v = self.eval_const_expr_ext(file, module, self_ty, children[1], env, depth + 1, budget)?;
                    let count = Self::const_val_to_u128_in(self.world, &cnt_v)? as usize;
                    if count > 4096 {
                        return None;
                    }
                    return Some(crate::world::ConstVal::Array(vec![val; count]));
                }
                let mut elems = Vec::new();
                for c in children {
                    elems.push(self.eval_const_expr_ext(file, module, self_ty, c, env, depth + 1, budget)?);
                }
                Some(crate::world::ConstVal::Array(elems))
            }
            N::ExprIndex => {
                let children = src.children(node);
                let (&base_n, &idx_n) = (children.first()?, children.get(1)?);
                let mut base = self.eval_const_expr_ext(file, module, self_ty, base_n, env, depth + 1, budget)?;
                while let crate::world::ConstVal::Ref(inner) = base {
                    base = *inner;
                }
                let idx_v = self.eval_const_expr_ext(file, module, self_ty, idx_n, env, depth + 1, budget)?;
                let idx = Self::const_val_to_u128(&idx_v)? as usize;
                match base {
                    crate::world::ConstVal::Bytes(b) => b.get(idx).map(|&x| crate::world::ConstVal::Int(x as u128)),
                    crate::world::ConstVal::Str(s) => s.as_bytes().get(idx).map(|&x| crate::world::ConstVal::Int(x as u128)),
                    crate::world::ConstVal::Array(a) => a.get(idx).cloned(),
                    _ => None,
                }
            }
            N::ExprCall => {
                let children = src.children(node);
                let callee = *children.first()?;
                if src.kind(callee) != N::ExprPath {
                    return None;
                }
                let path = *src.children(callee).first()?;
                let segs = segments(&src, path);
                let last_seg = *segs.last()?;
                let last_name = seg_name(&src, last_seg);
                if matches!(last_name, "size_of" | "align_of")
                    && children.len() == 1
                    && let Some(ga) = seg_generic_args(&src, last_seg)
                    && let Some(&targ) = src.children(ga).first()
                {
                    let targ_text = src.text(src.lo(targ));
                    if targ_text == "__m128i" {
                        return Some(crate::world::ConstVal::Int(16));
                    }
                    if targ_text == "__m256i" {
                        return Some(crate::world::ConstVal::Int(32));
                    }
                    let resolved_ty = if src.kind(targ) == N::TyPath
                        && let Some(&tp) = src.children(targ).first()
                    {
                        let tsegs = segments(&src, tp);
                        self.resolve_const_type_def(file, module, self_ty, &tsegs)
                    } else {
                        None
                    }
                    .or_else(|| if file == self.t.file { self.lower_body_ty(targ).ok() } else { None });
                    if let Some(ty) = resolved_ty
                        && !self.world.tys.has_param(ty)
                    {
                        if let Some(&lid) = self.world.layout_of.get(ty)
                            && lid != NONE
                            && self.world.layouts[lid as usize].size == 0
                            && self.world.tys.kind(ty) == K::Adt
                        {
                            let adt = self.world.tys.a(ty);
                            if !self.world.def_fields[adt as usize].is_empty() || !self.world.def_variants[adt as usize].is_empty() {
                                self.world.layout_of[ty] = NONE;
                            }
                        }
                        if let Ok(lid) = crate::layout::layout(self.world, ty) {
                            let lay = &self.world.layouts[lid as usize];
                            let v = if last_name == "size_of" {
                                lay.size as u128
                            } else {
                                lay.align as u128
                            };
                            return Some(crate::world::ConstVal::Int(v));
                        }
                    }
                }
                let mut cargs = Vec::with_capacity(children.len() - 1);
                for &a in &children[1..] {
                    cargs.push(self.eval_const_expr_ext(file, module, self_ty, a, env, depth + 1, budget)?);
                }
                if segs.len() == 1
                    && let Some(PathRes::Def(def)) = crate::collect::resolve_module_path(self.world, self.items, module, &src, &segs, 0)
                {
                    if matches!(self.world.kind(def), DefKind::Fn | DefKind::AssocFn) {
                        return self.eval_const_fn_ext(def, cargs, depth + 1, budget);
                    }
                    if matches!(self.world.kind(def), DefKind::Struct | DefKind::Variant) {
                        return Some(crate::world::ConstVal::Struct(def, cargs));
                    }
                }
                if segs.len() == 1
                    && let Some(sym) = self.world.syms.get(last_name)
                    && let Some(def) = self.lookup_local_use(sym, false)
                {
                    if self.world.kind(def) == DefKind::Fn {
                        return self.eval_const_fn_ext(def, cargs, depth + 1, budget);
                    }
                    if matches!(self.world.kind(def), DefKind::Struct | DefKind::Variant) {
                        return Some(crate::world::ConstVal::Struct(def, cargs));
                    }
                }
                if segs.len() >= 2 {
                    let prefix = &segs[..segs.len() - 1];
                    if let Some(pty) = self.resolve_const_type_def(file, module, self_ty, prefix)
                        && self.world.tys.kind(pty) == K::Adt
                    {
                        let adt = self.world.tys.a(pty);
                        if let Some(sym) = self.world.syms.get(last_name) {
                            if self.world.kind(adt) == DefKind::Enum
                                && let Some(vdef) = self.world.def_variants[adt as usize]
                                    .iter()
                                    .copied()
                                    .find(|&v| self.world.def_name[v as usize] == sym)
                            {
                                return Some(crate::world::ConstVal::Struct(vdef, cargs));
                            }
                            for &imp in &*self.world.inherent_owned(adt) {
                                if let Some(&item) = self.world.impl_items.get(&(imp, sym))
                                    && self.world.kind(item) == DefKind::AssocFn
                                {
                                    return self.eval_const_fn_ext(item, cargs, depth + 1, budget);
                                }
                            }
                        }
                    }
                }
                if let Some(PathRes::Def(def)) = crate::collect::resolve_module_path(self.world, self.items, module, &src, &segs, 0) {
                    if matches!(self.world.kind(def), DefKind::Struct | DefKind::Variant) {
                        return Some(crate::world::ConstVal::Struct(def, cargs));
                    }
                    if matches!(self.world.kind(def), DefKind::Fn | DefKind::AssocFn) {
                        return self.eval_const_fn_ext(def, cargs, depth + 1, budget);
                    }
                }
                None
            }
            N::ExprMethod => {
                let children = src.children(node);
                let &recv_n = children.first()?;
                let recv = self.eval_const_expr_ext(file, module, self_ty, recv_n, env, depth + 1, budget)?;
                let dot_tok = src.hi(recv_n);
                if dot_tok + 1 >= src.hi(node) || src.tok(dot_tok) != T::Dot {
                    return None;
                }
                let mname = src.ident(dot_tok + 1);
                let arg_nodes = &children[1..];
                if arg_nodes.is_empty() {
                    let recv_deref = match &recv {
                        crate::world::ConstVal::Ref(inner) => inner.as_ref(),
                        other => other,
                    };
                    if mname == "len" {
                        return match recv_deref {
                            crate::world::ConstVal::Bytes(b) => Some(crate::world::ConstVal::Int(b.len() as u128)),
                            crate::world::ConstVal::Str(s) => Some(crate::world::ConstVal::Int(s.len() as u128)),
                            crate::world::ConstVal::Array(a) => Some(crate::world::ConstVal::Int(a.len() as u128)),
                            _ => None,
                        };
                    }
                    if mname == "is_empty" {
                        return match recv_deref {
                            crate::world::ConstVal::Bytes(b) => Some(crate::world::ConstVal::Bool(b.is_empty())),
                            crate::world::ConstVal::Str(s) => Some(crate::world::ConstVal::Bool(s.is_empty())),
                            crate::world::ConstVal::Array(a) => Some(crate::world::ConstVal::Bool(a.is_empty())),
                            _ => None,
                        };
                    }
                    if mname == "as_bytes"
                        && let crate::world::ConstVal::Str(s) = recv_deref
                    {
                        return Some(crate::world::ConstVal::Bytes(s.as_bytes().to_vec()));
                    }
                    if mname == "to_bits"
                        && let crate::world::ConstVal::Float(f) = recv_deref
                    {
                        return Some(crate::world::ConstVal::Int(*f as u128));
                    }
                    if matches!(mname, "to_le_bytes" | "to_be_bytes" | "to_ne_bytes")
                        && let crate::world::ConstVal::Int(n) = recv_deref
                    {
                        let width = if src.kind(recv_n) == N::ExprCast
                            && let Some(&tn) = src.children(recv_n).get(1)
                        {
                            match src.text(src.lo(tn)) {
                                "u8" | "i8" => 1usize,
                                "u16" | "i16" => 2usize,
                                "u32" | "i32" => 4usize,
                                "u128" | "i128" => 16usize,
                                _ => 8usize,
                            }
                        } else if src.kind(recv_n) == N::ExprLit {
                            let lt = src.text(src.lo(recv_n));
                            if lt.ends_with("u8") || lt.ends_with("i8") {
                                1
                            } else if lt.ends_with("u16") || lt.ends_with("i16") {
                                2
                            } else if lt.ends_with("u32") || lt.ends_with("i32") {
                                4
                            } else if lt.ends_with("u128") || lt.ends_with("i128") {
                                16
                            } else {
                                8
                            }
                        } else {
                            8usize
                        };
                        let bytes: Vec<u8> = if mname == "to_be_bytes" {
                            match width {
                                1 => (*n as u8).to_be_bytes().to_vec(),
                                2 => (*n as u16).to_be_bytes().to_vec(),
                                4 => (*n as u32).to_be_bytes().to_vec(),
                                16 => n.to_be_bytes().to_vec(),
                                _ => (*n as u64).to_be_bytes().to_vec(),
                            }
                        } else {
                            match width {
                                1 => (*n as u8).to_le_bytes().to_vec(),
                                2 => (*n as u16).to_le_bytes().to_vec(),
                                4 => (*n as u32).to_le_bytes().to_vec(),
                                16 => n.to_le_bytes().to_vec(),
                                _ => (*n as u64).to_le_bytes().to_vec(),
                            }
                        };
                        return Some(crate::world::ConstVal::Array(
                            bytes.into_iter().map(|b| crate::world::ConstVal::Int(b as u128)).collect(),
                        ));
                    }
                    if let crate::world::ConstVal::Int(n) = recv_deref {
                        match mname {
                            "wrapping_neg" => return Some(crate::world::ConstVal::Int((*n as u64).wrapping_neg() as u128)),
                            "count_ones" => return Some(crate::world::ConstVal::Int((*n as u64).count_ones() as u128)),
                            "trailing_zeros" => return Some(crate::world::ConstVal::Int((*n as u64).trailing_zeros() as u128)),
                            "leading_zeros" => return Some(crate::world::ConstVal::Int((*n as u64).leading_zeros() as u128)),
                            _ => {}
                        }
                    }
                }
                if arg_nodes.len() == 1
                    && let crate::world::ConstVal::Int(l) = recv
                    && matches!(
                        mname,
                        "wrapping_add" | "wrapping_sub" | "wrapping_mul" | "overflowing_add" | "overflowing_sub" | "div_ceil"
                    )
                {
                    let rv = self.eval_const_expr_ext(file, module, self_ty, arg_nodes[0], env, depth + 1, budget)?;
                    let r = Self::const_val_to_u128(&rv)?;
                    return match mname {
                        "wrapping_add" => Some(crate::world::ConstVal::Int((l as u64).wrapping_add(r as u64) as u128)),
                        "wrapping_sub" => Some(crate::world::ConstVal::Int((l as u64).wrapping_sub(r as u64) as u128)),
                        "wrapping_mul" => Some(crate::world::ConstVal::Int((l as u64).wrapping_mul(r as u64) as u128)),
                        "div_ceil" => (r != 0).then(|| crate::world::ConstVal::Int((l as u64).div_ceil(r as u64) as u128)),
                        "overflowing_add" => {
                            let (v, o) = (l as u64).overflowing_add(r as u64);
                            Some(crate::world::ConstVal::Tuple(vec![
                                crate::world::ConstVal::Int(v as u128),
                                crate::world::ConstVal::Bool(o),
                            ]))
                        }
                        "overflowing_sub" => {
                            let (v, o) = (l as u64).overflowing_sub(r as u64);
                            Some(crate::world::ConstVal::Tuple(vec![
                                crate::world::ConstVal::Int(v as u128),
                                crate::world::ConstVal::Bool(o),
                            ]))
                        }
                        _ => None,
                    };
                }
                if let crate::world::ConstVal::Struct(def, _) = &recv {
                    let adt = *def;
                    if let Some(sym) = self.world.syms.get(mname) {
                        let mut method_def = NONE;
                        for &imp in &*self.world.inherent_owned(adt) {
                            if let Some(&item) = self.world.impl_items.get(&(imp, sym))
                                && self.world.kind(item) == DefKind::AssocFn
                            {
                                method_def = item;
                                break;
                            }
                        }
                        if method_def != NONE {
                            let mut margs = Vec::with_capacity(arg_nodes.len() + 1);
                            margs.push(recv);
                            for &a in arg_nodes {
                                margs.push(self.eval_const_expr_ext(file, module, self_ty, a, env, depth + 1, budget)?);
                            }
                            return self.eval_const_fn_ext(method_def, margs, depth + 1, budget);
                        }
                    }
                }
                None
            }
            N::ExprStruct => {
                let children = src.children(node);
                let path = *children.first()?;
                let segs = segments(&src, path);
                let def = if segs.len() == 1 && seg_name(&src, segs[0]) == "Self" {
                    if self.world.tys.kind(self_ty) == K::Adt {
                        self.world.tys.a(self_ty)
                    } else {
                        return None;
                    }
                } else {
                    match crate::collect::resolve_module_path(self.world, self.items, module, &src, &segs, 1) {
                        Some(PathRes::Def(d)) if matches!(self.world.kind(d), DefKind::Struct | DefKind::Variant) => d,
                        Some(PathRes::SelfTy) if self.world.tys.kind(self_ty) == K::Adt => self.world.tys.a(self_ty),
                        _ => return None,
                    }
                };
                let fcount = self.world.def_fields[def as usize].len();
                let mut fields: Vec<Option<crate::world::ConstVal>> = vec![None; fcount];
                let mut base_expr: Option<u32> = None;
                for &child in &children[1..] {
                    if crate::collect::cfg_off(&src, self.items.cfg.as_deref(), child) {
                        continue;
                    }
                    if src.kind(child) != N::FieldInit {
                        if src.kind(child).category() == Category::Expr && base_expr.is_none() {
                            base_expr = Some(child);
                            continue;
                        }
                        return None;
                    }
                    let fname = src.ident(src.lo(child));
                    let fsym = self.world.syms.get(fname)?;
                    let fidx = self.world.def_fields[def as usize].iter().position(|f| f.name == fsym)?;
                    let fexpr = src.children(child).into_iter().find(|&c| src.kind(c).category() == Category::Expr);
                    let fval = if let Some(fe) = fexpr {
                        self.eval_const_expr_ext(file, module, self_ty, fe, env, depth + 1, budget)?
                    } else {
                        env.iter().rev().find(|(k, _)| k == fname)?.1.clone()
                    };
                    fields[fidx] = Some(fval);
                }
                if let Some(be) = base_expr {
                    let bval = self.eval_const_expr_ext(file, module, self_ty, be, env, depth + 1, budget)?;
                    let crate::world::ConstVal::Struct(_, bfields) = bval else {
                        return None;
                    };
                    if bfields.len() != fcount {
                        return None;
                    }
                    for (slot, bv) in fields.iter_mut().zip(bfields) {
                        if slot.is_none() {
                            *slot = Some(bv);
                        }
                    }
                }
                let mut out = Vec::with_capacity(fcount);
                for f in fields {
                    out.push(f?);
                }
                Some(crate::world::ConstVal::Struct(def, out))
            }
            N::ExprBlock | N::ExprConstBlock => {
                let blk = *src.children(node).last()?;
                self.eval_const_expr_ext(file, module, self_ty, blk, env, depth + 1, budget)
            }
            N::Block => {
                let mark = env.len();
                let stmts = src.children(node);
                let mut last_val = crate::world::ConstVal::Tuple(Vec::new());
                for &stmt in &stmts {
                    if *budget == 0 {
                        env.truncate(mark);
                        return None;
                    }
                    match src.kind(stmt) {
                        N::StmtLet => {
                            let sc = src.children(stmt);
                            let pat = sc[0];
                            let init = sc[1..].iter().copied().find(|&c| src.kind(c).category() == Category::Expr)?;
                            let val = self.eval_const_expr_ext(file, module, self_ty, init, env, depth + 1, budget)?;
                            if src.kind(pat) == N::PatIdent {
                                let mut tok = src.lo(pat);
                                while tok < src.hi(pat) && matches!(src.tok(tok), T::KwMut | T::KwRef) {
                                    tok += 1;
                                }
                                env.push((src.ident(tok).to_string(), val));
                            } else if src.kind(pat) == N::PatTuple {
                                let crate::world::ConstVal::Tuple(elems) = val else {
                                    env.truncate(mark);
                                    return None;
                                };
                                let pats = src.children(pat);
                                if pats.len() != elems.len() {
                                    env.truncate(mark);
                                    return None;
                                }
                                for (cp, ev) in pats.into_iter().zip(elems) {
                                    if src.kind(cp) == N::PatIdent {
                                        let mut tok = src.lo(cp);
                                        while tok < src.hi(cp) && matches!(src.tok(tok), T::KwMut | T::KwRef) {
                                            tok += 1;
                                        }
                                        env.push((src.ident(tok).to_string(), ev));
                                    } else if src.kind(cp) != N::PatWild {
                                        env.truncate(mark);
                                        return None;
                                    }
                                }
                            } else if src.kind(pat) != N::PatWild {
                                env.truncate(mark);
                                return None;
                            }
                            last_val = crate::world::ConstVal::Tuple(Vec::new());
                        }
                        N::StmtSemi => {
                            if let Some(e) = src.children(stmt).into_iter().find(|&c| src.kind(c).category() == Category::Expr) {
                                self.eval_const_expr_ext(file, module, self_ty, e, env, depth + 1, budget)?;
                            }
                            last_val = crate::world::ConstVal::Tuple(Vec::new());
                        }
                        N::StmtExpr => {
                            if let Some(e) = src.children(stmt).into_iter().find(|&c| src.kind(c).category() == Category::Expr) {
                                last_val = self.eval_const_expr_ext(file, module, self_ty, e, env, depth + 1, budget)?;
                            }
                        }
                        N::StmtEmpty | N::StmtMac | N::InnerAttr | N::Attr | N::DocAttr => {}
                        N::StmtItem => {
                            let item = src.children(stmt)[0];
                            match src.kind(item) {
                                N::ItemConst => {
                                    let ic = src.children(item);
                                    let ty_n = ic.iter().copied().find(|&c| src.kind(c).category() == Category::Ty);
                                    let ex_n = ic.iter().copied().find(|&c| src.kind(c).category() == Category::Expr);
                                    if let (Some(tn), Some(en)) = (ty_n, ex_n)
                                        && let Some(ntok) = (src.lo(item)..src.lo(tn))
                                            .find(|&t| src.tok(t).is_ident_like() && !matches!(src.tok(t), T::KwConst | T::KwPub))
                                    {
                                        let cv = self.eval_const_expr_ext(file, module, self_ty, en, env, depth + 1, budget)?;
                                        env.push((src.ident(ntok).to_string(), cv));
                                    }
                                }
                                N::ItemUse | N::ItemType | N::ItemStruct | N::ItemEnum | N::ItemFn | N::ItemStatic => {}
                                _ => {
                                    env.truncate(mark);
                                    return None;
                                }
                            }
                        }
                        k if k.category() == Category::Expr => {
                            last_val = self.eval_const_expr_ext(file, module, self_ty, stmt, env, depth + 1, budget)?;
                        }
                        _ => {
                            env.truncate(mark);
                            return None;
                        }
                    }
                }
                env.truncate(mark);
                Some(last_val)
            }
            N::ExprAssign | N::ExprAssignOp => {
                let children = src.children(node);
                let lhs = children[0];
                let rhs_v = self.eval_const_expr_ext(file, module, self_ty, children[1], env, depth + 1, budget)?;
                if src.kind(lhs) == N::ExprIndex {
                    let mut indices = Vec::new();
                    let mut cur = lhs;
                    while src.kind(cur) == N::ExprIndex {
                        let ic = src.children(cur);
                        let (&base_n, &idx_n) = (ic.first()?, ic.get(1)?);
                        let idx_v = self.eval_const_expr_ext(file, module, self_ty, idx_n, env, depth + 1, budget)?;
                        indices.push(Self::const_val_to_u128_in(self.world, &idx_v)? as usize);
                        cur = base_n;
                    }
                    if src.kind(cur) != N::ExprPath {
                        return None;
                    }
                    let bpath = *src.children(cur).first()?;
                    let bsegs = segments(&src, bpath);
                    if bsegs.len() != 1 {
                        return None;
                    }
                    let bname = seg_name(&src, bsegs[0]);
                    let pos = env.iter().rposition(|(k, _)| k == bname)?;
                    indices.reverse();
                    let mut slot = &mut env[pos].1;
                    for &idx in &indices {
                        let crate::world::ConstVal::Array(ref mut elems) = *slot else {
                            return None;
                        };
                        slot = elems.get_mut(idx)?;
                    }
                    if kind == N::ExprAssign {
                        *slot = rhs_v;
                    } else {
                        let mut op_str = String::new();
                        for tok in src.hi(lhs)..src.lo(children[1]) {
                            op_str.push_str(src.text(tok));
                        }
                        let l = Self::const_val_to_u128(slot)?;
                        let r = Self::const_val_to_u128(&rhs_v)?;
                        let nv = match op_str.as_str() {
                            "+=" => l.wrapping_add(r),
                            "-=" => l.wrapping_sub(r),
                            "*=" => l.wrapping_mul(r),
                            "|=" => l | r,
                            "&=" => l & r,
                            "^=" => l ^ r,
                            "<<=" => l.wrapping_shl(r as u32),
                            ">>=" => l.wrapping_shr(r as u32),
                            _ => return None,
                        };
                        *slot = crate::world::ConstVal::Int(nv);
                    }
                    return Some(crate::world::ConstVal::Tuple(Vec::new()));
                }
                if src.kind(lhs) != N::ExprPath {
                    return None;
                }
                let lpath = *src.children(lhs).first()?;
                let lsegs = segments(&src, lpath);
                if lsegs.len() != 1 {
                    return None;
                }
                let lname = seg_name(&src, lsegs[0]);
                let pos = env.iter().rposition(|(k, _)| k == lname)?;
                if kind == N::ExprAssign {
                    env[pos].1 = rhs_v;
                } else {
                    let mut op_str = String::new();
                    for tok in src.hi(lhs)..src.lo(children[1]) {
                        op_str.push_str(src.text(tok));
                    }
                    let l = Self::const_val_to_u128(&env[pos].1)?;
                    let r = Self::const_val_to_u128(&rhs_v)?;
                    let nv = match op_str.as_str() {
                        "+=" => l.wrapping_add(r),
                        "-=" => l.wrapping_sub(r),
                        "*=" => l.wrapping_mul(r),
                        "|=" => l | r,
                        "&=" => l & r,
                        "^=" => l ^ r,
                        "<<=" => l.wrapping_shl(r as u32),
                        ">>=" => l.wrapping_shr(r as u32),
                        _ => return None,
                    };
                    env[pos].1 = crate::world::ConstVal::Int(nv);
                }
                Some(crate::world::ConstVal::Tuple(Vec::new()))
            }
            N::ExprIf => {
                let children = src.children(node);
                let cond = self.eval_const_expr_ext(file, module, self_ty, children[0], env, depth + 1, budget)?;
                let crate::world::ConstVal::Bool(cb) = cond else { return None };
                if cb {
                    self.eval_const_expr_ext(file, module, self_ty, children[1], env, depth + 1, budget)
                } else if let Some(&els) = children.get(2) {
                    self.eval_const_expr_ext(file, module, self_ty, els, env, depth + 1, budget)
                } else {
                    Some(crate::world::ConstVal::Tuple(Vec::new()))
                }
            }
            N::ExprMatch => {
                let children = src.children(node);
                let scrut = self.eval_const_expr_ext(file, module, self_ty, *children.first()?, env, depth + 1, budget)?;
                let sval = Self::const_val_to_u128_in(self.world, &scrut)?;
                for &arm in &children[1..] {
                    let ac = src.children(arm);
                    let (&pat, &body) = (ac.first()?, ac.last()?);
                    let mut matched = false;
                    let mut stack = vec![pat];
                    while let Some(p) = stack.pop() {
                        match src.kind(p) {
                            N::PatWild | N::PatIdent => {
                                matched = true;
                                break;
                            }
                            N::PatOr => {
                                for sub in src.children(p) {
                                    stack.push(sub);
                                }
                            }
                            N::PatLit => {
                                if let Some(&le) = src.children(p).first()
                                    && let Some(lv) = self.eval_const_expr_ext(file, module, self_ty, le, env, depth + 1, budget)
                                    && Self::const_val_to_u128_in(self.world, &lv) == Some(sval)
                                {
                                    matched = true;
                                    break;
                                }
                            }
                            N::PatRange => {
                                let rc = src.children(p);
                                if rc.len() == 2
                                    && let Some(lo) = self.eval_const_expr_ext(file, module, self_ty, rc[0], env, depth + 1, budget)
                                    && let Some(hi) = self.eval_const_expr_ext(file, module, self_ty, rc[1], env, depth + 1, budget)
                                    && let (Some(lo_n), Some(hi_n)) = (
                                        Self::const_val_to_u128_in(self.world, &lo),
                                        Self::const_val_to_u128_in(self.world, &hi),
                                    )
                                {
                                    let inclusive = (src.hi(rc[0])..src.lo(rc[1])).any(|t| src.text(t).contains('='));
                                    if (sval as i128) >= (lo_n as i128)
                                        && (if inclusive {
                                            (sval as i128) <= (hi_n as i128)
                                        } else {
                                            (sval as i128) < (hi_n as i128)
                                        })
                                    {
                                        matched = true;
                                        break;
                                    }
                                }
                            }
                            _ => {}
                        }
                    }
                    if matched {
                        return self.eval_const_expr_ext(file, module, self_ty, body, env, depth + 1, budget);
                    }
                }
                None
            }
            N::ExprWhile => {
                let children = src.children(node);
                let (cond_n, body_n) = (children[0], children[1]);
                loop {
                    if *budget == 0 {
                        return None;
                    }
                    let cond = self.eval_const_expr_ext(file, module, self_ty, cond_n, env, depth + 1, budget)?;
                    let crate::world::ConstVal::Bool(cb) = cond else { return None };
                    if !cb {
                        break;
                    }
                    self.eval_const_expr_ext(file, module, self_ty, body_n, env, depth + 1, budget)?;
                }
                Some(crate::world::ConstVal::Tuple(Vec::new()))
            }
            _ => None,
        }
    }

    fn associated_item_prefix(&mut self, def: u32, self_ty: Ty, path: u32, expr: u32) -> R<Vec<Ty>> {
        let parent = self.world.def_parent[def as usize];
        let kind = self.world.tys.kind(self_ty);
        let mut prefix = vec![self_ty];
        if parent == NONE || self.world.kind(parent) != DefKind::Trait {
            return Ok(prefix);
        }
        let count = self.world.def_params[parent as usize] as usize;
        if let Some(tp) = self.src.children(path).into_iter().find(|&node| self.src.kind(node) == N::Path)
            && let Some(&seg) = segments(&self.src, tp).last()
            && let Some(generic) = seg_generic_args(&self.src, seg)
        {
            let given = self.lower_generic_args(generic)?;
            if given.len() + 1 == count && !given.iter().any(|&ty| self.has_unresolved(ty)) {
                prefix.extend(given);
                if matches!(kind, K::Param | K::Alias) && !self.implemented(parent, &prefix, 0)? {
                    return type_error("trait bound not satisfied", expr);
                }
                return Ok(prefix);
            }
        }
        if count > 1 && (matches!(kind, K::Param | K::Alias) || self.world.tys.has_param(self_ty)) {
            let mut bounds = self
                .param_bounds(self_ty)
                .into_iter()
                .filter(|(td, args)| *td == parent && args.len() == count);
            if let Some((_, candidate)) = bounds.next() {
                if bounds.all(|(_, other)| candidate == other) {
                    return Ok(candidate);
                }
                if self.world.kind(def) == DefKind::AssocConst {
                    return type_error("ambiguous associated constant", expr);
                }
            }
        }
        Ok(prefix)
    }

    fn inherent_item_fits(&mut self, def: u32, impl_self: Ty, self_ty: Ty) -> R<bool> {
        let snapshot = self.snapshot();
        let fits = self.method_args(def, impl_self, &None, self_ty)?.is_some();
        self.rollback(snapshot);
        Ok(fits)
    }

    fn inherent_item_args(&mut self, def: u32, impl_self: Ty, self_ty: Ty, node: u32) -> R<Vec<Ty>> {
        let args = self.fresh_args(def)?;
        let pattern = self.world.subst_ty(impl_self, &args);
        if !self.unify(pattern, self_ty) {
            return unsupported("associated item of a different instantiation", node);
        }
        let parent = self.world.def_parent[def as usize];
        if self.world.tys.has_param(self_ty)
            && let Some((trait_def, patterns)) = self.world.impl_trait.get(&parent).cloned()
            && !patterns.is_empty()
        {
            let mut bounds = self.param_bounds(self_ty).into_iter().filter(|(td, _)| *td == trait_def);
            if let Some((_, bound)) = bounds.next()
                && bounds.all(|(_, other)| bound == other)
            {
                let mut prefix = vec![self_ty];
                prefix.extend(patterns.into_iter().map(|pattern| self.world.subst_ty(pattern, &args)));
                self.bound_args_match(trait_def, &bound, &prefix);
            }
        }
        Ok(args)
    }

    fn check_path_expr(&mut self, expr: u32) -> R<Ty> {
        let path = self.src.first_child_of_kind(expr, N::Path).unwrap_or(expr);
        let mut path_segs = segments(&self.src, path);
        if path == expr {
            path_segs.push(expr);
        }
        if path_segs.len() == 1 && self.src.tok(self.src.lo(path)) != T::Lt && !self.local_consts.is_empty() {
            let sym = self.sym(seg_name(&self.src, path_segs[0]));
            if self.lookup_local(sym).is_none()
                && let Some((item, cty)) = self.lookup_body_const(sym)
            {
                self.set_res(expr, Res::BodyConst(item));
                return Ok(cty);
            }
        }
        match self.resolve_value_segments(path, &path_segs)? {
            ValueRes::ConstParam(index) => {
                self.set_res(expr, Res::ConstParam(index));
                Ok(crate::collect::const_param_ty(self.world, self.items, self.t.def, index))
            }
            ValueRes::Local(local) => {
                self.note_local_use(local);
                self.set_res(expr, Res::Local(local));
                Ok(self.t.locals[local as usize].ty)
            }
            ValueRes::Def(def, seg) => {
                self.set_res(expr, Res::Def(def));
                match self.world.kind(def) {
                    DefKind::Fn | DefKind::AssocFn => {
                        let sig = self.world.ext_def_ty(def);
                        if sig.is_none() {
                            return unsupported("call of a fn whose signature did not lower", expr);
                        }
                        let args = if self.world.kind(def) == DefKind::AssocFn && !self.is_ext(def) {
                            let fresh = self.fresh_args(def)?;
                            self.apply_path_method_args(def, &fresh, seg)?;
                            fresh
                        } else if self.world.ext.def_src.contains_key(&def) {
                            let fresh = self.fresh_args(def)?;
                            if let Some(generic) = seg_generic_args(&self.src, seg) {
                                let mut explicit = Vec::new();
                                for arg in self.src.children(generic) {
                                    let ak = self.src.kind(arg);
                                    if ak == N::Lifetime {
                                        continue;
                                    }
                                    if ak.category() == nanorust_syntax::Category::Ty {
                                        explicit.push(self.lower_body_ty(arg)?);
                                    } else if ak == N::ConstArg || ak.category() == nanorust_syntax::Category::Expr {
                                        let cnode = if ak == N::ConstArg {
                                            self.src.children(arg).first().copied().unwrap_or(arg)
                                        } else {
                                            arg
                                        };
                                        if let Some(cty) = self.lower_body_const_arg(cnode) {
                                            explicit.push(cty);
                                        } else {
                                            explicit.push(self.fresh(K::Var));
                                        }
                                    }
                                }
                                let parent = self.world.def_parent[def as usize];
                                let parent_params = if parent != NONE
                                    && self.world.kind(parent) != DefKind::Mod
                                    && self.world.kind(parent) != DefKind::Crate
                                {
                                    self.world.def_params[parent as usize] as usize
                                } else {
                                    0
                                };
                                let kinds = self.world.param_kinds(def);
                                let mut own_indices = Vec::new();
                                for (idx, &param_ty) in fresh.iter().enumerate().skip(parent_params) {
                                    let is_lt = kinds
                                        .as_ref()
                                        .and_then(|ks| ks.get(idx))
                                        .is_some_and(|k| *k == nanorust_export::schema::PARAM_LIFETIME)
                                        || self.world.tys.kind(param_ty) == K::Region;
                                    if !is_lt {
                                        own_indices.push(idx);
                                    }
                                }
                                if own_indices.len() != explicit.len() {
                                    return unsupported("turbofish on an extern fn", expr);
                                }
                                for (idx, ty) in own_indices.into_iter().zip(explicit) {
                                    let _ = self.unify(fresh[idx], ty);
                                }
                            }
                            fresh
                        } else {
                            self.explicit_args(def, seg)?
                        };
                        let parent = self.world.def_parent[def as usize];
                        if parent != NONE
                            && self.world.kind(parent) == DefKind::Trait
                            && let [.., owner, _] = path_segs.as_slice()
                            && let Some(generic) = seg_generic_args(&self.src, *owner)
                        {
                            let given = self.lower_generic_args(generic)?;
                            let inherited = self.world.def_params[parent as usize] as usize;
                            let mut params = args.iter().copied().take(inherited).skip(1).filter(|&arg| arg != Tys::REGION);
                            for arg in given {
                                let Some(param) = params.next() else {
                                    return type_error("too many trait arguments", generic);
                                };
                                if !self.unify(param, arg) {
                                    return self.mismatch(generic, param, arg);
                                }
                            }
                        }
                        let args_tuple = self.world.tys.tuple(&args);
                        self.set_args(expr, args_tuple);
                        Ok(self.world.tys.fn_def(def, &args))
                    }
                    DefKind::Const | DefKind::Static | DefKind::AssocConst => {
                        let ty = self.world.ext_def_ty(def);
                        if ty.is_none() {
                            return unsupported("constant whose type did not lower", expr);
                        }
                        if matches!(self.world.kind(def), DefKind::Const | DefKind::AssocConst)
                            && !self.is_ext(def)
                            && !self.world.const_values.contains_key(&def)
                        {
                            let mut budget = 2_000_000u32;
                            if let Some(val) = self.eval_const_def_ext(def, 0, &mut budget) {
                                self.t.body_consts.insert(expr, (ty, val));
                                self.set_res(expr, Res::BodyConst(expr));
                            }
                        } else if self.world.kind(def) == DefKind::Static
                            && !self.is_ext(def)
                            && !self.world.const_values.contains_key(&def)
                        {
                            let mut budget = 2_000_000u32;
                            let _ = self.eval_const_def_ext(def, 0, &mut budget);
                        }
                        Ok(ty)
                    }
                    DefKind::Struct | DefKind::Variant => {
                        let self_ty = self.ctor_self_ty(def)?;
                        if let Some(generic) = seg_generic_args(&self.src, seg) {
                            let mut explicit = Vec::new();
                            for arg in self.src.children(generic) {
                                if self.src.kind(arg) == N::Lifetime {
                                    continue;
                                }
                                if self.src.kind(arg) == N::TyInfer {
                                    explicit.push(self.fresh(K::Var));
                                    continue;
                                }
                                if self.src.kind(arg).category() == Category::Ty {
                                    explicit.push(self.lower_body_ty(arg)?);
                                }
                            }
                            let adt_args = self.adt_args_of(self_ty);
                            let mut given = explicit.into_iter();
                            for a in adt_args {
                                if self.world.tys.kind(a) == K::Region {
                                    continue;
                                }
                                if let Some(exp) = given.next() {
                                    let _ = self.unify(a, exp);
                                }
                            }
                        }
                        if self.world.def_ctor_fn.contains(def) {
                            let args = self.adt_args_of(self_ty);
                            let args_tuple = self.world.tys.tuple(&args);
                            self.set_args(expr, args_tuple);
                            let mut inputs: Vec<Ty> = self.world.def_fields[def as usize].iter().map(|field| field.ty).collect();
                            for input in inputs.iter_mut() {
                                input.clone_from(&self.world.subst_ty(*input, &args));
                            }
                            inputs.push(self_ty);
                            Ok(self.world.tys.fn_ptr(&inputs, 1))
                        } else {
                            Ok(self_ty)
                        }
                    }
                    _ => unsupported("value path kind", expr),
                }
            }
            ValueRes::SelfCtor(ty) => {
                if ty.is_none() || self.world.tys.kind(ty) != K::Adt {
                    return unsupported("Self constructor", expr);
                }
                let def = self.world.tys.a(ty);
                if self.world.kind(def) != DefKind::Struct {
                    return unsupported("Self constructor", expr);
                }
                self.world.load_adt(def);
                self.set_res(expr, Res::Def(def));
                if self.world.def_ctor_fn.contains(def) {
                    let args = self.world.tys.args_of(ty).to_vec();
                    let args_tuple = self.world.tys.tuple(&args);
                    self.set_args(expr, args_tuple);
                    let mut inputs: Vec<Ty> = self.world.def_fields[def as usize].iter().map(|field| field.ty).collect();
                    for input in inputs.iter_mut() {
                        input.clone_from(&self.world.subst_ty(*input, &args));
                    }
                    inputs.push(ty);
                    Ok(self.world.tys.fn_ptr(&inputs, 1))
                } else {
                    Ok(ty)
                }
            }
            ValueRes::NonZeroConst(ty, value) => {
                self.t.body_consts.insert(expr, (ty, value));
                self.set_res(expr, Res::BodyConst(expr));
                Ok(ty)
            }
            ValueRes::PrimConst(kind, sym) => {
                let Some((ty, _)) = crate::collect::prim_assoc_const(kind, self.world.syms.str(sym)) else {
                    return unsupported("primitive const", expr);
                };
                self.set_res(expr, Res::PrimConst(kind, sym));
                Ok(ty)
            }
            ValueRes::PrimBytes(kind, which) => {
                self.set_res(expr, Res::PrimBytes(which));
                let arr = self.world.tys.array(Tys::U8, kind.int_bytes());
                let prim = Tys::prim(kind);
                if which < 3 {
                    Ok(self.world.tys.fn_ptr(&[prim, arr], 0))
                } else {
                    Ok(self.world.tys.fn_ptr(&[arr, prim], 0))
                }
            }
            ValueRes::TypeDef(_) => unsupported("type used as a value", expr),
            ValueRes::Assoc(def, impl_self, self_ty) if impl_self.is_none() => {
                let prefix = self.associated_item_prefix(def, self_ty, path, expr)?;
                if self.world.kind(def) == DefKind::AssocConst {
                    let cty = self.world.ext_def_ty(def);
                    if cty.is_none() {
                        return unsupported("trait const whose type did not import", expr);
                    }
                    let cty = self.world.subst_ty(cty, &prefix);
                    self.set_res(expr, Res::Def(def));
                    let args_tuple = self.world.tys.tuple(&prefix);
                    self.set_args(expr, args_tuple);
                    return Ok(cty);
                }
                let sig = self.world.ext_def_ty(def);
                if sig.is_none() {
                    return unsupported("trait fn whose signature did not import", expr);
                }
                let Some(args) = self.method_args(def, Ty::NONE, &Some(prefix), self_ty)? else {
                    return unsupported("trait fn arguments", expr);
                };
                self.apply_path_method_args(def, &args, *path_segs.last().expect("associated item"))?;
                self.set_res(expr, Res::Def(def));
                let args_tuple = self.world.tys.tuple(&args);
                self.set_args(expr, args_tuple);
                Ok(self.world.tys.fn_def(def, &args))
            }
            ValueRes::Assoc(def, impl_self, self_ty) => {
                let item_ty = self.world.ext_def_ty(def);
                if item_ty.is_none() {
                    return unsupported("associated item whose type did not import", expr);
                }
                let args = self.inherent_item_args(def, impl_self, self_ty, expr)?;
                let segment = *path_segs.last().expect("associated item");
                let ty = if self.world.kind(def) == DefKind::AssocConst {
                    if seg_generic_args(&self.src, segment).is_some() {
                        return type_error("generic arguments on an associated constant", segment);
                    }
                    self.world.subst_ty(item_ty, &args)
                } else {
                    self.apply_path_method_args(def, &args, segment)?;
                    self.world.tys.fn_def(def, &args)
                };
                self.set_res(expr, Res::Def(def));
                let args_tuple = self.world.tys.tuple(&args);
                self.set_args(expr, args_tuple);
                Ok(ty)
            }
        }
    }

    fn check_args(&mut self, args: &[u32], inputs: &[Ty], node: u32) -> R<()> {
        if args.len() != inputs.len() {
            return type_error(format!("expected {} arguments, found {}", inputs.len(), args.len()), node);
        }
        for (arg, input) in args.iter().zip(inputs) {
            let ty = self.check_expr(*arg, Expect::Has(*input))?;
            self.coerce(*arg, ty, *input)?;
        }
        Ok(())
    }

    fn fn_trait_kind(&self, trait_def: u32) -> Option<ClosureKind> {
        let name = self.world.name(trait_def);
        let path = self.world.path(trait_def);
        if path.ends_with("::Fn") || matches!(name, "Fn" | "AsyncFn") {
            Some(ClosureKind::Fn)
        } else if path.ends_with("::FnMut") || matches!(name, "FnMut" | "AsyncFnMut") {
            Some(ClosureKind::FnMut)
        } else if path.ends_with("::FnOnce") || matches!(name, "FnOnce" | "AsyncFnOnce") {
            Some(ClosureKind::FnOnce)
        } else {
            None
        }
    }

    fn opaque_fn_bound(&mut self, ty: Ty) -> Option<(ClosureKind, Vec<Ty>, Ty)> {
        if self.world.tys.kind(ty) != K::Adt {
            return None;
        }
        let adt = self.world.tys.a(ty);
        if self.world.kind(adt) != DefKind::Opaque {
            return None;
        }
        let oargs = self.world.tys.args_of(ty).to_vec();
        self.world.load_ext_opaque_meta(adt);
        let bounds = self.world.opaque_bounds.get(&adt)?.clone();
        for (trait_def, bargs) in bounds {
            if let Some(kind) = self.fn_trait_kind(trait_def)
                && !bargs.is_empty()
            {
                let inputs_tuple = self.world.tys.subst(bargs[0], &oargs);
                let inputs = if self.world.tys.kind(inputs_tuple) == K::Tuple {
                    self.world.tys.args_of(inputs_tuple).to_vec()
                } else {
                    vec![inputs_tuple]
                };
                let output = bargs
                    .get(1)
                    .copied()
                    .map(|t| self.world.tys.subst(t, &oargs))
                    .or_else(|| {
                        let out_sym = self.world.syms.get("Output")?;
                        self.world
                            .opaque_proj
                            .get(&adt)?
                            .iter()
                            .find_map(|&(td, asym, eq)| (td == trait_def && asym == out_sym).then(|| self.world.tys.subst(eq, &oargs)))
                    })
                    .unwrap_or(Tys::UNIT);
                return Some((kind, inputs, output));
            }
        }
        None
    }

    fn param_fn_bound(&mut self, def: u32, param_ty: Ty) -> Option<(ClosureKind, Vec<Ty>, Ty)> {
        let mut cursor = def;
        while cursor != NONE {
            self.world.load_ext_bounds_meta(cursor);
            if let Some(bounds) = self.world.bounds.get(&cursor).cloned() {
                for (bty, trait_def, bargs) in bounds {
                    if bty == param_ty
                        && let Some(kind) = self.fn_trait_kind(trait_def)
                        && !bargs.is_empty()
                    {
                        let inputs_tuple = bargs[0];
                        let inputs = if self.world.tys.kind(inputs_tuple) == K::Tuple {
                            self.world.tys.args_of(inputs_tuple).to_vec()
                        } else {
                            vec![inputs_tuple]
                        };
                        let output = bargs.get(1).copied().unwrap_or(Tys::UNIT);
                        return Some((kind, inputs, output));
                    }
                }
            }
            if self.world.ext.def_src.contains_key(&cursor)
                && let Some(found) = self.world.ext_fn_bound(cursor, param_ty)
            {
                return Some(found);
            }
            cursor = self.world.def_parent[cursor as usize];
            if cursor != NONE && matches!(self.world.kind(cursor), DefKind::Mod | DefKind::Crate) {
                break;
            }
        }
        None
    }

    fn ext_fn_has_output_proj(&self, def: u32, param_ty: Ty) -> bool {
        let Some(&(rec_id, row)) = self.world.ext.def_src.get(&def) else {
            return true;
        };
        let rec = self.world.ext.recs[rec_id as usize];
        let generics = rec.def_generics(row);
        if generics == NONE {
            return false;
        }
        let target_idx = self.world.tys.a(param_ty);
        for item in rec.list(rec.u32(nanorust_export::section::S::GenPreds, generics as usize)) {
            let (_, pid) = nanorust_export::schema::untag(item);
            let pid = pid as usize;
            if rec.u8(nanorust_export::section::S::PredKind, pid) == nanorust_export::schema::Pred::Projection as u8 {
                let plist = rec.u32(nanorust_export::section::S::PredList, pid);
                if let Some(first) = rec.list(plist).next() {
                    let (tag, tid) = nanorust_export::schema::untag(first);
                    if tag == nanorust_export::schema::TAG_TY
                        && rec.ty_kind(tid) == nanorust_export::schema::Ty::Param
                        && rec.ty_ops(tid)[0] == target_idx
                    {
                        return true;
                    }
                }
            }
        }
        false
    }

    fn infer_missing_fn_output(&mut self, def: u32, param: Ty, generic: &[Ty]) -> Ty {
        let sig = self.world.ext_def_ty(def);
        if sig.is_none() || self.world.tys.kind(sig) != K::FnPtr {
            return Ty::NONE;
        }
        let all = self.world.tys.args_small(sig);
        let Some((&raw_ret, raw_inputs)) = all.split_last() else {
            return Ty::NONE;
        };
        let mut excluded: Vec<Ty> = raw_inputs.to_vec();
        for &inp in raw_inputs {
            let inner = if self.world.tys.kind(inp).is_ref() {
                self.world.tys.inner(inp)
            } else {
                inp
            };
            if self.world.tys.kind(inner) == K::Param
                && let Some((_, fn_inputs, fn_out)) = self.param_fn_bound(def, inner)
            {
                excluded.extend(fn_inputs);
                if inner != param && (fn_out != Tys::UNIT || self.ext_fn_has_output_proj(def, inner)) {
                    excluded.push(fn_out);
                }
            }
        }
        if let Some(cand) = self.find_ret_only_param(raw_ret, &excluded, 0) {
            return self.world.tys.subst(cand, generic);
        }
        Ty::NONE
    }

    fn find_ret_only_param(&self, ty: Ty, raw_inputs: &[Ty], depth: u32) -> Option<Ty> {
        if depth > 4 || !self.world.tys.has_param(ty) {
            return None;
        }
        match self.world.tys.kind(ty) {
            K::Param => {
                let idx = self.world.tys.a(ty);
                if raw_inputs.iter().any(|&inp| self.ty_contains_param_idx(inp, idx, 0)) {
                    None
                } else {
                    Some(ty)
                }
            }
            K::Adt | K::Tuple => {
                for &arg in self.world.tys.args_of(ty) {
                    if let Some(found) = self.find_ret_only_param(arg, raw_inputs, depth + 1) {
                        return Some(found);
                    }
                }
                None
            }
            _ => None,
        }
    }

    fn ty_contains_param_idx(&self, ty: Ty, target: u32, depth: u32) -> bool {
        if depth > 16 || !self.world.tys.has_param(ty) {
            return false;
        }
        match self.world.tys.kind(ty) {
            K::Param => self.world.tys.a(ty) == target,
            K::Ref | K::RefMut | K::Ptr | K::PtrMut | K::Slice | K::Array => {
                self.ty_contains_param_idx(self.world.tys.inner(ty), target, depth + 1)
            }
            K::ArrayConst => {
                self.ty_contains_param_idx(self.world.tys.inner(ty), target, depth + 1)
                    || self.ty_contains_param_idx(Ty(self.world.tys.b(ty)), target, depth + 1)
            }
            K::Adt | K::Tuple | K::FnPtr | K::FnDef | K::Alias | K::Closure | K::ConstExpr => self
                .world
                .tys
                .args_of(ty)
                .iter()
                .any(|&a| self.ty_contains_param_idx(a, target, depth + 1)),
            _ => false,
        }
    }

    fn argument_fn_bound(&mut self, def: u32, param: Ty, generic: &[Ty]) -> Option<(Vec<Ty>, Ty)> {
        if let Some((_, mut inputs, output)) = self.param_fn_bound(def, param) {
            inputs = inputs.into_iter().map(|input| self.world.subst_ty(input, generic)).collect();
            let out = if output == Tys::UNIT && self.world.ext.def_src.contains_key(&def) && !self.ext_fn_has_output_proj(def, param) {
                if let Some((_, std_out)) = self.std_closure_fn_bound(def, generic) {
                    std_out
                } else {
                    self.infer_missing_fn_output(def, param, generic)
                }
            } else {
                self.world.subst_ty(output, generic)
            };
            Some((inputs, out))
        } else {
            self.std_closure_fn_bound(def, generic)
        }
    }

    fn check_args_for_def(&mut self, def: u32, generic: &[Ty], raw_inputs: &[Ty], args: &[u32], inputs: &[Ty], node: u32) -> R<()> {
        if args.len() != inputs.len() {
            return type_error(format!("expected {} arguments, found {}", inputs.len(), args.len()), node);
        }
        for ((&arg, &input), &raw_input) in args.iter().zip(inputs).zip(raw_inputs) {
            let raw_ref = self.world.tys.kind(raw_input).is_ref();
            let raw_inner = if raw_ref { self.world.tys.inner(raw_input) } else { raw_input };
            if self.world.tys.kind(raw_inner) == K::Param {
                let mut operand = arg;
                let mut borrowed = false;
                loop {
                    match self.src.kind(operand) {
                        N::ExprParen => {}
                        N::ExprBlock => {
                            let Some(block) = self.src.first_child(operand).filter(|&c| self.src.kind(c) == N::Block) else {
                                break;
                            };
                            let Some(tail) = self
                                .src
                                .children(block)
                                .into_iter()
                                .rev()
                                .find(|&stmt| !crate::collect::cfg_off(&self.src, self.items.cfg_for(self.t.file), stmt))
                            else {
                                break;
                            };
                            if self.src.kind(tail) != N::StmtExpr {
                                break;
                            }
                            let Some(value) = self
                                .src
                                .children(tail)
                                .into_iter()
                                .find(|&c| self.src.kind(c).category() == Category::Expr)
                            else {
                                break;
                            };
                            operand = value;
                            continue;
                        }
                        N::ExprRef if raw_ref && !borrowed => borrowed = true,
                        _ => break,
                    }
                    operand = self.src.first_child(operand).expect("wrapped expression");
                }
                if self.src.kind(operand) == N::ExprClosure {
                    self.apply_def_projections_inner(def, generic, node, false)?;
                }
                if self.src.kind(operand) == N::ExprClosure
                    && let Some((mut signature, output)) = self.argument_fn_bound(def, raw_inner, generic)
                {
                    signature.push(if output.is_none() { self.fresh(K::Var) } else { output });
                    for part in &mut signature {
                        *part = self.normalize(*part);
                    }
                    let mut hint = self.world.tys.fn_ptr(&signature, 0);
                    if borrowed {
                        hint = self.world.tys.reference(hint, self.world.tys.kind(raw_input) == K::RefMut);
                    }
                    let ty = self.check_expr(arg, Expect::Has(hint))?;
                    self.coerce(arg, ty, input)?;
                    continue;
                }
            }
            let ty = self.check_expr(arg, Expect::Has(input))?;
            self.coerce(arg, ty, input)?;
            if !self.closure_stack.is_empty()
                && self.src.kind(arg) == N::ExprPath
                && self.t.adj(arg).autoref == 0
                && self.t.adj(arg).derefs == 0
                && let owned = self.shallow(ty)
                && self.world.tys.kind(owned) == K::Adt
                && self.is_consumed_handle(self.world.tys.a(owned))
            {
                self.mark_owned_receiver_capture(arg);
            }
            if self.world.tys.kind(raw_inner) == K::Param
                && let Some((exp_inputs, exp_out)) = self.argument_fn_bound(def, raw_inner, generic)
            {
                let s_ty = self.shallow(ty);
                let mut s_inner = if self.world.tys.kind(s_ty).is_ref() {
                    self.shallow(self.world.tys.inner(s_ty))
                } else {
                    s_ty
                };
                if self.world.tys.kind(s_inner) == K::Adt
                    && self.world.name(self.world.tys.a(s_inner)) == "AssertUnwindSafe"
                    && !self.world.tys.args_of(s_inner).is_empty()
                {
                    s_inner = self.shallow(self.world.tys.arg(s_inner, 0));
                }
                let fn_sig = match self.world.tys.kind(s_inner) {
                    K::FnDef => {
                        let fdef = self.world.tys.a(s_inner);
                        let fargs = self.world.tys.args_small(s_inner);
                        let sig = self.world.ext_def_ty(fdef);
                        if !sig.is_none() && self.world.tys.kind(sig) == K::FnPtr {
                            Some(self.world.subst_ty(sig, &fargs))
                        } else {
                            None
                        }
                    }
                    K::FnPtr => Some(s_inner),
                    K::Closure => {
                        let cid = self.world.tys.a(s_inner) as usize;
                        let cargs = self.world.tys.args_small(s_inner);
                        let info = &self.world.closures[cid];
                        let mut parts: Vec<Ty> = info.params.iter().map(|&p| self.world.tys.subst(p, &cargs)).collect();
                        parts.push(self.world.tys.subst(info.ret, &cargs));
                        Some(self.world.tys.fn_ptr(&parts, 0))
                    }
                    K::Param => self.param_fn_bound(self.t.def, s_inner).map(|(_, mut ins, out)| {
                        ins.push(out);
                        self.world.tys.fn_ptr(&ins, 0)
                    }),
                    K::Adt => self.opaque_fn_bound(s_inner).map(|(_, mut ins, out)| {
                        ins.push(out);
                        self.world.tys.fn_ptr(&ins, 0)
                    }),
                    _ => None,
                };
                if let Some(sig) = fn_sig {
                    let parts = self.world.tys.args_of(sig).to_vec();
                    if let Some((&ret, f_inputs)) = parts.split_last()
                        && f_inputs.len() == exp_inputs.len()
                    {
                        let mut compatible = true;
                        for (&fi, &input) in f_inputs.iter().zip(&exp_inputs) {
                            let exp_i = self.normalize(input);
                            compatible &= self.unify(fi, exp_i);
                        }
                        if !exp_out.is_none() {
                            let exp_o = self.normalize(exp_out);
                            compatible &= self.unify(ret, exp_o);
                        }
                        if compatible && self.world.tys.kind(s_inner) == K::FnDef {
                            let method = self.world.tys.a(s_inner);
                            let parent = self.world.def_parent[method as usize];
                            if parent != NONE && self.world.kind(parent) == DefKind::Trait {
                                let count = self.world.def_params[parent as usize] as usize;
                                let args = self.world.tys.args_small(s_inner);
                                if count > 1 && count <= args.len() && self.kind_of(args[0]) == K::Param {
                                    self.unify_unique_trait_impl(parent, &args[..count])?;
                                }
                            }
                        }
                    }
                }
            }
        }
        if self.is_ext(def)
            && self.world.name(def) == "sort_by_cached_key"
            && self.world.inherent_receiver_in(def, "alloc") == Some(nanorust_export::schema::Ty::Slice)
            && let Some(&arg) = generic.get(1)
            && let key = self.resolve_vars(arg)
            && self.world.tys.kind(key) == K::Param
            && let Some(ord) = self.world.path_def("core::cmp::Ord")
            && !self.implemented(ord, &[key], 0)?
        {
            return type_error("cached key type must implement Ord", node);
        }
        if self.is_ext(def)
            && self.world.name(def) == "clone_from_slice"
            && self.world.core_inherent_receiver(def) == Some(nanorust_export::schema::Ty::Slice)
            && let Some(&arg) = generic.first()
            && let elem = self.resolve_vars(arg)
            && self.world.tys.kind(elem) == K::Param
            && let Some(clone) = self.world.lang_def("clone")
            && !self.implemented(clone, &[elem], 0)?
        {
            return type_error("slice element type must implement Clone".to_string(), node);
        }
        Ok(())
    }

    fn check_call(&mut self, expr: u32, expect: Expect) -> R<Ty> {
        let children = self.src.children(expr);
        let callee = children[0];
        let args = &children[1..];
        if self.src.kind(callee) == N::ExprPath {
            let path = self.src.children(callee)[0];
            let segs = segments(&self.src, path);
            if segs.len() == 1 {
                let name = seg_name(&self.src, segs[0]);
                if name.starts_with("__nr_") {
                    return self.check_mac_call(expr, name, args, expect);
                }
                if name
                    .strip_prefix("__nanorust_")
                    .is_some_and(|rest| matches!(rest, "write_stdout" | "panic_abort"))
                {
                    let has_binding = self.world.syms.get(name).is_some_and(|sym| {
                        self.lookup_local(sym).is_some()
                            || self.lookup_local_use(sym, false).is_some()
                            || crate::collect::lookup_in(self.world, self.items, self.tycx.module, sym, false, 0).is_some()
                    });
                    if !has_binding {
                        return self.check_mac_call(expr, name, args, expect);
                    }
                }
            }
        }
        let callee_ty = self.check_expr(callee, Expect::None)?;
        let s = self.shallow(callee_ty);
        match self.world.tys.kind(s) {
            K::FnDef => {
                let def = self.world.tys.a(s);
                let generic = self.world.tys.args_small(s);

                let sig = self.world.def_ty[def as usize];
                let raw_all = self.world.tys.args_small(sig);
                let (_, raw_inputs) = raw_all.split_last().expect("output");
                let sig = self.world.subst_ty(sig, &generic);
                let inputs = self.world.tys.args_small(sig);
                let (output, inputs) = inputs.split_last().expect("output");
                let mut slice_expect = false;
                let output_hint = match expect {
                    Expect::Cast(target)
                        if args.len() == 1
                            && matches!(self.src.kind(args[0]), N::ExprClosure | N::ExprAsync)
                            && self.world.tys.kind(target) == K::Adt
                            && self.world.tys.has_dyn(target)
                            && self.world.tys.kind(*output) == K::Adt
                            && self.world.tys.a(*output) == self.world.tys.a(target) =>
                    {
                        Expect::Has(target)
                    }
                    _ => expect,
                };
                if let Expect::Has(exp_ty) = output_hint {
                    let es = self.shallow(exp_ty);
                    let pointer = self.pin_pointer(es);
                    slice_expect = self.world.tys.kind(pointer) == K::Adt
                        && self.is_owning_pointer(self.world.tys.a(pointer))
                        && self
                            .world
                            .tys
                            .args_of(pointer)
                            .first()
                            .copied()
                            .is_some_and(|ty| self.kind_of(ty) == K::Slice);
                    let dyn_inner = if self.world.tys.kind(es) == K::Adt {
                        let a0 = self.world.tys.args_of(es).first().copied();
                        a0.and_then(|a| {
                            let s0 = self.shallow(a);
                            let k0 = self.world.tys.kind(s0);
                            if k0 == K::Dyn {
                                Some(s0)
                            } else if self.world.path_small(self.world.tys.a(es)).ends_with("::Pin") {
                                if k0.is_ref() {
                                    let s1 = self.shallow(self.world.tys.inner(s0));
                                    (self.world.tys.kind(s1) == K::Dyn).then_some(s1)
                                } else if k0 == K::Adt {
                                    self.world.tys.args_of(s0).first().copied().and_then(|a1| {
                                        let s1 = self.shallow(a1);
                                        (self.world.tys.kind(s1) == K::Dyn).then_some(s1)
                                    })
                                } else {
                                    None
                                }
                            } else {
                                None
                            }
                        })
                    } else {
                        None
                    };
                    let projected_input = self.world.tys.has_alias(es) && self.projects_input(*output, inputs);
                    let borrowed_output =
                        inputs.len() == 1 && self.world.tys.kind(inputs[0]).is_ref() && self.world.tys.inner(inputs[0]) == *output;
                    if slice_expect
                        && let [arg] = args
                        && let [input] = inputs
                        && self.src.kind(*arg) == N::ExprArray
                        && self.world.tys.kind(*output) == K::Adt
                        && self.world.tys.a(*output) == self.world.tys.a(es)
                        && let output_ptr = self.pin_pointer(*output)
                        && self.world.tys.kind(output_ptr) == K::Adt
                        && self.world.tys.a(output_ptr) == self.world.tys.a(pointer)
                        && self.world.tys.args_of(output_ptr).first() == Some(input)
                    {
                        let slice = self.shallow(self.world.tys.arg(pointer, 0));
                        let len = self.src.children(*arg).len() as u32;
                        let array = self.world.tys.array(self.world.tys.inner(slice), len);
                        self.unify(*input, array);
                    }
                    if (dyn_inner.is_none() || self.world.tys.has_dyn(*output) || borrowed_output) && !slice_expect && !projected_input {
                        let snap = self.snapshot();
                        if !self.unify(*output, exp_ty) {
                            self.rollback(snap);
                        }
                    } else if args.len() == 1
                        && inputs.len() == 1
                        && self.src.kind(args[0]) == N::ExprClosure
                        && let Some(dyn_s) = dyn_inner
                    {
                        if let Some((_, d_in, d_out)) = self.world.dyn_fn_sig(self.world.tys.a(dyn_s)) {
                            let cty = self.check_closure(args[0], Some(&d_in), Expect::Has(d_out))?;
                            self.set_ty(args[0], cty);
                            self.coerce(args[0], cty, inputs[0])?;
                            self.apply_def_projections(def, &generic, expr)?;
                            self.set_res(expr, Res::Def(def));
                            return Ok(*output);
                        }
                    } else if args.len() == 1
                        && inputs.len() == 1
                        && self.src.kind(args[0]) == N::ExprAsync
                        && let Some(dyn_s) = dyn_inner
                    {
                        let aty = self.check_async_block(args[0], Expect::Has(dyn_s))?;
                        self.set_ty(args[0], aty);
                        self.coerce(args[0], aty, inputs[0])?;
                        self.apply_def_projections(def, &generic, expr)?;
                        self.set_res(expr, Res::Def(def));
                        return Ok(*output);
                    }
                }
                let is_variadic = self.world.tys.b(sig) & crate::ty::FN_PTR_VARIADIC != 0;
                if is_variadic {
                    if args.len() < inputs.len() {
                        return type_error(format!("expected at least {} arguments, found {}", inputs.len(), args.len()), expr);
                    }
                    self.check_args_for_def(def, &generic, raw_inputs, &args[..inputs.len()], inputs, expr)?;
                    for &extra in &args[inputs.len()..] {
                        let ety = self.check_expr(extra, Expect::None)?;
                        let es = self.shallow(ety);
                        if self.world.tys.kind(es) == K::IntVar {
                            let _ = self.unify(es, Tys::I32);
                        } else if self.world.tys.kind(es) == K::FloatVar {
                            let _ = self.unify(es, Tys::F64);
                        }
                    }
                } else if args.len() > inputs.len()
                    && self.is_ext(def)
                    && {
                        let p = self.world.path_small(def);
                        p.starts_with("core::arch::") || p.starts_with("core::core_arch::")
                    }
                    && let Some(pkinds) = self.world.param_kinds(def)
                    && pkinds.iter().filter(|&&k| k == 2).count() == args.len() - inputs.len()
                {
                    self.check_args_for_def(def, &generic, raw_inputs, &args[..inputs.len()], inputs, expr)?;
                    let mut cidx = 0usize;
                    for &extra in &args[inputs.len()..] {
                        let ety = self.check_expr(extra, Expect::Has(Tys::I32))?;
                        let _ = self.coerce(extra, ety, Tys::I32);
                        while cidx < pkinds.len() && pkinds[cidx] != 2 {
                            cidx += 1;
                        }
                        if cidx < generic.len() && self.kind_of(generic[cidx]) == K::Var {
                            let val = if self.src.kind(extra) == N::ExprLit {
                                parse_int(self.src.text(self.src.lo(extra))).map(|v| v as u32).unwrap_or(0)
                            } else {
                                0
                            };
                            let cty = self.world.tys.const_int(val);
                            let _ = self.unify(generic[cidx], cty);
                        }
                        cidx += 1;
                    }
                } else {
                    self.check_args_for_def(def, &generic, raw_inputs, args, inputs, expr)?;
                }
                if slice_expect && let Expect::Has(exp_ty) = expect {
                    let snap = self.snapshot();
                    if !self.unify(*output, exp_ty) {
                        self.rollback(snap);
                        self.coerce(expr, *output, exp_ty)?;
                    }
                }
                let parent = self.world.def_parent[def as usize];
                if parent != NONE
                    && self.world.kind(parent) == DefKind::Trait
                    && matches!(self.world.name(def), "from" | "try_from")
                    && generic.len() >= 2
                    && generic.iter().any(|&g| self.has_unresolved(g))
                {
                    let resolved: Vec<Ty> = generic.iter().map(|&g| self.resolve_vars(g)).collect();
                    let _ = self.unify_unique_trait_impl(parent, &resolved);
                }
                self.apply_def_projections(def, &generic, expr)?;
                if let Some(bounds) = self.world.bounds.get(&def).cloned() {
                    for (bty, btrait, bargs) in bounds {
                        if bargs.is_empty() {
                            continue;
                        }
                        let raw_bty = self.world.subst_ty(bty, &generic);
                        let sub_bty = self.resolve_vars(raw_bty);
                        if self.world.name(btrait) == "RangeBounds" && bargs.len() == 1 {
                            if self.world.path_eq(btrait, "core::ops::range::RangeBounds") && self.infer_bound_pair(sub_bty, expr)? {
                                continue;
                            }
                            let raw_targ = self.world.subst_ty(bargs[0], &generic);
                            let sub_targ = self.resolve_vars(raw_targ);
                            if self.world.tys.kind(sub_bty) == K::Adt
                                && matches!(
                                    self.world.name(self.world.tys.a(sub_bty)),
                                    "Range" | "RangeFrom" | "RangeTo" | "RangeInclusive" | "RangeToInclusive"
                                )
                                && self.world.tys.args_of(sub_bty).len() == 1
                            {
                                let elem = self.world.tys.arg(sub_bty, 0);
                                let _ = self.unify(elem, sub_targ);
                                continue;
                            }
                        }
                        if self.world.tys.kind(sub_bty) == K::Param {
                            let mut matches_in_caller: Vec<Vec<Ty>> = Vec::new();
                            let mut cursor = self.t.def;
                            while cursor != NONE {
                                if let Some(cbounds) = self.world.bounds.get(&cursor) {
                                    for (cbty, ctrait, cargs) in cbounds {
                                        if *cbty == sub_bty
                                            && *ctrait == btrait
                                            && cargs.len() == bargs.len()
                                            && !matches_in_caller.contains(cargs)
                                        {
                                            matches_in_caller.push(cargs.clone());
                                        }
                                    }
                                }
                                cursor = self.world.def_parent[cursor as usize];
                                if cursor != NONE && matches!(self.world.kind(cursor), DefKind::Mod | DefKind::Crate) {
                                    break;
                                }
                            }
                            if matches_in_caller.len() == 1 {
                                for (&ca, &ba) in matches_in_caller[0].iter().zip(&bargs) {
                                    let raw_ba = self.world.subst_ty(ba, &generic);
                                    let sub_ba = self.resolve_vars(raw_ba);
                                    let _ = self.unify(sub_ba, ca);
                                }
                            }
                        }
                    }
                }
                let parent = self.world.def_parent[def as usize];
                let out_ty = if parent != NONE && self.world.kind(parent) == DefKind::Trait {
                    let aug = self.augment_trait_alias_ty(parent, &generic, *output, 0);
                    self.resolve_vars(aug)
                } else {
                    self.resolve_vars(*output)
                };
                let args_tuple = self.world.tys.tuple(&generic);
                self.set_res(expr, Res::Def(def));
                self.set_args(expr, args_tuple);
                Ok(out_ty)
            }
            K::FnPtr => {
                let inputs = self.world.tys.args_of(s).to_vec();
                let (output, inputs) = inputs.split_last().expect("output");
                if let Expect::Has(exp_ty) = expect {
                    let snap = self.snapshot();
                    if !self.unify(*output, exp_ty) {
                        self.rollback(snap);
                    }
                }
                let is_variadic = self.world.tys.b(s) & crate::ty::FN_PTR_VARIADIC != 0;
                if is_variadic {
                    if args.len() < inputs.len() {
                        return type_error(format!("expected at least {} arguments, found {}", inputs.len(), args.len()), expr);
                    }
                    self.check_args(&args[..inputs.len()], inputs, expr)?;
                    for &extra in &args[inputs.len()..] {
                        let ety = self.check_expr(extra, Expect::None)?;
                        let es = self.shallow(ety);
                        if self.world.tys.kind(es) == K::IntVar {
                            let _ = self.unify(es, Tys::I32);
                        } else if self.world.tys.kind(es) == K::FloatVar {
                            let _ = self.unify(es, Tys::F64);
                        }
                    }
                } else {
                    self.check_args(args, inputs, expr)?;
                }
                if self.world.tys.b(s) == 1 {
                    self.set_res(expr, Res::Builtin);
                } else if let Res::PrimBytes(which) = self.t.res(callee) {
                    self.set_res(expr, Res::PrimBytes(which));
                } else {
                    self.set_res(expr, Res::FnPtr);
                }
                Ok(*output)
            }
            K::Closure => {
                let id = self.world.tys.a(s);
                let cargs = self.world.tys.args_of(s).to_vec();
                let inputs: Vec<Ty> = self.world.closures[id as usize]
                    .params
                    .iter()
                    .map(|p| self.world.tys.subst(*p, &cargs))
                    .collect();
                let output = self.world.subst_ty(self.world.closures[id as usize].ret, &cargs);
                if self.world.closures[id as usize].kind == ClosureKind::FnMut {
                    self.mark_place_mut_capture(callee);
                }
                self.check_args(args, &inputs, expr)?;
                self.set_res(expr, Res::Closure(id));
                Ok(output)
            }
            K::Param => {
                if let Some((kind, inputs, output)) = self.param_fn_bound(self.t.def, s) {
                    if kind == ClosureKind::FnMut {
                        self.mark_place_mut_capture(callee);
                    }
                    self.check_args(args, &inputs, expr)?;
                    self.set_res(expr, Res::FnTraitCall);
                    Ok(output)
                } else {
                    unsupported("call of a non-fn value (needs Fn traits)", expr)
                }
            }
            K::Ref | K::RefMut => {
                let mut derefs = 1u8;
                let mut inner = self.shallow(self.world.tys.inner(s));
                while self.world.tys.kind(inner).is_ref() {
                    inner = self.shallow(self.world.tys.inner(inner));
                    derefs += 1;
                }
                match self.world.tys.kind(inner) {
                    K::Closure => {
                        let id = self.world.tys.a(inner);
                        let cargs = self.world.tys.args_of(inner).to_vec();
                        let inputs: Vec<Ty> = self.world.closures[id as usize]
                            .params
                            .iter()
                            .map(|p| self.world.tys.subst(*p, &cargs))
                            .collect();
                        let output = self.world.subst_ty(self.world.closures[id as usize].ret, &cargs);
                        self.adj_mut(callee).derefs = derefs;
                        self.check_args(args, &inputs, expr)?;
                        self.set_res(expr, Res::Closure(id));
                        Ok(output)
                    }
                    K::Param => {
                        if let Some((_, inputs, output)) = self.param_fn_bound(self.t.def, inner) {
                            self.adj_mut(callee).derefs = derefs;
                            self.check_args(args, &inputs, expr)?;
                            self.set_res(expr, Res::FnTraitCall);
                            Ok(output)
                        } else {
                            unsupported("call of a non-fn value (needs Fn traits)", expr)
                        }
                    }
                    K::FnPtr => {
                        let inputs = self.world.tys.args_of(inner).to_vec();
                        let (output, inputs) = inputs.split_last().expect("output");
                        self.adj_mut(callee).derefs = derefs;
                        self.check_args(args, inputs, expr)?;
                        self.set_res(expr, Res::FnPtr);
                        Ok(*output)
                    }
                    K::Dyn => {
                        if let Some((_, inputs, output)) = self.world.dyn_fn_sig(self.world.tys.a(inner)) {
                            if derefs > 1 {
                                self.adj_mut(callee).derefs = derefs - 1;
                            }
                            self.check_args(args, &inputs, expr)?;
                            self.set_res(expr, Res::FnTraitCall);
                            Ok(output)
                        } else {
                            unsupported("call of a non-fn value (needs Fn traits)", expr)
                        }
                    }
                    K::Adt => {
                        let zonked = self.zonk(inner);
                        if let Some((target, overloaded)) = self.world.deref_target(zonked) {
                            let d_inner = self.shallow(target);
                            match self.world.tys.kind(d_inner) {
                                K::Dyn => {
                                    if let Some((_, inputs, output)) = self.world.dyn_fn_sig(self.world.tys.a(d_inner)) {
                                        if overloaded {
                                            self.adj_mut(callee).overloaded |= 1 << derefs;
                                        }
                                        self.adj_mut(callee).derefs = derefs + 1;
                                        self.check_args(args, &inputs, expr)?;
                                        self.set_res(expr, Res::FnTraitCall);
                                        return Ok(output);
                                    }
                                }
                                K::Closure => {
                                    let id = self.world.tys.a(d_inner);
                                    let cargs = self.world.tys.args_of(d_inner).to_vec();
                                    let inputs: Vec<Ty> = self.world.closures[id as usize]
                                        .params
                                        .iter()
                                        .map(|p| self.world.tys.subst(*p, &cargs))
                                        .collect();
                                    let output = self.world.subst_ty(self.world.closures[id as usize].ret, &cargs);
                                    if overloaded {
                                        self.adj_mut(callee).overloaded |= 1 << derefs;
                                    }
                                    self.adj_mut(callee).derefs = derefs + 1;
                                    self.check_args(args, &inputs, expr)?;
                                    self.set_res(expr, Res::Closure(id));
                                    return Ok(output);
                                }
                                K::FnPtr => {
                                    let inputs = self.world.tys.args_of(d_inner).to_vec();
                                    let (output, inputs) = inputs.split_last().expect("output");
                                    if overloaded {
                                        self.adj_mut(callee).overloaded |= 1 << derefs;
                                    }
                                    self.adj_mut(callee).derefs = derefs + 1;
                                    self.check_args(args, inputs, expr)?;
                                    self.set_res(expr, Res::FnPtr);
                                    return Ok(*output);
                                }
                                _ => {}
                            }
                        }
                        unsupported("call of a non-fn value (needs Fn traits)", expr)
                    }
                    _ => unsupported("call of a non-fn value (needs Fn traits)", expr),
                }
            }
            K::Adt => {
                if let Some((kind, inputs, output)) = self.opaque_fn_bound(s) {
                    if kind == ClosureKind::FnMut {
                        self.mark_place_mut_capture(callee);
                    }
                    self.check_args(args, &inputs, expr)?;
                    self.set_res(expr, Res::FnTraitCall);
                    return Ok(output);
                }
                let mut cur = self.zonk(s);
                let mut ov_mask = 0u8;
                for step in 0..4u8 {
                    let Some((target, overloaded)) = self.world.deref_target(cur) else {
                        break;
                    };
                    if overloaded {
                        ov_mask |= 1 << step;
                    }
                    let derefs = step + 1;
                    let inner = self.normalize(target);
                    match self.world.tys.kind(inner) {
                        K::Dyn => {
                            if let Some((kind, inputs, output)) = self.world.dyn_fn_sig(self.world.tys.a(inner)) {
                                if kind == ClosureKind::FnOnce && self.world.lang_def("owned_box") == Some(self.world.tys.a(s)) {
                                    self.mark_owned_receiver_capture(callee);
                                }
                                self.adj_mut(callee).overloaded |= ov_mask;
                                self.adj_mut(callee).derefs = derefs;
                                self.check_args(args, &inputs, expr)?;
                                self.set_res(expr, Res::FnTraitCall);
                                return Ok(output);
                            }
                            break;
                        }
                        K::Closure => {
                            let id = self.world.tys.a(inner);
                            let cargs = self.world.tys.args_of(inner).to_vec();
                            let inputs: Vec<Ty> = self.world.closures[id as usize]
                                .params
                                .iter()
                                .map(|p| self.world.tys.subst(*p, &cargs))
                                .collect();
                            let output = self.world.subst_ty(self.world.closures[id as usize].ret, &cargs);
                            self.adj_mut(callee).overloaded |= ov_mask;
                            self.adj_mut(callee).derefs = derefs;
                            self.check_args(args, &inputs, expr)?;
                            self.set_res(expr, Res::Closure(id));
                            return Ok(output);
                        }
                        K::Param => {
                            if let Some((_, inputs, output)) = self.param_fn_bound(self.t.def, inner) {
                                self.adj_mut(callee).overloaded |= ov_mask;
                                self.adj_mut(callee).derefs = derefs;
                                self.check_args(args, &inputs, expr)?;
                                self.set_res(expr, Res::FnTraitCall);
                                return Ok(output);
                            }
                            break;
                        }
                        K::FnPtr => {
                            let inputs = self.world.tys.args_of(inner).to_vec();
                            let (output, inputs) = inputs.split_last().expect("output");
                            self.adj_mut(callee).overloaded |= ov_mask;
                            self.adj_mut(callee).derefs = derefs;
                            self.check_args(args, inputs, expr)?;
                            self.set_res(expr, Res::FnPtr);
                            return Ok(*output);
                        }
                        K::Adt => {
                            cur = self.zonk(inner);
                        }
                        _ => break,
                    }
                }
                unsupported("call of a non-fn value (needs Fn traits)", expr)
            }
            _ => unsupported("call of a non-fn value (needs Fn traits)", expr),
        }
    }

    fn check_mac_call(&mut self, expr: u32, name: &str, args: &[u32], expect: Expect) -> R<Ty> {
        match name {
            "__nr_panic" => {
                if args.len() != 1 {
                    return unsupported("panic macro args", expr);
                }
                let str_ref = self.world.tys.reference(Tys::STR, false);
                let ty = self.check_expr(args[0], Expect::Has(str_ref))?;
                self.coerce(args[0], ty, str_ref)?;
                self.set_res(expr, Res::Mac(0));
                Ok(Tys::NEVER)
            }
            "__nr_panic_fmt" | "__nr_format" | "__nr_print" | "__nr_eprint" => {
                if args.is_empty() {
                    return unsupported("format macro args", expr);
                }
                let str_ref = self.world.tys.reference(Tys::STR, false);
                let ty = self.check_expr(args[0], Expect::Has(str_ref))?;
                self.coerce(args[0], ty, str_ref)?;
                for &arg in &args[1..] {
                    let _ = self.check_expr(arg, Expect::None)?;
                }
                let tag = match name {
                    "__nr_panic_fmt" => 1,
                    "__nr_format" => 2,
                    "__nr_print" => 3,
                    _ => 4,
                };
                self.set_res(expr, Res::Mac(tag));
                match tag {
                    1 => Ok(Tys::NEVER),
                    2 => {
                        let Some(def) = self.world.prelude_def("String", true) else {
                            return unsupported("String prelude type", expr);
                        };
                        Ok(self.world.tys.adt(def, &[]))
                    }
                    _ => Ok(Tys::UNIT),
                }
            }
            "__nr_format_args" => {
                if args.is_empty() {
                    return unsupported("format_args macro args", expr);
                }
                let str_ref = self.world.tys.reference(Tys::STR, false);
                let ty = self.check_expr(args[0], Expect::Has(str_ref))?;
                self.coerce(args[0], ty, str_ref)?;
                for &arg in &args[1..] {
                    let _ = self.check_expr(arg, Expect::None)?;
                }
                let Some(def) = self.world.path_def("core::fmt::Arguments") else {
                    return unsupported("core::fmt::Arguments", expr);
                };
                self.set_res(expr, Res::Mac(10));
                let mut fargs = self.fresh_args(def)?;
                for idx in 1..fargs.len() {
                    if let Some(default) = self.world.param_default(def, idx) {
                        let resolved = self.world.tys.subst(default, &fargs[..idx]);
                        fargs[idx] = resolved;
                    }
                }
                Ok(self.world.tys.adt(def, &fargs))
            }
            "__nr_write" => {
                if args.len() < 2 {
                    return unsupported("write macro args", expr);
                }
                let dst_ty = self.check_expr(args[0], Expect::None)?;
                let str_ref = self.world.tys.reference(Tys::STR, false);
                let ty = self.check_expr(args[1], Expect::Has(str_ref))?;
                self.coerce(args[1], ty, str_ref)?;
                for &arg in &args[2..] {
                    let _ = self.check_expr(arg, Expect::None)?;
                }
                let dst_norm = self.normalize(dst_ty);
                let dst_inner = if self.world.tys.kind(dst_norm).is_ref() {
                    self.normalize(self.world.tys.inner(dst_norm))
                } else {
                    dst_norm
                };
                let dst_inner = if self.world.tys.kind(dst_inner) == K::Adt
                    && self.world.path_eq(self.world.tys.a(dst_inner), "core::cell::RefMut")
                    && let Some(&target) = self.world.tys.args_of(dst_inner).last()
                {
                    target
                } else {
                    dst_inner
                };
                let use_io = if self.world.tys.kind(dst_norm) == K::RefMut && self.world.tys.kind(dst_inner) == K::Slice {
                    self.unify(self.world.tys.inner(dst_inner), Tys::U8)
                } else if let Some(io_trait) = self.world.path_def("std::io::Write") {
                    let has_fmt = self
                        .world
                        .path_def("core::fmt::Write")
                        .is_some_and(|ft| self.implemented(ft, &[dst_inner], 0).unwrap_or(false));
                    !has_fmt && self.implemented(io_trait, &[dst_inner], 0).unwrap_or(false)
                } else {
                    false
                };
                self.set_res(expr, Res::Mac(if use_io { 11 } else { 5 }));
                let Some(result_def) = self.world.prelude_def("Result", true) else {
                    return unsupported("Result prelude type", expr);
                };
                let err_path = if use_io { "std::io::Error" } else { "core::fmt::Error" };
                let Some(err_def) = self.world.path_def(err_path) else {
                    return unsupported(err_path, expr);
                };
                let err_ty = self.world.tys.adt(err_def, &[]);
                Ok(self.world.tys.adt(result_def, &[Tys::UNIT, err_ty]))
            }
            "__nr_tls" => {
                if args.len() != 1 {
                    return unsupported("__nr_tls arity", expr);
                }
                let ret_ty = self.check_callable(args[0], &[], Expect::None)?;
                let Some(lk_def) = self.world.path_def("std::thread::LocalKey") else {
                    return unsupported("std::thread::LocalKey", expr);
                };
                self.set_res(expr, Res::Mac(12));
                Ok(self.world.tys.adt(lk_def, &[ret_ty]))
            }
            "__nr_vec_elem" => {
                if args.len() != 2 {
                    return unsupported("vec repeat args", expr);
                }
                let Some(vec_def) = self.world.prelude_def("Vec", true) else {
                    return unsupported("Vec prelude type", expr);
                };
                let mut vec_args = self.fresh_args(vec_def)?;
                for idx in 1..vec_args.len() {
                    if let Some(default) = self.world.param_default(vec_def, idx) {
                        let resolved = self.world.tys.subst(default, &vec_args[..idx]);
                        vec_args[idx] = resolved;
                    }
                }
                let elem_var = vec_args[0];
                let e = expect.ty();
                if !e.is_none() {
                    let s = self.shallow(e);
                    if self.world.tys.kind(s) == K::Adt && self.world.tys.a(s) == vec_def {
                        let _ = self.unify(elem_var, self.world.tys.arg(s, 0));
                    }
                }
                let elem_ty = self.check_expr(args[0], Expect::Has(elem_var))?;
                self.coerce(args[0], elem_ty, elem_var)?;
                let count_ty = self.check_expr(args[1], Expect::Has(Tys::USIZE))?;
                self.coerce(args[1], count_ty, Tys::USIZE)?;
                self.set_res(expr, Res::Mac(6));
                let vec_ty = self.world.tys.adt(vec_def, &vec_args);
                Ok(vec_ty)
            }
            "__nr_asm" | "__nr_naked_asm" => {
                if args.len() < 2 {
                    return unsupported("__nr_asm args", expr);
                }
                let str_ref = self.world.tys.reference(Tys::STR, false);
                let t0 = self.check_expr(args[0], Expect::Has(str_ref))?;
                self.coerce(args[0], t0, str_ref)?;
                let t1 = self.check_expr(args[1], Expect::Has(str_ref))?;
                self.coerce(args[1], t1, str_ref)?;
                let opts_raw = self.src.text(self.src.lo(args[1]));
                let opts_str = nanorust_syntax::builtin::unescape(opts_raw).unwrap_or_default();
                let is_noreturn = opts_str.split(',').any(|o| o.trim() == "noreturn");
                let mut i = 2usize;
                while i < args.len() {
                    let dt = self.check_expr(args[i], Expect::Has(str_ref))?;
                    self.coerce(args[i], dt, str_ref)?;
                    let desc_raw = self.src.text(self.src.lo(args[i]));
                    let desc = nanorust_syntax::builtin::unescape(desc_raw).unwrap_or_default();
                    let kind = desc.split(':').next().unwrap_or("");
                    i += 1;
                    match kind {
                        "out_wild" | "lateout_wild" => {}
                        "in" | "inout_wild" | "inlateout_wild" | "const" | "sym" => {
                            if i >= args.len() {
                                return unsupported("__nr_asm operand arity", expr);
                            }
                            let _ = self.check_expr(args[i], Expect::None)?;
                            i += 1;
                        }
                        "out" | "lateout" | "inout_same" | "inlateout_same" => {
                            if i >= args.len() {
                                return unsupported("__nr_asm operand arity", expr);
                            }
                            let _ = self.check_expr(args[i], Expect::None)?;
                            self.mark_place_mut_capture(args[i]);
                            i += 1;
                        }
                        "inout_split" | "inlateout_split" => {
                            if i + 1 >= args.len() {
                                return unsupported("__nr_asm operand arity", expr);
                            }
                            let _ = self.check_expr(args[i], Expect::None)?;
                            let _ = self.check_expr(args[i + 1], Expect::None)?;
                            self.mark_place_mut_capture(args[i + 1]);
                            i += 2;
                        }
                        _ => return unsupported("__nr_asm operand kind", expr),
                    }
                }
                let naked = name == "__nr_naked_asm";
                self.set_res(expr, Res::Mac(if naked { 16 } else { 13 }));
                if naked || is_noreturn {
                    self.diverges = true;
                    Ok(Tys::NEVER)
                } else {
                    Ok(Tys::UNIT)
                }
            }
            s if s.strip_prefix("__nanorust_") == Some("write_stdout") => {
                if args.len() != 2 {
                    return unsupported("write_stdout arity", expr);
                }
                let ptr_ty = self.world.tys.ptr(Tys::U8, false);
                let a0 = self.check_expr(args[0], Expect::Has(ptr_ty))?;
                self.coerce(args[0], a0, ptr_ty)?;
                let a1 = self.check_expr(args[1], Expect::Has(Tys::USIZE))?;
                self.coerce(args[1], a1, Tys::USIZE)?;
                self.set_res(expr, Res::Mac(14));
                Ok(Tys::ISIZE)
            }
            s if s.strip_prefix("__nanorust_") == Some("panic_abort") => {
                if !args.is_empty() {
                    return unsupported("panic_abort arity", expr);
                }
                self.set_res(expr, Res::Mac(15));
                self.diverges = true;
                Ok(Tys::NEVER)
            }
            _ => unsupported("unknown builtin macro", expr),
        }
    }

    fn is_open_conversion_trait(&self, trait_def: u32) -> bool {
        matches!(
            self.world.path_small(trait_def).as_str(),
            "core::convert::From" | "core::convert::TryFrom"
        )
    }

    fn assoc_fn_candidates(&mut self, self_ty: Ty, name: u32, path: u32) -> R<Option<(u32, Ty)>> {
        let text = self.world.syms.str(name).to_string();
        let mut out: Vec<(u32, Ty, u32)> = Vec::new();
        if let Some(impls) = self.world.trait_impls_by_method.get(&name) {
            for &imp in impls {
                if let Some(item) = self.world.impl_items.get(&(imp, name))
                    && self.world.kind(*item) == DefKind::AssocFn
                    && let Some(impl_self) = self.world.impl_self.get(&imp)
                {
                    let trait_def = self.world.impl_trait.get(&imp).map(|(trait_def, _)| *trait_def).unwrap_or(NONE);
                    out.push((*item, *impl_self, trait_def));
                }
            }
        }
        if !self.world.ext.recs.is_empty() {
            let candidates = self.world.trait_candidates(self_ty, &text, None);
            for candidate in candidates.iter() {
                if !candidate.from_trait {
                    out.push((candidate.method, candidate.self_ty, candidate.trait_def));
                }
            }
        }
        let mut applicable: Vec<(u32, Ty, u32)> = Vec::new();
        for (def, impl_self, trait_def) in out {
            if applicable.iter().any(|(seen, _, _)| *seen == def) {
                continue;
            }
            let snapshot = self.snapshot();
            let fits = self.method_args(def, impl_self, &None, self_ty)?.is_some();
            self.rollback(snapshot);
            if fits {
                applicable.push((def, impl_self, trait_def));
            }
        }
        if applicable.len() == 1 {
            let (def, impl_self, trait_def) = applicable[0];
            if trait_def != NONE
                && self.is_open_conversion_trait(trait_def)
                && let Some(method) = self.world.trait_method(trait_def, &text)
            {
                return Ok(Some((method, Ty::NONE)));
            }
            return Ok(Some((def, impl_self)));
        }
        if applicable.len() > 1 {
            let trait_def = applicable[0].2;
            if trait_def != NONE
                && applicable.iter().all(|candidate| candidate.2 == trait_def)
                && let Some(method) = self.world.trait_method(trait_def, &text)
            {
                return Ok(Some((method, Ty::NONE)));
            }
            let parent = self.world.def_parent[self.t.def as usize];
            let enclosing_trait = self.world.impl_trait.get(&parent).map(|&(td, _)| td);
            let in_scope: Vec<(u32, Ty, u32)> = applicable
                .iter()
                .copied()
                .filter(|&(_, _, td)| {
                    if td == NONE {
                        return false;
                    }
                    if enclosing_trait == Some(td) || self.local_uses.iter().any(|&(_, d, is_ty)| is_ty && d == td) {
                        return true;
                    }
                    let tpath = self.world.path_small(td);
                    if matches!(
                        tpath.as_str(),
                        "core::convert::From"
                            | "core::convert::Into"
                            | "core::convert::TryFrom"
                            | "core::convert::TryInto"
                            | "core::default::Default"
                            | "core::clone::Clone"
                            | "core::iter::traits::collect::FromIterator"
                            | "core::iter::traits::collect::IntoIterator"
                            | "core::iter::traits::iterator::Iterator"
                            | "core::iter::traits::collect::Extend"
                            | "core::convert::AsRef"
                            | "core::convert::AsMut"
                            | "alloc::string::ToString"
                            | "alloc::borrow::ToOwned"
                            | "core::ops::drop::Drop"
                            | "core::ops::function::Fn"
                            | "core::ops::function::FnMut"
                            | "core::ops::function::FnOnce"
                    ) {
                        return true;
                    }
                    self.module_imports_trait(td)
                })
                .collect();
            if in_scope.len() == 1 {
                let (def, impl_self, td0) = in_scope[0];
                if td0 != NONE
                    && self.is_open_conversion_trait(td0)
                    && let Some(method) = self.world.trait_method(td0, &text)
                {
                    return Ok(Some((method, Ty::NONE)));
                }
                return Ok(Some((def, impl_self)));
            }
            if in_scope.len() > 1 {
                let td0 = in_scope[0].2;
                if td0 != NONE
                    && in_scope.iter().all(|c| c.2 == td0)
                    && let Some(method) = self.world.trait_method(td0, &text)
                {
                    return Ok(Some((method, Ty::NONE)));
                }
            }
        }
        if applicable.is_empty() && !self.world.ext.recs.is_empty() {
            let scope_traits = self.traits_in_scope();
            let mut all_traits: Vec<u32> = scope_traits.to_vec();
            for &(_, def, is_type) in &self.local_uses {
                if is_type && self.world.kind(def) == DefKind::Trait && !all_traits.contains(&def) {
                    all_traits.push(def);
                }
            }
            let mut cur_def = self.t.def;
            while cur_def != NONE {
                if let Some(&(td, _)) = self.world.impl_trait.get(&cur_def) {
                    if !all_traits.contains(&td) {
                        all_traits.push(td);
                    }
                    for (super_def, _) in self.world.supertraits(td, &[self_ty]) {
                        if !all_traits.contains(&super_def) {
                            all_traits.push(super_def);
                        }
                    }
                } else if self.world.kind(cur_def) == DefKind::Trait {
                    if !all_traits.contains(&cur_def) {
                        all_traits.push(cur_def);
                    }
                    for (super_def, _) in self.world.supertraits(cur_def, &[self_ty]) {
                        if !all_traits.contains(&super_def) {
                            all_traits.push(super_def);
                        }
                    }
                }
                cur_def = self.world.def_parent[cur_def as usize];
                if cur_def != NONE && matches!(self.world.kind(cur_def), DefKind::Mod | DefKind::Crate) {
                    break;
                }
            }
            let mut found = Vec::new();
            for &trait_def in all_traits.iter() {
                let Some(method) = self.world.trait_method(trait_def, &text) else {
                    continue;
                };
                if self.implemented(trait_def, &[self_ty], 0)? {
                    found.push((method, None));
                } else if self.pending_assoc_impl(trait_def, self_ty)? {
                    found.push((method, Some(trait_def)));
                } else if self.world.tys.kind(self_ty) == K::Adt && self.has_unresolved(self_ty) {
                    for &imp in &*self.world.trait_impls_for_owned(trait_def, self_ty) {
                        let Some(&pattern) = self.world.impl_self.get(&imp) else { continue };
                        if self.world.tys.kind(pattern) == K::Adt
                            && self.world.tys.a(pattern) == self.world.tys.a(self_ty)
                            && self.inherent_item_fits(imp, pattern, self_ty)?
                        {
                            found.push((method, Some(trait_def)));
                            break;
                        }
                    }
                }
            }
            found.sort();
            found.dedup();
            if let [(method, deferred)] = found.as_slice() {
                if let Some(trait_def) = *deferred {
                    self.deferred_bounds.push(DeferredBound::Associated {
                        path,
                        trait_def,
                        receiver: self_ty,
                    });
                }
                return Ok(Some((*method, Ty::NONE)));
            }
        }
        Ok(None)
    }

    fn pending_assoc_impl(&mut self, trait_def: u32, self_ty: Ty) -> R<bool> {
        if self.world.tys.kind(self_ty) != K::Adt || !self.world.tys.has_infer(self_ty) || self.is_ext(trait_def) {
            return Ok(false);
        }
        for &imp in &*self.world.trait_impls_for_owned(trait_def, self_ty) {
            let Some(&pattern) = self.world.impl_self.get(&imp) else { continue };
            if self.world.tys.kind(pattern) != K::Adt || self.world.tys.a(pattern) != self.world.tys.a(self_ty) {
                continue;
            }
            let snapshot = self.snapshot();
            let generic = self.fresh_args(imp)?;
            let pattern = self.world.subst_ty(pattern, &generic);
            let fits = self.unify(pattern, self_ty);
            self.rollback(snapshot);
            if fits {
                return Ok(true);
            }
        }
        Ok(false)
    }

    fn method_args(&mut self, method: u32, impl_self: Ty, prefix: &Option<Vec<Ty>>, s: Ty) -> R<Option<Vec<Ty>>> {
        match prefix {
            None => {
                let generic = self.fresh_args(method)?;
                let impl_self = self.world.tys.subst(impl_self, &generic);
                Ok(if self.unify(impl_self, s) { Some(generic) } else { None })
            }
            Some(prefix) => {
                let impl_def = self.world.def_parent[method as usize];
                let _ = impl_def;
                let total = self.world.def_params[method as usize] as usize;
                let mut generic: Vec<Ty> = if impl_self.is_none() {
                    prefix.clone()
                } else {
                    let impl_vars: Vec<Ty> = (0..32).map(|_| self.fresh(K::Var)).collect();
                    let self_ty = self.world.tys.subst(impl_self, &impl_vars);
                    if !self.unify(self_ty, s) {
                        return Ok(None);
                    }
                    prefix.iter().map(|ty| self.world.tys.subst(*ty, &impl_vars)).collect()
                };
                if generic.len() > total {
                    return unsupported("trait default method generics", NONE);
                }
                self.fill_method_args_into(method, generic.len(), &mut generic)?;
                Ok(Some(generic))
            }
        }
    }

    fn overloaded_cmp(&mut self, expr: u32, lang_key: &'static str, trait_path: &'static str, name: &'static str, l: Ty, r: Ty) -> R<Ty> {
        if self.kind_of(l) == K::Tuple && self.kind_of(r) == K::Tuple && (self.has_unresolved(l) || self.has_unresolved(r)) {
            let snap = self.snapshot();
            if !self.unify(l, r) {
                self.rollback(snap);
            }
        }
        if matches!(name, "eq" | "ne") && (self.has_unresolved(l) || self.has_unresolved(r)) {
            let mut ul = self.shallow(l);
            while self.world.tys.kind(ul).is_ref() {
                ul = self.shallow(self.world.tys.inner(ul));
            }
            let mut ur = self.shallow(r);
            while self.world.tys.kind(ur).is_ref() {
                ur = self.shallow(self.world.tys.inner(ur));
            }
            if self.world.tys.kind(ul) == K::Adt
                && self.world.tys.kind(ur) == K::Adt
                && self.world.tys.a(ul) == self.world.tys.a(ur)
                && self.world.prelude_def("Option", true) == Some(self.world.tys.a(ul))
            {
                let snap = self.snapshot();
                if !self.unify(ul, ur) {
                    self.rollback(snap);
                }
            }
            let vec_def = self.world.prelude_def("Vec", true);
            let seq_elem = |w: &World, t: Ty| -> Option<Ty> {
                match w.tys.kind(t) {
                    K::Slice | K::Array => Some(w.tys.inner(t)),
                    K::Adt if Some(w.tys.a(t)) == vec_def && !w.tys.args_of(t).is_empty() => Some(w.tys.arg(t, 0)),
                    _ => None,
                }
            };
            if let (Some(el), Some(er)) = (seq_elem(self.world, ul), seq_elem(self.world, ur))
                && (self.has_unresolved(el) || self.has_unresolved(er))
            {
                let snap = self.snapshot();
                if !self.unify(el, er) {
                    self.rollback(snap);
                }
            }
            if self.world.tys.kind(ul) == K::Adt
                && self.world.tys.kind(ur) == K::Adt
                && self.world.tys.a(ul) == self.world.tys.a(ur)
                && (self.world.prelude_def("Option", true) == Some(self.world.tys.a(ul))
                    || self.world.prelude_def("Result", true) == Some(self.world.tys.a(ul)))
            {
                let al = self.world.tys.args_of(ul).to_vec();
                let ar = self.world.tys.args_of(ur).to_vec();
                if al.len() == ar.len() {
                    let snap = self.snapshot();
                    let mut ok = true;
                    for (a, b) in al.into_iter().zip(ar) {
                        if !self.unify(a, b) {
                            ok = false;
                            break;
                        }
                    }
                    if !ok {
                        self.rollback(snap);
                    }
                }
            }
        }
        let lz = self.zonk(l);
        let rz = self.zonk(r);
        if self.has_unresolved(lz) || self.has_unresolved(rz) {
            self.deferred_cmps.push((expr, lang_key, trait_path, name, l, r));
            return Ok(Tys::BOOL);
        }
        self.overloaded_cmp_now(expr, lang_key, trait_path, name, lz, rz)
    }

    fn overloaded_cmp_now(&mut self, expr: u32, lang_key: &str, trait_path: &str, name: &str, l: Ty, r: Ty) -> R<Ty> {
        let Some(trait_hash) = self
            .world
            .ext
            .lang
            .get(lang_key)
            .copied()
            .or_else(|| self.world.trait_hash_of(trait_path))
        else {
            return unsupported("PartialEq or PartialOrd lang item", expr);
        };
        let ls = self.shallow(l);
        if let Some(trait_def) = self.world.def_for_hash(trait_hash) {
            let sym = self.sym(name);
            let mut cur_l = ls;
            let mut cur_r = self.shallow(r);
            let mut peeled = 0u8;
            loop {
                let mut local_picks = Vec::new();
                for &imp in &*self.world.trait_impls_for_owned(trait_def, cur_l) {
                    let Some(impl_self) = self.world.impl_self.get(&imp).copied() else {
                        continue;
                    };
                    let snapshot = self.snapshot();
                    let generic = self.fresh_args(imp)?;
                    let pat = self.world.tys.subst(impl_self, &generic);
                    let rhs = self
                        .world
                        .impl_trait
                        .get(&imp)
                        .and_then(|(_, args)| args.first().copied())
                        .map(|a| self.world.tys.subst(a, &generic))
                        .unwrap_or(pat);
                    let fits = self.unify(pat, cur_l) && self.unify(rhs, cur_r);
                    self.rollback(snapshot);
                    if fits {
                        let method = self
                            .world
                            .impl_items
                            .get(&(imp, sym))
                            .copied()
                            .or_else(|| self.world.trait_method(trait_def, name));
                        if let Some(method) = method {
                            local_picks.push((imp, method, impl_self));
                        }
                    }
                }
                if local_picks.len() == 1 {
                    if peeled > 0 {
                        let children = self.src.children(expr);
                        self.adj_mut(children[0]).derefs += peeled;
                        self.adj_mut(children[1]).derefs += peeled;
                    }
                    let (imp, method, impl_self) = local_picks.pop().expect("one local cmp");
                    let is_trait_default = self.world.def_parent[method as usize] == trait_def;
                    let generic = if is_trait_default {
                        vec![cur_l, cur_r]
                    } else {
                        let g = self.fresh_args(imp)?;
                        let pat = self.world.tys.subst(impl_self, &g);
                        let _ = self.unify(pat, cur_l);
                        if let Some((_, targs)) = self.world.impl_trait.get(&imp).cloned()
                            && let Some(&rhs_pat) = targs.first()
                        {
                            let rhs_sub = self.world.tys.subst(rhs_pat, &g);
                            let _ = self.unify(rhs_sub, cur_r);
                        }
                        g
                    };
                    let tuple = self.world.tys.tuple(&generic);
                    self.set_res(expr, Res::Def(method));
                    self.set_args(expr, tuple);
                    return Ok(Tys::BOOL);
                }
                if self.world.tys.kind(cur_l).is_ref() && self.world.tys.kind(cur_r).is_ref() && peeled < 8 {
                    cur_l = self.shallow(self.world.tys.inner(cur_l));
                    cur_r = self.shallow(self.world.tys.inner(cur_r));
                    peeled += 1;
                } else {
                    break;
                }
            }
        }
        if matches!(name, "eq" | "ne") {
            let strip_ref = |w: &World, mut t: Ty| -> Ty {
                while w.tys.kind(t).is_ref() {
                    t = w.tys.inner(t);
                }
                t
            };
            let ul = strip_ref(self.world, ls);
            let ur = strip_ref(self.world, r);
            let vec_def = self.world.prelude_def("Vec", true);
            let slice_like = |w: &World, t: Ty| -> Option<(bool, Ty)> {
                match w.tys.kind(t) {
                    K::Slice => Some((false, w.tys.inner(t))),
                    K::Array => Some((false, w.tys.inner(t))),
                    K::Adt if Some(w.tys.a(t)) == vec_def && !w.tys.args_of(t).is_empty() => Some((true, w.tys.arg(t, 0))),
                    _ => None,
                }
            };
            if let (Some((lv, el)), Some((rv, er))) = (slice_like(self.world, ul), slice_like(self.world, ur))
                && (lv || rv || self.world.tys.kind(ul) == K::Slice || self.world.tys.kind(ur) == K::Slice)
            {
                let ek = self.world.tys.kind(el);
                if (ek.is_int() || matches!(ek, K::Bool | K::Char)) && self.unify(el, er) {
                    self.set_res(expr, Res::SliceEq(name == "ne"));
                    return Ok(Tys::BOOL);
                }
            }
        }
        let mut applicable = Vec::new();
        for blanket in [false, true] {
            if blanket && !applicable.is_empty() {
                break;
            }
            let candidates = self.world.trait_candidates_keyed(ls, name, Some(trait_hash), blanket);
            for candidate in candidates.iter() {
                let prefix = if candidate.from_trait {
                    let mut prefix = vec![candidate.self_ty];
                    prefix.extend(candidate.trait_args.iter().skip(1).copied());
                    Some(prefix)
                } else {
                    None
                };
                let snapshot = self.snapshot();
                let fits = match self.method_args(candidate.method, candidate.self_ty, &prefix, ls)? {
                    Some(generic) => {
                        let rhs = if candidate.from_trait {
                            generic.get(1).copied()
                        } else {
                            candidate.trait_args.get(1).map(|arg| self.world.tys.subst(*arg, &generic))
                        };
                        rhs.is_some_and(|rhs| self.unify(rhs, r))
                    }
                    None => false,
                };
                self.rollback(snapshot);
                if fits {
                    let dup = applicable.iter().any(|(prev, _): &(crate::deps::TraitCandidate, Option<Vec<Ty>>)| {
                        prev.method == candidate.method && prev.self_ty == candidate.self_ty && prev.trait_args == candidate.trait_args
                    });
                    if !dup {
                        applicable.push((candidate.clone(), prefix));
                    }
                }
            }
        }
        if applicable.len() > 1 && applicable.iter().any(|(c, _)| !c.from_trait) {
            applicable.retain(|(c, _)| !c.from_trait);
        }
        if applicable.len() > 1 {
            let mut filtered = Vec::new();
            for (cand, pref) in &applicable {
                let mut ok = true;
                if cand.impl_rec != (u16::MAX, NONE)
                    && let Some(preds) = self.world.impl_trait_preds(cand.impl_rec.0, cand.impl_rec.1)
                    && !preds.is_empty()
                    && let Some(self_args) = self.world.impl_self_and_args(cand.impl_rec.0, cand.impl_rec.1)
                {
                    let (imp_def, impl_self, ref impl_args) = *self_args;
                    let snap = self.snapshot();
                    let impl_generic = self.fresh_args(imp_def)?;
                    let sub_self = self.world.tys.subst(impl_self, &impl_generic);
                    let _ = self.unify(sub_self, ls);
                    if let Some(&rhs_arg) = impl_args.get(1) {
                        let sub_rhs = self.world.tys.subst(rhs_arg, &impl_generic);
                        let _ = self.unify(sub_rhs, r);
                    }
                    for &(p_trait_hash, ref p_args) in preds.iter() {
                        if [
                            "sized",
                            "meta_sized",
                            "pointee_sized",
                            "send",
                            "sync",
                            "unpin",
                            "freeze",
                            "destruct",
                        ]
                        .iter()
                        .any(|lang| self.world.ext.lang.get(*lang) == Some(&p_trait_hash))
                        {
                            continue;
                        }
                        let Some(p_trait) = self.world.def_for_hash(p_trait_hash) else {
                            continue;
                        };
                        let sub: Vec<Ty> = p_args
                            .iter()
                            .map(|a| {
                                let s = self.world.tys.subst(*a, &impl_generic);
                                self.zonk(s)
                            })
                            .collect();
                        if !self.implemented(p_trait, &sub, 1)? {
                            ok = false;
                            break;
                        }
                    }
                    self.rollback(snap);
                }
                if ok {
                    filtered.push((cand.clone(), pref.clone()));
                }
            }
            if !filtered.is_empty() {
                applicable = filtered;
            }
        }
        if applicable.len() > 1 {
            let non_blanket: Vec<_> = applicable
                .iter()
                .filter(|(c, _)| {
                    let sk = self.world.tys.kind(c.self_ty);
                    sk != K::Param && !(sk.is_ref() && self.world.tys.kind(self.world.tys.inner(c.self_ty)) == K::Param)
                })
                .cloned()
                .collect();
            if non_blanket.len() == 1 {
                applicable = non_blanket;
            }
        }
        if applicable.len() > 1 {
            let mut best: Option<usize> = None;
            let mut binds = Vec::new();
            for i in 0..applicable.len() {
                let mut dominates_all = true;
                for j in 0..applicable.len() {
                    if i == j {
                        continue;
                    }
                    let (ci, _) = &applicable[i];
                    let (cj, _) = &applicable[j];
                    let ri = ci.trait_args.get(1).copied().unwrap_or(ci.self_ty);
                    let rj = cj.trait_args.get(1).copied().unwrap_or(cj.self_ty);
                    binds.clear();
                    let j_covers_i = self.world.match_ty(cj.self_ty, ci.self_ty, &mut binds) && self.world.match_ty(rj, ri, &mut binds);
                    binds.clear();
                    let i_covers_j = self.world.match_ty(ci.self_ty, cj.self_ty, &mut binds) && self.world.match_ty(ri, rj, &mut binds);
                    if !(j_covers_i && !i_covers_j) {
                        dominates_all = false;
                        break;
                    }
                }
                if dominates_all {
                    best = Some(i);
                    break;
                }
            }
            if let Some(idx) = best {
                let winner = applicable.swap_remove(idx);
                applicable.clear();
                applicable.push(winner);
            } else if applicable.iter().all(|(c, _)| c.method == applicable[0].0.method) {
                applicable.truncate(1);
            } else {
                let lk = self.world.tys.kind(ls);
                let rk = self.world.tys.kind(r);
                let rk_arr = matches!(rk, K::Array | K::ArrayConst);
                let exact_matches: Vec<_> = applicable
                    .iter()
                    .filter(|(c, _)| {
                        let sk = self.world.tys.kind(c.self_ty);
                        let ck_r = c.trait_args.get(1).copied().map(|t| self.world.tys.kind(t)).unwrap_or(sk);
                        let l_ok = sk == lk;
                        let r_ok = ck_r == rk || (rk_arr && matches!(ck_r, K::Array | K::ArrayConst));
                        l_ok && r_ok
                    })
                    .cloned()
                    .collect();
                if exact_matches.len() == 1 {
                    applicable = exact_matches;
                } else if !exact_matches.is_empty() && lk == K::Slice && rk == K::Slice {
                    applicable = vec![exact_matches[0].clone()];
                }
            }
        }
        if applicable.len() != 1
            && matches!(self.world.tys.kind(ls), K::Param | K::Alias)
            && let Some(trait_def) = self.world.def_for_hash(trait_hash)
            && {
                let snap = self.snapshot();
                if self.unify(ls, r) {
                    true
                } else {
                    self.rollback(snap);
                    self.implemented(trait_def, &[ls, r], 0)?
                }
            }
            && let Some(method) = self.world.trait_method(trait_def, name)
        {
            let tuple = self.world.tys.tuple(&[ls, r]);
            self.set_res(expr, Res::Def(method));
            self.set_args(expr, tuple);
            return Ok(Tys::BOOL);
        }
        if applicable.is_empty()
            && (name == "ne" || self.world.tys.has_param(r))
            && let Some(trait_def) = self.world.def_for_hash(trait_hash)
            && self.implemented(trait_def, &[ls, r], 0)?
            && let Some(method) = self.world.trait_method(trait_def, name)
        {
            let tuple = self.world.tys.tuple(&[ls, r]);
            self.set_res(expr, Res::Def(method));
            self.set_args(expr, tuple);
            return Ok(Tys::BOOL);
        }
        if applicable.is_empty() {
            let strip_ref = |w: &World, mut t: Ty| {
                while w.tys.kind(t).is_ref() {
                    t = w.tys.inner(t);
                }
                t
            };
            let ul = strip_ref(self.world, ls);
            let ur = strip_ref(self.world, r);
            let vec_def = self.world.prelude_def("Vec", true);
            let slice_like = |w: &World, t: Ty| -> Option<(bool, Ty)> {
                match w.tys.kind(t) {
                    K::Slice | K::Array => Some((false, w.tys.inner(t))),
                    K::Adt if Some(w.tys.a(t)) == vec_def && !w.tys.args_of(t).is_empty() => Some((true, w.tys.arg(t, 0))),
                    _ => None,
                }
            };
            if let (Some((lv, el)), Some((rv, er))) = (slice_like(self.world, ul), slice_like(self.world, ur))
                && (lv || rv || self.world.tys.kind(ul) == K::Slice || self.world.tys.kind(ur) == K::Slice)
                && self.world.tys.kind(el) == K::Adt
            {
                let adt = self.world.tys.a(el);
                self.world.load_adt(adt);
                let is_scalar_newtype = (self.world.kind(adt) == DefKind::Struct && self.world.def_fields[adt as usize].len() == 1 && {
                    let fty = self.world.def_fields[adt as usize][0].ty;
                    let fk = self.world.tys.kind(fty);
                    fk.is_int() || matches!(fk, K::Bool | K::Char)
                }) || (self.world.kind(adt) == DefKind::Enum
                    && !self.world.def_variants[adt as usize].is_empty()
                    && self.world.def_variants[adt as usize]
                        .iter()
                        .all(|&v| self.world.def_fields[v as usize].is_empty()));
                if is_scalar_newtype
                    && self.unify(el, er)
                    && let Some(trait_def) = self.world.def_for_hash(trait_hash)
                    && self.implemented(trait_def, &[el, er], 0)?
                {
                    self.set_res(expr, Res::SliceEq(name == "ne"));
                    return Ok(Tys::BOOL);
                }
            }
        }
        if applicable.len() != 1 {
            return unsupported("PartialEq impl not unique", expr);
        }
        let (candidate, prefix) = applicable.pop().expect("one impl");
        let Some(generic) = self.method_args(candidate.method, candidate.self_ty, &prefix, ls)? else {
            return unsupported("PartialEq impl", expr);
        };
        let rhs = if candidate.from_trait {
            generic[1]
        } else {
            self.world.tys.subst(candidate.trait_args[1], &generic)
        };
        if !self.unify(rhs, r) {
            return unsupported("PartialEq rhs", expr);
        }
        let tuple = self.world.tys.tuple(&generic);
        self.set_res(expr, Res::Def(candidate.method));
        self.set_args(expr, tuple);
        Ok(Tys::BOOL)
    }

    #[inline]
    fn snapshot(&self) -> (usize, usize, usize, usize, usize, usize, usize) {
        (
            self.var_trail.len(),
            self.var_parent.len(),
            self.borrowed_vec_extends.len(),
            self.deferred_collects.len(),
            self.deferred_bounds.len(),
            self.deferred_coercions.len(),
            self.deferred_projections.len(),
        )
    }

    #[inline(always)]
    fn rollback(&mut self, snapshot: (usize, usize, usize, usize, usize, usize, usize)) {
        self.deferred_projections.truncate(snapshot.6);
        self.deferred_coercions.truncate(snapshot.5);
        self.deferred_bounds.truncate(snapshot.4);
        self.deferred_collects.truncate(snapshot.3);
        self.borrowed_vec_extends.truncate(snapshot.2);
        if self.var_trail.len() > snapshot.0 {
            for &(var, parent, value, kind) in self.var_trail[snapshot.0..].iter().rev() {
                if (var as usize) < snapshot.1 {
                    self.var_parent[var as usize] = parent;
                    self.var_value[var as usize] = value;
                    self.var_kind[var as usize] = kind;
                }
            }
            self.var_trail.truncate(snapshot.0);
        }
        if self.var_parent.len() > snapshot.1 {
            self.var_parent.truncate(snapshot.1);
            self.var_value.truncate(snapshot.1);
            self.var_kind.truncate(snapshot.1);
        }
    }

    fn unify_range_intvar(&mut self, ty: Ty) {
        let s = self.shallow(ty);
        if self.world.tys.kind(s) != K::Adt {
            return;
        }
        let def = self.world.tys.a(s);
        let is_range = ["Range", "RangeFrom", "RangeTo", "RangeToInclusive", "RangeInclusive"]
            .iter()
            .any(|lang| self.world.lang_def(lang) == Some(def));
        if is_range && self.world.tys.args_of(s).len() == 1 {
            let inner = self.world.tys.arg(s, 0);
            if matches!(self.kind_of(inner), K::IntVar | K::Var) {
                self.unify(inner, Tys::USIZE);
            }
        }
    }

    fn is_usize_range_ty(&mut self, ty: Ty) -> bool {
        if self.world.tys.kind(ty) != K::Adt {
            return false;
        }
        let def = self.world.tys.a(ty);
        if self.world.lang_def("RangeFull") == Some(def) {
            return true;
        }
        let mut is_range = false;
        for lang in ["Range", "RangeFrom", "RangeTo", "RangeToInclusive", "RangeInclusive"] {
            if self.world.lang_def(lang) == Some(def) {
                is_range = true;
                break;
            }
        }
        is_range && self.world.tys.args_of(ty).len() == 1 && self.world.tys.arg(ty, 0) == Tys::USIZE
    }

    fn infer_bound_pair(&mut self, tuple: Ty, node: u32) -> R<bool> {
        if self.world.tys.kind(tuple) != K::Tuple {
            return Ok(false);
        }
        let &[start, end] = self.world.tys.args_of(tuple) else {
            return Ok(false);
        };
        if ![start, end]
            .into_iter()
            .all(|ty| self.world.tys.kind(ty) == K::Adt && self.world.path_eq(self.world.tys.a(ty), "core::ops::range::Bound"))
        {
            return Ok(false);
        }
        if !self.unify(start, end) {
            return self.mismatch(node, start, end);
        }
        Ok(true)
    }

    fn infer_method_bounds(&mut self, method: u32, generic: &[Ty], node: u32) -> R<()> {
        self.world.load_ext_bounds_meta(method);
        let Some(bounds) = self.world.bounds.get(&method).cloned() else {
            return Ok(());
        };
        for (raw, trait_def, args) in bounds {
            let &[arg] = args.as_slice() else { continue };
            let actual = self.world.tys.subst(raw, generic);
            let actual = self.resolve_vars(actual);
            let arg = self.world.tys.subst(arg, generic);
            let arg = self.resolve_vars(arg);
            if self.world.path_eq(trait_def, "core::ops::range::RangeBounds") && self.infer_bound_pair(actual, node)? {
                continue;
            }
            if self.world.tys.kind(actual) == K::Param
                && self.world.tys.kind(arg) == K::Var
                && self.world.path_eq(trait_def, "core::ops::range::RangeBounds")
            {
                let mut visible = self
                    .param_bounds(actual)
                    .into_iter()
                    .filter(|(td, prefix)| *td == trait_def && prefix.len() == 2);
                if let Some((_, prefix)) = visible.next()
                    && visible.next().is_none()
                {
                    self.unify(arg, prefix[1]);
                }
                continue;
            }
            if self.world.tys.kind(actual) != K::Adt {
                continue;
            }
            if self.has_unresolved(arg) {
                if !self.has_unresolved(actual) && self.world.tys.kind(arg) == K::Var {
                    self.unify_unique_trait_impl(trait_def, &[actual, arg])?;
                }
                continue;
            }
            let imp = if !self.is_ext(trait_def) {
                let candidates = self.world.trait_impls_for_owned(trait_def, actual);
                let &[imp] = &*candidates else { continue };
                imp
            } else {
                let adt_def = self.world.tys.a(actual);
                let mut found: Option<u32> = None;
                let mut ambiguous = false;
                for (&cand, &(tr, _)) in self.world.impl_trait.iter() {
                    if tr != trait_def {
                        continue;
                    }
                    let Some(&pat) = self.world.impl_self.get(&cand) else {
                        continue;
                    };
                    if self.world.tys.kind(pat) == K::Adt
                        && (self.world.tys.a(pat) == adt_def || self.world.ext_defs_same_path(self.world.tys.a(pat), adt_def))
                    {
                        if found.is_some() {
                            ambiguous = true;
                            break;
                        }
                        found = Some(cand);
                    }
                }
                if ambiguous {
                    continue;
                }
                let Some(imp) = found else { continue };
                imp
            };
            let Some(&pattern) = self.world.impl_self.get(&imp) else { continue };
            let Some((_, impl_args)) = self.world.impl_trait.get(&imp) else {
                continue;
            };
            let &[impl_arg] = impl_args.as_slice() else { continue };
            let mut binds = Vec::new();
            if !self.world.match_ty(pattern, actual, &mut binds) || !self.world.match_ty(impl_arg, arg, &mut binds) {
                continue;
            }
            self.world.load_ext_bounds_meta(imp);
            let Some(predicates) = self.world.bounds.get(&imp).cloned() else {
                continue;
            };
            for (bound_ty, callable, parts) in predicates {
                if self.fn_trait_kind(callable).is_none() || self.world.tys.kind(bound_ty) != K::Param {
                    continue;
                }
                let Some(&function) = binds.get(self.world.tys.a(bound_ty) as usize) else {
                    continue;
                };
                let &[inputs, _] = parts.as_slice() else { continue };
                if function.is_none() || self.world.tys.kind(function) != K::FnDef || self.world.tys.kind(inputs) != K::Tuple {
                    continue;
                }
                let sig = self.world.ext_def_ty(self.world.tys.a(function));
                if sig.is_none() || self.world.tys.kind(sig) != K::FnPtr {
                    continue;
                }
                let fargs = self.world.tys.args_small(function);
                let sig = self.world.subst_ty(sig, &fargs);
                let signature = self.world.tys.args_small(sig);
                let Some((_, params)) = signature.split_last() else { continue };
                let found = self.world.tys.tuple(params);
                let mut substitutions = self.fresh_args(imp)?;
                for (slot, &ty) in substitutions.iter_mut().zip(&binds) {
                    if !ty.is_none() {
                        *slot = ty;
                    }
                }
                let expected = self.world.tys.subst(inputs, &substitutions);
                if !self.unify(expected, found) {
                    return self.mismatch(node, expected, found);
                }
            }
        }
        Ok(())
    }

    fn materialize_collect(&mut self, expr: u32, target: Ty, item: Ty) -> R<()> {
        let Some(iterator) = self.world.lang_def("iterator") else {
            return unsupported("Iterator lang item", expr);
        };
        let chain = self.t.iter_chains.remove(&expr).expect("deferred iterator chain");
        let receiver = self
            .src
            .children(expr)
            .into_iter()
            .find(|&c| self.src.kind(c) != N::Attr)
            .expect("collect receiver");
        let (base, stages) = self.peel_iter_stages(receiver);
        assert_eq!(base, chain.base);
        assert_eq!(stages.len(), chain.stages.len());
        if chain.builtin_base || chain.into_iter_def != NONE {
            return unsupported("collect on non-iterator", expr);
        }
        let mut current = chain.base_iter_ty;
        for ((name, _, node), stage) in stages.into_iter().zip(chain.stages) {
            let Some(method) = self.world.trait_method(iterator, &name) else {
                return unsupported("iterator adapter", node);
            };
            let generic = self.fill_method_args(method, &[current])?;
            let args = match stage {
                IterStage::Map(f, out) | IterStage::FilterMap(f, _, out) => vec![out, self.t.ty(f)],
                IterStage::Filter(f) | IterStage::TakeWhile(f) | IterStage::SkipWhile(f) | IterStage::Inspect(f) => vec![self.t.ty(f)],
                IterStage::Cloned(item, _) | IterStage::Copied(item) => vec![item],
                IterStage::Enumerate | IterStage::Take(_) | IterStage::Skip(_) => Vec::new(),
            };
            self.apply_method_args(method, &generic, &args, node)?;
            if let Some(ga) = self.src.children(node).into_iter().find(|&c| self.src.kind(c) == N::GenericArgs) {
                let explicit = self.lower_generic_args(ga)?;
                self.apply_method_args(method, &generic, &explicit, ga)?;
            }
            let sig = self.world.ext_def_ty(method);
            let sig = self.world.subst_ty(sig, &generic);
            let Some(&output) = self.world.tys.args_of(sig).last() else {
                return unsupported("iterator adapter signature", node);
            };
            current = self.resolve_vars(output);
            let tuple = self.world.tys.tuple(&generic);
            self.set_ty(node, current);
            self.set_args(node, tuple);
            self.set_res(node, Res::Def(method));
        }
        if self.world.tys.kind(target) == K::Adt && self.is_ext(self.world.tys.a(target)) {
            let tpath = self.world.path_small(self.world.tys.a(target));
            if !tpath.starts_with("core::")
                && !tpath.starts_with("alloc::")
                && !tpath.starts_with("std::")
                && let Some(from_iter) = self.world.prelude_def("FromIterator", true)
                && let Some(from_iter_fn) = self.world.trait_method(from_iter, "from_iter")
                && let Some((impl_fn, impl_args)) = self.world.resolve_trait_call(from_iter_fn, &[target, item, current])
            {
                let args = self.world.tys.tuple(&impl_args);
                self.set_args(expr, args);
                self.set_res(expr, Res::Def(impl_fn));
                return Ok(());
            }
        }
        let Some(collect) = self.world.trait_method(iterator, "collect") else {
            return unsupported("Iterator::collect", expr);
        };
        let args = self.world.tys.tuple(&[current, target]);
        self.set_args(expr, args);
        self.set_res(expr, Res::Def(collect));
        Ok(())
    }

    fn local_collect_item(&mut self, target: Ty) -> Option<Ty> {
        if matches!(self.world.tys.kind(target), K::Param | K::Alias) {
            let from_iter = self.world.prelude_def("FromIterator", true)?;
            let mut items = self
                .param_bounds(target)
                .into_iter()
                .filter(|(bound, args)| *bound == from_iter && args.len() == 2)
                .map(|(_, args)| args[1]);
            let first = items.next()?;
            if items.any(|other| other != first) {
                return None;
            }
            return Some(first);
        }
        if self.world.tys.kind(target) != K::Adt || self.is_ext(self.world.tys.a(target)) {
            return None;
        }
        let from_iter = self.world.prelude_def("FromIterator", true)?;
        let candidates = self.world.trait_impls_for_owned(from_iter, target);
        let &[imp] = &*candidates else { return None };
        let pattern = *self.world.impl_self.get(&imp)?;
        let mut binds = Vec::new();
        if !self.world.match_ty(pattern, target, &mut binds)
            || binds.len() != self.world.def_params[imp as usize] as usize
            || binds.iter().any(|t| t.is_none())
        {
            return None;
        }
        let (_, args) = self.world.impl_trait.get(&imp)?;
        let &[item] = args.as_slice() else { return None };
        Some(self.world.tys.subst(item, &binds))
    }

    fn wrapped_collect_item(&mut self, target: Ty) -> Option<Ty> {
        let wrapper = self.world.tys.a(target);
        let (collection, error) = match *self.world.tys.args_small(target) {
            [some] if self.world.prelude_def("Option", true) == Some(wrapper) => (some, None),
            [ok, err] if self.world.prelude_def("Result", true) == Some(wrapper) => (ok, Some(err)),
            _ => return None,
        };
        let collection = self.normalize(collection);
        let elem = match self.world.tys.kind(collection) {
            K::Adt if self.world.prelude_def("Vec", true) == Some(self.world.tys.a(collection)) => {
                self.world.tys.args_of(collection).first().copied()?
            }
            K::Param | K::Alias => self.local_collect_item(collection)?,
            _ => return None,
        };
        Some(match error {
            Some(err) => self.world.tys.adt(wrapper, &[elem, err]),
            None => self.world.tys.adt(wrapper, &[elem]),
        })
    }

    fn boxed_inner(&mut self, ty: Ty, kind: K) -> Option<Ty> {
        let ty = self.shallow(ty);
        if self.world.tys.kind(ty) != K::Adt || self.world.prelude_def("Box", true) != Some(self.world.tys.a(ty)) {
            return None;
        }
        let inner = self.shallow(*self.world.tys.args_of(ty).first()?);
        (self.world.tys.kind(inner) == kind).then(|| self.world.tys.inner(inner))
    }

    fn projects_input(&self, ty: Ty, inputs: &[Ty]) -> bool {
        let tys = &self.world.tys;
        if !tys.has_alias(ty) || !tys.has_infer(ty) {
            return false;
        }
        let args = tys.args_of(ty);
        if tys.kind(ty) == K::Alias
            && let Some(head) = args.first()
        {
            return tys.kind(*head) == K::Var && inputs.contains(head);
        }
        args.iter().any(|&arg| self.projects_input(arg, inputs))
    }

    fn check_method(&mut self, expr: u32, expect: Expect) -> R<Ty> {
        let children: Vec<u32> = self
            .src
            .children(expr)
            .into_iter()
            .filter(|c| self.src.kind(*c) != N::Attr)
            .collect();
        let receiver = children[0];
        let name_token = self.src.hi(receiver) + 1;
        if self.src.tok(name_token - 1) != T::Dot {
            return unsupported("method call shape", expr);
        }
        let name_text = self.src.ident(name_token);
        let generic_args = children[1..].iter().copied().find(|child| self.src.kind(*child) == N::GenericArgs);
        let args: Vec<u32> = children[1..]
            .iter()
            .copied()
            .filter(|child| self.src.kind(*child) != N::GenericArgs)
            .collect();
        if matches!(name_text, "as_chunks" | "as_chunks_mut")
            && args.is_empty()
            && let Some(ga) = generic_args
        {
            let const_args: Vec<u32> = self
                .src
                .children(ga)
                .into_iter()
                .filter(|&a| self.src.kind(a) != N::Lifetime)
                .collect();
            let const_node = if const_args.len() == 1 {
                let c = const_args[0];
                if self.src.kind(c) == N::ConstArg {
                    self.src.children(c).first().copied().unwrap_or(c)
                } else {
                    c
                }
            } else {
                NONE
            };
            if const_node != NONE
                && let Some(crate::world::ConstVal::Int(n)) = crate::collect::eval_const_with_self(
                    self.world,
                    self.items,
                    self.t.file,
                    self.tycx.module,
                    self.tycx.self_ty,
                    const_node,
                    0,
                )
                && n >= 1
                && n <= u32::MAX as u128
            {
                let mutable = name_text == "as_chunks_mut";
                let recv_ty = self.check_expr(receiver, Expect::None)?;
                let mut cur = recv_ty;
                let mut derefs = 0u8;
                loop {
                    let sh = self.shallow(cur);
                    let s = self.normalize(sh);
                    let k = self.world.tys.kind(s);
                    if k == K::Slice || k == K::Array {
                        let elem = self.world.tys.inner(s);
                        let adj = self.adj_mut(receiver);
                        adj.derefs = derefs;
                        adj.autoref = if mutable { 2 } else { 1 };
                        if k == K::Array {
                            adj.coerce = Coerce::Unsize;
                        }
                        if mutable {
                            self.mark_place_mut_capture(receiver);
                        }
                        let chunk = self.world.tys.array(elem, n as u32);
                        let chunk_slice = self.world.tys.slice(chunk);
                        let rem_slice = self.world.tys.slice(elem);
                        let r0 = self.world.tys.reference(chunk_slice, mutable);
                        let r1 = self.world.tys.reference(rem_slice, mutable);
                        let out = self.world.tys.tuple(&[r0, r1]);
                        self.set_res(expr, Res::AsChunks(n as u32, mutable));
                        return Ok(out);
                    }
                    let zonked = self.zonk(s);
                    if let Some((target, overloaded)) = self.world.deref_target(zonked)
                        && derefs < 7
                    {
                        if overloaded {
                            self.adj_mut(receiver).overloaded |= 1 << derefs;
                        }
                        derefs += 1;
                        cur = target;
                        continue;
                    }
                    break;
                }
            }
        }
        let turbo = match generic_args {
            Some(ga) => self.lower_generic_args(ga)?,
            None => Vec::new(),
        };
        if let Some(ty) = self.try_check_iter_chain_terminal(expr, receiver, name_text, &args, &turbo, expect)? {
            return Ok(ty);
        }
        let mut recv_expect = Expect::None;
        if name_text == "map_err"
            && let Expect::Has(exp_ty) = expect
        {
            let exp_s = self.shallow(exp_ty);
            if self.world.tys.kind(exp_s) == K::Adt
                && self.world.prelude_def("Result", true) == Some(self.world.tys.a(exp_s))
                && self.world.tys.args_of(exp_s).len() >= 2
            {
                let res_def = self.world.tys.a(exp_s);
                let ok_ty = self.world.tys.arg(exp_s, 0);
                let recv_err = self.fresh(K::Var);
                recv_expect = Expect::Has(self.world.tys.adt(res_def, &[ok_ty, recv_err]));
            }
        }
        if matches!(
            name_text,
            "expect" | "unwrap" | "unwrap_or_default" | "unwrap_or" | "unwrap_or_else"
        ) && let Expect::Has(exp_ty) = expect
        {
            let exp_s = self.shallow(exp_ty);
            if matches!(name_text, "expect" | "unwrap")
                && self.src.kind(receiver) == N::ExprMethod
                && let Some(&r0) = self.src.children(receiver).first()
                && self.src.tok(self.src.hi(r0)) == T::Dot
                && self.src.ident(self.src.hi(r0) + 1) == "try_into"
                && let Some(res_def) = self.world.prelude_def("Result", true)
            {
                if self.world.tys.kind(exp_s) == K::Array || self.boxed_inner(exp_s, K::Array).is_some() {
                    let err_ty = self.fresh(K::Var);
                    recv_expect = Expect::Has(self.world.tys.adt(res_def, &[exp_s, err_ty]));
                }
            } else if self.src.kind(receiver) == N::ExprMethod
                && let Some(&r0) = self.src.children(receiver).first()
                && self.src.tok(self.src.hi(r0)) == T::Dot
                && matches!(
                    self.src.ident(self.src.hi(r0) + 1),
                    "and_then" | "map" | "ok" | "or" | "or_else" | "filter"
                )
                && !self.world.tys.kind(exp_s).is_ref()
                && let Some(opt_def) = self.world.prelude_def("Option", true)
            {
                recv_expect = Expect::Has(self.world.tys.adt(opt_def, &[exp_s]));
            }
        }
        let recv_ty = self.check_expr(receiver, recv_expect)?;
        if name_text == "map" && args.len() == 1 && turbo.is_empty() {
            let sh = self.shallow(recv_ty);
            let rs = self.normalize(sh);
            if self.world.tys.kind(rs) == K::Array {
                let elem_ty = self.world.tys.inner(rs);
                let arr_len = self.world.tys.b(rs);
                let out_elem = self.fresh(K::Var);
                let fn_expect = self.world.tys.fn_ptr(&[elem_ty, out_elem], 1);
                let f_ty = self.check_expr(args[0], Expect::Has(fn_expect))?;
                let fs = self.shallow(f_ty);
                let actual_out = match self.world.tys.kind(fs) {
                    K::Closure => {
                        let cid = self.world.tys.a(fs);
                        let cargs = self.world.tys.args_of(fs).to_vec();
                        self.world.tys.subst(self.world.closures[cid as usize].ret, &cargs)
                    }
                    K::FnPtr => *self.world.tys.args_of(fs).last().unwrap_or(&out_elem),
                    K::FnDef => {
                        let def = self.world.tys.a(fs);
                        let cargs = self.world.tys.args_of(fs).to_vec();
                        let sig = self.world.ext_def_ty(def);
                        let sub = self.world.tys.subst(sig, &cargs);
                        let parts = self.world.tys.args_of(sub).to_vec();
                        if parts.len() == 2 {
                            let _ = self.unify(parts[0], elem_ty);
                        }
                        *parts.last().unwrap_or(&out_elem)
                    }
                    _ => out_elem,
                };
                let _ = self.unify(out_elem, actual_out);
                let out_ty = self.world.tys.array(out_elem, arr_len);
                self.set_res(expr, Res::ArrayMap(arr_len));
                return Ok(out_ty);
            }
        }
        if name_text == "try_into"
            && args.is_empty()
            && turbo.is_empty()
            && let Expect::Has(exp_ty) = expect
        {
            let exp_s = self.shallow(exp_ty);
            if self.world.tys.kind(exp_s) == K::Adt
                && self.world.prelude_def("Result", true) == Some(self.world.tys.a(exp_s))
                && self.world.tys.args_of(exp_s).len() == 2
            {
                let ok_ty = self.shallow(self.world.tys.arg(exp_s, 0));
                if let Some(expected) = self.boxed_inner(ok_ty, K::Array)
                    && let Some(actual) = self.boxed_inner(recv_ty, K::Slice)
                    && !self.unify(actual, expected)
                {
                    return self.mismatch(expr, expected, actual);
                }
                if self.world.tys.kind(ok_ty) == K::Array {
                    let ok_elem = self.world.tys.inner(ok_ty);
                    let arr_len = self.world.tys.b(ok_ty);
                    let ek = self.world.tys.kind(ok_elem);
                    let recv = self.shallow(recv_ty);
                    let recv = self.normalize(recv);
                    if self.world.tys.kind(recv) == K::Adt && self.world.prelude_def("Vec", true) == Some(self.world.tys.a(recv)) {
                        let elem = self.world.tys.arg(recv, 0);
                        if !self.unify(elem, ok_elem) {
                            return self.mismatch(expr, ok_elem, elem);
                        }
                        let err = self.world.tys.arg(exp_s, 1);
                        if !self.unify(err, recv) {
                            return self.mismatch(expr, err, recv);
                        }
                    } else if ek.is_int() || ek.is_float() || matches!(ek, K::Bool | K::Char) {
                        let mut cur = recv_ty;
                        let mut derefs = 0u8;
                        loop {
                            let sh = self.shallow(cur);
                            let s = self.normalize(sh);
                            let k = self.world.tys.kind(s);
                            if k == K::Slice && self.unify(self.world.tys.inner(s), ok_elem) {
                                let err_arg = self.world.tys.arg(exp_s, 1);
                                if self.kind_of(err_arg) == K::Var
                                    && let Some(err_def) = self.world.path_def("core::array::TryFromSliceError")
                                {
                                    let err_ty = self.world.tys.adt(err_def, &[]);
                                    let _ = self.unify(err_arg, err_ty);
                                }
                                let adj = self.adj_mut(receiver);
                                adj.derefs = derefs;
                                adj.autoref = 1;
                                self.set_res(expr, Res::SliceTryInto(arr_len));
                                return Ok(exp_s);
                            }
                            if k == K::Array && self.unify(self.world.tys.inner(s), ok_elem) {
                                let err_arg = self.world.tys.arg(exp_s, 1);
                                if self.kind_of(err_arg) == K::Var
                                    && let Some(err_def) = self.world.path_def("core::array::TryFromSliceError")
                                {
                                    let err_ty = self.world.tys.adt(err_def, &[]);
                                    let _ = self.unify(err_arg, err_ty);
                                }
                                let adj = self.adj_mut(receiver);
                                adj.derefs = derefs;
                                adj.autoref = 1;
                                adj.coerce = Coerce::Unsize;
                                self.set_res(expr, Res::SliceTryInto(arr_len));
                                return Ok(exp_s);
                            }
                            let zonked = self.zonk(s);
                            if let Some((target, overloaded)) = self.world.deref_target(zonked)
                                && derefs < 7
                            {
                                if overloaded {
                                    self.adj_mut(receiver).overloaded |= 1 << derefs;
                                }
                                derefs += 1;
                                cur = target;
                                continue;
                            }
                            break;
                        }
                    }
                }
            }
        }
        if let Some(ty) = self.try_check_combinator(expr, receiver, recv_ty, name_text, &args, &turbo, expect)? {
            return Ok(ty);
        }
        let name = self.world.syms.intern(name_text);
        let mut current = recv_ty;
        let mut derefs = 0u8;
        let mut through_shared_ref = false;
        loop {
            let s = self.shallow(current);
            let s = self.normalize(s);
            let k = self.world.tys.kind(s);
            if k == K::IntVar {
                let exp = expect.ty();
                if !exp.is_none() {
                    let es = self.shallow(exp);
                    if self.world.tys.kind(es).is_int() {
                        self.unify(s, es);
                    } else if name_text == "into"
                        && args.is_empty()
                        && turbo.is_empty()
                        && self.world.tys.kind(es) == K::Adt
                        && let Some(from) = self.world.path_def("core::convert::From")
                    {
                        self.unify_unique_trait_impl(from, &[es, s])?;
                    }
                }
                let s_cur = self.shallow(s);
                if self.world.tys.kind(s_cur) == K::IntVar
                    && !args.is_empty()
                    && matches!(
                        name_text,
                        "min"
                            | "max"
                            | "clamp"
                            | "cmp"
                            | "saturating_add"
                            | "saturating_sub"
                            | "saturating_mul"
                            | "saturating_div"
                            | "wrapping_add"
                            | "wrapping_sub"
                            | "wrapping_mul"
                            | "wrapping_div"
                            | "wrapping_rem"
                            | "checked_add"
                            | "checked_sub"
                            | "checked_mul"
                            | "checked_div"
                            | "checked_rem"
                            | "overflowing_add"
                            | "overflowing_sub"
                            | "overflowing_mul"
                            | "div_ceil"
                            | "next_multiple_of"
                            | "rem_euclid"
                            | "div_euclid"
                            | "abs_diff"
                            | "midpoint"
                            | "strict_add"
                            | "strict_sub"
                            | "strict_mul"
                    )
                {
                    let snap = self.snapshot();
                    let peek_k = self.check_expr(args[0], Expect::None).ok().map(|t| {
                        let ts = self.shallow(t);
                        self.world.tys.kind(ts)
                    });
                    self.rollback(snap);
                    if let Some(pk) = peek_k
                        && pk.is_int()
                    {
                        self.unify(s, Tys::prim(pk));
                    }
                }
                let s_after = self.shallow(s);
                if self.world.tys.kind(s_after) == K::IntVar
                    && matches!(name_text, "min" | "max" | "clamp")
                    && turbo.is_empty()
                    && ((matches!(name_text, "min" | "max") && args.len() == 1) || (name_text == "clamp" && args.len() == 2))
                    && let Some(ord_trait) = self.world.path_def("core::cmp::Ord")
                    && let Some(method) = self.world.trait_method(ord_trait, name_text)
                {
                    self.adj_mut(receiver).derefs = derefs;
                    for &arg in &args {
                        let aty = self.check_expr(arg, Expect::Has(s))?;
                        self.coerce(arg, aty, s)?;
                    }
                    let g = self.world.tys.tuple(&[s]);
                    self.set_res(expr, Res::Def(method));
                    self.set_args(expr, g);
                    return Ok(s);
                }
                let s_after = self.shallow(s);
                if self.world.tys.kind(s_after) == K::IntVar {
                    self.unify(s, Tys::I32);
                }
                continue;
            }
            if k.is_infer() {
                return unsupported("method call on an uninferred type", expr);
            }
            if (k.is_int() || k.is_float()) && args.is_empty() && turbo.is_empty() {
                let which = match name_text {
                    "to_le_bytes" => Some(0u8),
                    "to_be_bytes" => Some(1u8),
                    "to_ne_bytes" => Some(2u8),
                    _ => None,
                };
                if let Some(which) = which {
                    self.adj_mut(receiver).derefs = derefs;
                    self.set_res(expr, Res::PrimBytes(which));
                    return Ok(self.world.tys.array(Tys::U8, k.int_bytes()));
                }
            }
            if k == K::Str
                && name_text == "to_string"
                && args.is_empty()
                && turbo.is_empty()
                && let Some(ts_trait) = self.world.path_def("alloc::string::ToString")
                && let Some(ts_method) = self.world.trait_method(ts_trait, "to_string")
                && let Some(str_def) = self.world.prelude_def("String", true)
            {
                let adj = self.adj_mut(receiver);
                adj.derefs = derefs;
                adj.autoref = 1;
                let tuple = self.world.tys.tuple(&[Tys::STR]);
                self.set_res(expr, Res::Def(ts_method));
                self.set_args(expr, tuple);
                return Ok(self.world.tys.adt(str_def, &[]));
            }
            if k == K::Tuple
                && name_text == "cmp"
                && args.len() == 1
                && turbo.is_empty()
                && let Some(ord_def) = self.world.path_def("core::cmp::Ordering")
            {
                let ref_s = self.world.tys.reference(s, false);
                let arg_ty = self.check_expr(args[0], Expect::Has(ref_s))?;
                self.coerce(args[0], arg_ty, ref_s)?;
                let adj = self.adj_mut(receiver);
                adj.derefs = derefs;
                adj.autoref = 1;
                self.set_res(expr, Res::Combinator(65));
                return Ok(self.world.tys.adt(ord_def, &[]));
            }
            if let Some((method, generic, autoref)) = self.probe_step(s, name, expr, expect, turbo.is_empty())? {
                let method_parent = self.world.def_parent[method as usize];
                if method_parent != NONE && self.world.kind(method_parent) == DefKind::Trait && self.has_unresolved(s) {
                    self.unify_unique_trait_impl(method_parent, &[s])?;
                }
                if !turbo.is_empty() {
                    self.apply_method_args(method, &generic, &turbo, generic_args.expect("method arguments"))?;
                }
                let sig = self.world.ext_def_ty(method);
                let raw_all = self.world.tys.args_small(sig);
                let (_, raw_inputs) = raw_all.split_last().expect("output");
                let sig = self.world.subst_ty(sig, &generic);
                let inputs = self.world.tys.args_small(sig);
                let (raw_out, inputs) = inputs.split_last().expect("output");
                if matches!(k, K::Slice | K::Array) {
                    let elem_s = self.normalize(self.world.tys.inner(s));
                    let is_str_elem = (self.world.tys.kind(elem_s).is_ref() && self.world.tys.kind(self.world.tys.inner(elem_s)) == K::Str)
                        || (self.world.tys.kind(elem_s) == K::Adt && self.world.name(self.world.tys.a(elem_s)) == "String");
                    if is_str_elem {
                        if name_text == "join" && inputs.len() == 2 && self.kind_of(inputs[1]) == K::Var {
                            let ref_str = self.world.tys.reference(Tys::STR, false);
                            let _ = self.unify(inputs[1], ref_str);
                        } else if name_text == "concat"
                            && inputs.len() == 1
                            && let Some(&last_g) = generic.last()
                            && self.kind_of(last_g) == K::Var
                        {
                            let _ = self.unify(last_g, Tys::STR);
                        }
                    } else if name_text == "concat"
                        && inputs.len() == 1
                        && let Some(&last_g) = generic.last()
                        && self.kind_of(last_g) == K::Var
                    {
                        let inner_elem = match self.world.tys.kind(elem_s) {
                            K::Ref | K::RefMut => {
                                let pointee = self.normalize(self.world.tys.inner(elem_s));
                                match self.world.tys.kind(pointee) {
                                    K::Slice | K::Array | K::ArrayConst => Some(self.world.tys.inner(pointee)),
                                    _ => None,
                                }
                            }
                            K::Slice | K::Array | K::ArrayConst => Some(self.world.tys.inner(elem_s)),
                            K::Adt if self.world.name(self.world.tys.a(elem_s)) == "Vec" && !self.world.tys.args_of(elem_s).is_empty() => {
                                Some(self.world.tys.arg(elem_s, 0))
                            }
                            _ => None,
                        };
                        if let Some(ie) = inner_elem {
                            let _ = self.unify(last_g, ie);
                        }
                    }
                }
                let mut output = self.normalize(*raw_out);
                let defer_expect_unify = self.world.tys.has_alias(output) && self.world.tys.has_infer(output);
                if let Expect::Has(exp_ty) = expect
                    && let expected = self.normalize(exp_ty)
                    && self.world.tys.kind(expected) == K::Adt
                    && self.world.tys.kind(output) == K::Adt
                    && self.world.tys.a(expected) == self.world.tys.a(output)
                {
                    let expected_args = self.world.tys.args_small(expected);
                    let actual_args = self.world.tys.args_small(output);
                    for (&goal, &actual) in expected_args.iter().zip(actual_args.iter()) {
                        if self.world.tys.kind(goal) == K::FnPtr && self.kind_of(actual) == K::Var {
                            self.unify(actual, goal);
                        }
                    }
                }
                if !defer_expect_unify && let Expect::Has(exp_ty) = expect {
                    let out_s = self.shallow(output);
                    let exp_s = self.shallow(exp_ty);
                    let skip_unsized_ref = self.world.tys.kind(out_s).is_ref()
                        && self.kind_of(self.world.tys.inner(out_s)) == K::Var
                        && self.world.tys.kind(exp_s).is_ref()
                        && matches!(self.kind_of(self.world.tys.inner(exp_s)), K::Str | K::Slice | K::Dyn);
                    let projected_input = self.world.tys.has_alias(exp_s) && self.projects_input(out_s, &inputs[1..]);
                    if !skip_unsized_ref && !projected_input {
                        let snap = self.snapshot();
                        if !self.unify(output, exp_ty) {
                            self.rollback(snap);
                        }
                    }
                }
                let adj = self.adj_mut(receiver);
                adj.derefs = derefs;
                adj.autoref = autoref;
                if autoref == 2 {
                    if through_shared_ref {
                        return type_error("cannot borrow through a shared reference as mutable".to_string(), receiver);
                    }
                    self.mark_place_mut_capture(receiver);
                }
                if autoref == 0
                    && derefs == 0
                    && !self.closure_stack.is_empty()
                    && k == K::Adt
                    && self.is_consumed_handle(self.world.tys.a(s))
                {
                    self.mark_owned_receiver_capture(receiver);
                }
                self.check_args_for_def(method, &generic, &raw_inputs[1..], &args, &inputs[1..], expr)?;
                self.infer_method_bounds(method, &generic, expr)?;
                if defer_expect_unify && let Expect::Has(exp_ty) = expect {
                    let aug_out = if method_parent != NONE && self.world.kind(method_parent) == DefKind::Trait {
                        self.augment_trait_alias_ty(method_parent, &generic, output, 0)
                    } else {
                        output
                    };
                    output = self.resolve_vars(aug_out);
                    let snap = self.snapshot();
                    if !self.unify(output, exp_ty) {
                        self.rollback(snap);
                    }
                }
                self.infer_std_method_generics(name_text, method_parent, s, &generic, &args);
                let deque_range = matches!(name_text, "range" | "range_mut")
                    && self.world.tys.kind(s) == K::Adt
                    && self.world.path_eq(self.world.tys.a(s), "alloc::collections::vec_deque::VecDeque");
                if (deque_range
                    || matches!(
                        name_text,
                        "replace_range" | "drain" | "splice" | "slice" | "copy_within" | "extract_if"
                    ))
                    && !args.is_empty()
                {
                    let arg0_ty = self.t.ty(args[0]);
                    if !arg0_ty.is_none() {
                        self.unify_range_intvar(arg0_ty);
                    }
                }
                if args.len() == 1
                    && self.world.tys.kind(s) == K::Adt
                    && !self.world.tys.args_of(s).is_empty()
                    && matches!(
                        self.world.name(self.world.tys.a(s)),
                        "BTreeMap" | "BTreeSet" | "HashMap" | "HashSet" | "OrdMap" | "OrdSet" | "IndexMap" | "IndexSet"
                    )
                {
                    let k_ty = self.resolve_vars(self.world.tys.arg(s, 0));
                    if matches!(
                        name_text,
                        "get" | "get_mut" | "get_key_value" | "contains_key" | "remove" | "remove_entry" | "contains" | "take"
                    ) {
                        let arg_in = self.shallow(inputs[1]);
                        if self.world.tys.kind(arg_in).is_ref() {
                            let q_ty = self.resolve_vars(self.world.tys.inner(arg_in));
                            if self.world.tys.kind(k_ty).is_int() && self.world.tys.kind(q_ty) == K::IntVar {
                                let _ = self.unify(q_ty, k_ty);
                            } else if self.has_unresolved(q_ty) && !self.has_unresolved(k_ty) {
                                let snap = self.snapshot();
                                if !self.unify(q_ty, k_ty) {
                                    self.rollback(snap);
                                }
                            }
                        }
                    } else if self.world.tys.kind(k_ty).is_int() && matches!(name_text, "range" | "range_mut") {
                        let r_ty = self.shallow(inputs[1]);
                        if matches!(self.world.tys.kind(r_ty), K::Adt | K::Tuple) {
                            let r_args = self.world.tys.args_of(r_ty).to_vec();
                            for ra in r_args {
                                let ra_s = self.shallow(ra);
                                if self.world.tys.kind(ra_s) == K::IntVar {
                                    let _ = self.unify(ra_s, k_ty);
                                } else if self.world.tys.kind(ra_s).is_ref() {
                                    let inner = self.shallow(self.world.tys.inner(ra_s));
                                    if self.world.tys.kind(inner) == K::IntVar {
                                        let _ = self.unify(inner, k_ty);
                                    }
                                }
                            }
                        }
                    }
                }
                if name_text == "into"
                    && args.is_empty()
                    && (self.has_unresolved(output) || self.has_unresolved(s))
                    && let Some(from_trait) = self.world.path_def("core::convert::From")
                {
                    let out_r = self.resolve_vars(output);
                    let s_r = self.resolve_vars(s);
                    self.unify_unique_trait_impl(from_trait, &[out_r, s_r])?;
                    if self.has_unresolved(out_r)
                        && (self.has_unresolved(s_r) || self.world.tys.kind(s_r) == K::Adt)
                        && self.world.path_def("core::convert::Into") == Some(method_parent)
                    {
                        self.deferred_bounds.push(DeferredBound::From {
                            trait_def: from_trait,
                            source: s_r,
                            target: out_r,
                        });
                    }
                }
                if matches!(name_text, "as_ref" | "as_mut") && args.is_empty() && self.has_unresolved(output) {
                    let trait_path = if name_text == "as_mut" {
                        "core::convert::AsMut"
                    } else {
                        "core::convert::AsRef"
                    };
                    if let Some(ar_trait) = self.world.path_def(trait_path) {
                        let mut base = self.shallow(s);
                        while self.world.tys.kind(base).is_ref() {
                            base = self.shallow(self.world.tys.inner(base));
                        }
                        if method_parent == ar_trait
                            && let Expect::Has(expected) = expect
                        {
                            let expected = self.shallow(expected);
                            if self.world.tys.kind(expected).is_ref() {
                                let target = self.shallow(self.world.tys.inner(expected));
                                if self.world.tys.kind(target) == K::Slice {
                                    self.unify_unique_trait_impl(ar_trait, &[base, target])?;
                                }
                            }
                        }
                        if method_parent == ar_trait && self.world.tys.kind(base) == K::Adt && self.world.tys.kind(output).is_ref() {
                            let target = self.world.tys.inner(output);
                            self.unify_unique_trait_impl(ar_trait, &[base, target])?;
                        }
                        if self.world.tys.kind(base) == K::Param {
                            let mut targets = Vec::new();
                            let mut cursor = self.t.def;
                            while cursor != NONE {
                                if let Some(found) = self.world.bounds.get(&cursor) {
                                    for (bty, btr, bargs) in found {
                                        if *bty == base && *btr == ar_trait && bargs.len() == 1 && !targets.contains(&bargs[0]) {
                                            targets.push(bargs[0]);
                                        }
                                    }
                                }
                                cursor = self.world.def_parent[cursor as usize];
                                if cursor != NONE && matches!(self.world.kind(cursor), DefKind::Mod | DefKind::Crate) {
                                    break;
                                }
                            }
                            if targets.len() == 1 {
                                let ref_t = self.world.tys.reference(targets[0], name_text == "as_mut");
                                let _ = self.unify(output, ref_t);
                            }
                        } else if self.world.tys.kind(base) == K::Dyn
                            && let Some((principal, pargs)) = self.world.dyn_principal_trait(self.world.tys.a(base))
                            && principal == ar_trait
                            && pargs.len() == 1
                        {
                            let ref_t = self.world.tys.reference(pargs[0], name_text == "as_mut");
                            let _ = self.unify(output, ref_t);
                        }
                    }
                }

                if matches!(name_text, "next" | "reduce" | "last" | "max" | "min" | "find")
                    && let Some(opt_def) = self.world.prelude_def("Option", true)
                    && self.world.tys.kind(output) == K::Adt
                    && self.world.tys.a(output) == opt_def
                    && !self.world.tys.args_of(output).is_empty()
                    && matches!(self.kind_of(self.world.tys.arg(output, 0)), K::Alias | K::Var)
                    && let Some(item_ty) = self.iter_item_ty(s, 0)
                {
                    let opt_ty = self.world.tys.adt(opt_def, &[item_ty]);
                    let snap = self.snapshot();
                    if !self.unify(output, opt_ty) {
                        self.rollback(snap);
                        output = opt_ty;
                    }
                }
                if method_parent != NONE && self.world.kind(method_parent) == DefKind::Trait {
                    output = self.augment_trait_alias_ty(method_parent, &generic, output, 0);
                }
                output = self.resolve_vars(output);
                if name_text == "splice"
                    && let [_, replacement] = args.as_slice()
                    && let receiver = if self.world.tys.kind(s) == K::RefMut {
                        self.shallow(self.world.tys.inner(s))
                    } else {
                        s
                    }
                    && self.world.tys.kind(receiver) == K::Adt
                    && self.world.prelude_def("Vec", true) == Some(self.world.tys.a(receiver))
                    && let Some(&elem) = self.world.tys.args_of(receiver).first()
                    && let source = self.normalize(self.t.ty(*replacement))
                    && let Some(item) = self.iter_item_ty(source, 0)
                    && !self.unify(elem, item)
                {
                    return self.mismatch(*replacement, elem, item);
                }
                if name_text == "extend"
                    && args.len() == 1
                    && let s = if self.world.tys.kind(s) == K::RefMut {
                        self.shallow(self.world.tys.inner(s))
                    } else {
                        s
                    }
                    && self.world.tys.kind(s) == K::Adt
                    && let Some(into_iter) = self
                        .world
                        .path_def("core::iter::IntoIterator")
                        .or_else(|| self.world.path_def("core::iter::traits::collect::IntoIterator"))
                    && let Some(&into_hash) = self.world.def_hash.get(&into_iter)
                {
                    let arg_ty = self.normalize(self.t.ty(args[0]));
                    let item_ty = self
                        .iter_item_ty(arg_ty, 0)
                        .or_else(|| self.world.normalize(into_hash, arg_ty, "Item"));
                    let is_seq = matches!(self.world.name(self.world.tys.a(s)), "Vec" | "BTreeSet" | "HashSet" | "VecDeque");
                    let is_map = matches!(self.world.name(self.world.tys.a(s)), "BTreeMap" | "HashMap");
                    if is_seq && !self.world.tys.args_of(s).is_empty() {
                        let elem = self.world.tys.arg(s, 0);
                        if let Some(item) = item_ty
                            && let item = self.shallow(item)
                            && self.world.tys.kind(item) == K::Ref
                            && self.world.prelude_def("Extend", true) == Some(method_parent)
                            && (self.world.prelude_def("Vec", true) == Some(self.world.tys.a(s))
                                || self.world.trait_impls_for_owned(method_parent, s).iter().any(|imp| {
                                    self.world
                                        .impl_trait
                                        .get(imp)
                                        .is_some_and(|(_, args)| matches!(args.as_slice(), [arg] if self.world.tys.kind(*arg) == K::Ref))
                                }))
                            && generic.len() >= 2
                        {
                            if !self.unify(generic[1], item) {
                                return self.mismatch(expr, generic[1], item);
                            }
                            self.borrowed_vec_extends.push((expr, elem, item));
                        } else {
                            if generic.len() >= 2 {
                                let _ = self.unify(generic[1], elem);
                            }
                            if let Some(item_ty) = item_ty {
                                let _ = self.unify(elem, item_ty);
                            }
                        }
                    } else if is_map
                        && self.world.tys.args_of(s).len() >= 2
                        && let Some(item_ty) = item_ty
                    {
                        let k_ty = self.world.tys.arg(s, 0);
                        let v_ty = self.world.tys.arg(s, 1);
                        let pair = self.world.tys.tuple(&[k_ty, v_ty]);
                        let _ = self.unify(pair, item_ty);
                    }
                }
                if name_text == "chain"
                    && args.len() == 1
                    && let Some(recv_item) = self.iter_item_ty(s, 0)
                {
                    let arg_ty = self.normalize(self.t.ty(args[0]));
                    if let Some(arg_item) = self.iter_item_ty(arg_ty, 0) {
                        let _ = self.unify(arg_item, recv_item);
                        output = self.normalize(output);
                    } else if matches!(self.world.tys.kind(arg_ty), K::Array | K::ArrayConst | K::Slice) {
                        let elem = self.world.tys.inner(arg_ty);
                        let _ = self.unify(elem, recv_item);
                        output = self.normalize(output);
                    }
                }
                if name_text == "collect"
                    && args.is_empty()
                    && let Some(iter_trait) = self
                        .world
                        .path_def("core::iter::Iterator")
                        .or_else(|| self.world.path_def("core::iter::traits::iterator::Iterator"))
                    && let Some(&iter_hash) = self.world.def_hash.get(&iter_trait)
                {
                    let recv_norm = self.normalize(s);
                    let out_norm = self.normalize(output);
                    let item = self
                        .param_projection(iter_trait, recv_norm, "Item")
                        .or_else(|| self.iter_item_ty(recv_norm, 0))
                        .or_else(|| self.world.normalize(iter_hash, recv_norm, "Item"));
                    if let Some(item) = item
                        && method_parent == iter_trait
                        && self.world.tys.kind(out_norm) == K::Var
                        && self.has_unresolved(item)
                    {
                        self.deferred_bounds.push(DeferredBound::Collect { item, target: out_norm });
                    }
                    if let Some(item_ty) = item
                        && matches!(self.world.tys.kind(out_norm), K::Param | K::Alias)
                        && self.has_unresolved(item_ty)
                        && let Some(from_iter) = self.world.prelude_def("FromIterator", true)
                    {
                        self.unify_unique_trait_impl(from_iter, &[out_norm, item_ty])?;
                    }
                    if let Some(item_ty) = item
                        && self.world.tys.kind(out_norm) == K::Adt
                    {
                        let oname = self.world.name(self.world.tys.a(out_norm));
                        if matches!(oname, "Vec" | "BTreeSet" | "HashSet" | "VecDeque") && !self.world.tys.args_of(out_norm).is_empty() {
                            let elem = self.world.tys.arg(out_norm, 0);
                            let _ = self.unify(elem, item_ty);
                        } else if oname == "Box"
                            && let Some(&inner) = self.world.tys.args_of(out_norm).first()
                            && matches!(self.world.tys.kind(inner), K::Slice | K::Var)
                        {
                            let slice = self.world.tys.slice(item_ty);
                            let _ = self.unify(inner, slice);
                        } else if matches!(oname, "BTreeMap" | "HashMap") && self.world.tys.args_of(out_norm).len() >= 2 {
                            let k_ty = self.world.tys.arg(out_norm, 0);
                            let v_ty = self.world.tys.arg(out_norm, 1);
                            let pair = self.world.tys.tuple(&[k_ty, v_ty]);
                            let _ = self.unify(pair, item_ty);
                        } else if method_parent == iter_trait
                            && let Some(expected) = self.wrapped_collect_item(out_norm).or_else(|| self.local_collect_item(out_norm))
                            && !self.unify(expected, item_ty)
                        {
                            return self.mismatch(expr, expected, item_ty);
                        } else if method_parent == iter_trait
                            && self.is_ext(self.world.tys.a(out_norm))
                            && (self.has_unresolved(item_ty) || self.has_unresolved(out_norm))
                            && let Some(from_iter) = self.world.prelude_def("FromIterator", true)
                        {
                            self.unify_unique_trait_impl(from_iter, &[out_norm, item_ty])?;
                        }
                    }
                }
                if matches!(name_text, "range" | "range_mut") {
                    let mut range_elem = None;
                    for &g in &generic {
                        let gs = self.shallow(g);
                        if self.world.tys.kind(gs) == K::Tuple
                            && self.world.tys.args_of(gs).len() == 2
                            && self.world.tys.kind(s) == K::Adt
                            && matches!(self.world.name(self.world.tys.a(s)), "BTreeMap" | "BTreeSet")
                        {
                            let left = self.shallow(self.world.tys.arg(gs, 0));
                            let right = self.shallow(self.world.tys.arg(gs, 1));
                            if self.world.tys.kind(left) == K::Adt
                                && self.world.tys.kind(right) == K::Adt
                                && self.world.tys.a(left) == self.world.tys.a(right)
                                && self.world.path_small(self.world.tys.a(left)) == "core::ops::range::Bound"
                                && self.unify(left, right)
                            {
                                let elem = self.shallow(self.world.tys.arg(left, 0));
                                let key = self.shallow(self.world.tys.arg(s, 0));
                                if self.world.tys.kind(elem) == K::IntVar {
                                    self.unify(elem, key);
                                }
                                range_elem = Some(if self.world.tys.kind(elem).is_ref() && elem != key {
                                    self.world.tys.inner(elem)
                                } else {
                                    elem
                                });
                                break;
                            }
                        }
                        if self.world.tys.kind(gs) == K::Adt {
                            let gn = self.world.name(self.world.tys.a(gs));
                            if matches!(gn, "Range" | "RangeFrom" | "RangeTo" | "RangeInclusive" | "RangeToInclusive")
                                && !self.world.tys.args_of(gs).is_empty()
                            {
                                range_elem = Some(self.world.tys.arg(gs, 0));
                                break;
                            }
                            if gn == "RangeFull" && self.world.tys.kind(s) == K::Adt && !self.world.tys.args_of(s).is_empty() {
                                range_elem = Some(self.world.tys.arg(s, 0));
                                break;
                            }
                        }
                    }
                    if let Some(elem) = range_elem {
                        let resolved = self.resolve_vars(elem);
                        let key = if self.world.tys.kind(s) == K::Adt
                            && matches!(self.world.name(self.world.tys.a(s)), "BTreeMap" | "BTreeSet")
                        {
                            self.world.tys.args_of(s).first().copied()
                        } else {
                            self.world
                                .bounds
                                .get(&method)
                                .and_then(|bounds| {
                                    bounds.iter().find_map(|(key, tr, parts)| {
                                        let [query] = parts.as_slice() else { return None };
                                        (self.world.path_eq(*tr, "core::borrow::Borrow")
                                            && bounds.iter().any(|(_, other, args)| {
                                                args.as_slice() == [*query] && self.world.path_eq(*other, "core::ops::range::RangeBounds")
                                            }))
                                        .then_some(*key)
                                    })
                                })
                                .map(|key| self.world.tys.subst(key, &generic))
                                .or_else(|| {
                                    (self.world.tys.kind(s) == K::Adt
                                        && self.world.bounds.get(&method).is_some_and(|bounds| {
                                            bounds.iter().any(|(_, tr, _)| self.world.path_eq(*tr, "core::borrow::Borrow"))
                                        }))
                                    .then(|| self.world.tys.args_of(s).first().copied())
                                    .flatten()
                                })
                        };
                        if self.has_unresolved(resolved)
                            && let Some(key) = key.map(|k| self.resolve_vars(k))
                            && !self.has_unresolved(key)
                        {
                            let snap = self.snapshot();
                            if !self.unify(resolved, key) {
                                self.rollback(snap);
                            }
                        }
                        for &g in &generic {
                            let gs = self.shallow(g);
                            if self.world.tys.kind(gs) == K::Var {
                                self.unify(gs, elem);
                            }
                        }
                    }
                }
                if name_text == "contains"
                    && args.len() == 1
                    && k == K::Adt
                    && matches!(
                        self.world.name(self.world.tys.a(s)),
                        "Range" | "RangeFrom" | "RangeTo" | "RangeInclusive" | "RangeToInclusive"
                    )
                    && self.world.tys.args_of(s).len() == 1
                {
                    let elem = self.world.tys.arg(s, 0);
                    let arg_s = self.shallow(self.t.ty(args[0]));
                    if self.world.tys.kind(arg_s).is_ref() {
                        let item_ty = self.shallow(self.world.tys.inner(arg_s));
                        let _ = self.unify(elem, item_ty);
                    }
                }
                self.apply_def_projections(method, &generic, expr)?;
                let tuple = self.world.tys.tuple(&generic);
                self.set_res(expr, Res::Def(method));
                self.set_args(expr, tuple);
                return Ok(output);
            }
            let zonked = self.resolve_vars(s);
            if let Some((target, overloaded)) = self.autoderef_step(zonked)
                && derefs < 7
            {
                if overloaded {
                    self.adj_mut(receiver).overloaded |= 1 << derefs;
                }
                derefs += 1;
                through_shared_ref |= k == K::Ref;
                current = target;
                continue;
            }
            if matches!(k, K::Array | K::ArrayConst) {
                let elem = self.world.tys.inner(s);
                let slice_ty = self.world.tys.slice(elem);
                if let Some((method, generic, autoref)) = self.probe_step(slice_ty, name, expr, expect, turbo.is_empty())?
                    && autoref > 0
                {
                    let method_parent = self.world.def_parent[method as usize];
                    if method_parent != NONE && self.world.kind(method_parent) == DefKind::Trait && self.has_unresolved(slice_ty) {
                        self.unify_unique_trait_impl(method_parent, &[slice_ty])?;
                    }
                    if !turbo.is_empty() {
                        self.apply_method_args(method, &generic, &turbo, generic_args.expect("method arguments"))?;
                    }
                    let sig = self.world.ext_def_ty(method);
                    let raw_all = self.world.tys.args_small(sig);
                    let (_, raw_inputs) = raw_all.split_last().expect("output");
                    let sig = self.world.subst_ty(sig, &generic);
                    let inputs = self.world.tys.args_small(sig);
                    let (raw_out, inputs) = inputs.split_last().expect("output");
                    let elem_s = self.normalize(elem);
                    let is_str_elem = (self.world.tys.kind(elem_s).is_ref() && self.world.tys.kind(self.world.tys.inner(elem_s)) == K::Str)
                        || (self.world.tys.kind(elem_s) == K::Adt && self.world.name(self.world.tys.a(elem_s)) == "String");
                    if is_str_elem {
                        if name_text == "join" && inputs.len() == 2 && self.kind_of(inputs[1]) == K::Var {
                            let ref_str = self.world.tys.reference(Tys::STR, false);
                            let _ = self.unify(inputs[1], ref_str);
                        } else if name_text == "concat"
                            && inputs.len() == 1
                            && let Some(&last_g) = generic.last()
                            && self.kind_of(last_g) == K::Var
                        {
                            let _ = self.unify(last_g, Tys::STR);
                        }
                    } else if name_text == "concat"
                        && inputs.len() == 1
                        && let Some(&last_g) = generic.last()
                        && self.kind_of(last_g) == K::Var
                    {
                        let inner_elem = match self.world.tys.kind(elem_s) {
                            K::Ref | K::RefMut => {
                                let pointee = self.normalize(self.world.tys.inner(elem_s));
                                match self.world.tys.kind(pointee) {
                                    K::Slice | K::Array | K::ArrayConst => Some(self.world.tys.inner(pointee)),
                                    _ => None,
                                }
                            }
                            K::Slice | K::Array | K::ArrayConst => Some(self.world.tys.inner(elem_s)),
                            K::Adt if self.world.name(self.world.tys.a(elem_s)) == "Vec" && !self.world.tys.args_of(elem_s).is_empty() => {
                                Some(self.world.tys.arg(elem_s, 0))
                            }
                            _ => None,
                        };
                        if let Some(ie) = inner_elem {
                            let _ = self.unify(last_g, ie);
                        }
                    }
                    let mut output = self.normalize(*raw_out);
                    if let Expect::Has(exp_ty) = expect {
                        let snap = self.snapshot();
                        if !self.unify(output, exp_ty) {
                            self.rollback(snap);
                        }
                    }
                    let adj = self.adj_mut(receiver);
                    adj.derefs = derefs;
                    adj.autoref = autoref;
                    adj.coerce = Coerce::Unsize;
                    if autoref == 2 {
                        if through_shared_ref {
                            return type_error("cannot borrow through a shared reference as mutable".to_string(), receiver);
                        }
                        self.mark_place_mut_capture(receiver);
                    }
                    self.check_args_for_def(method, &generic, &raw_inputs[1..], &args, &inputs[1..], expr)?;
                    if name_text == "copy_within"
                        && let Some(&range) = args.first()
                    {
                        self.unify_range_intvar(self.t.ty(range));
                    }
                    output = self.normalize(output);
                    self.apply_def_projections(method, &generic, expr)?;
                    let tuple = self.world.tys.tuple(&generic);
                    self.set_res(expr, Res::Def(method));
                    self.set_args(expr, tuple);
                    return Ok(output);
                }
            }
            if matches!(name_text, "call" | "call_mut" | "call_once") && args.len() == 1 {
                if k == K::Closure {
                    let id = self.world.tys.a(s);
                    let cargs = self.world.tys.args_of(s).to_vec();
                    let inputs: Vec<Ty> = self.world.closures[id as usize]
                        .params
                        .iter()
                        .map(|p| self.world.tys.subst(*p, &cargs))
                        .collect();
                    let output = self.world.subst_ty(self.world.closures[id as usize].ret, &cargs);
                    let tuple_ty = self.world.tys.tuple(&inputs);
                    let arg_ty = self.check_expr(args[0], Expect::Has(tuple_ty))?;
                    self.coerce(args[0], arg_ty, tuple_ty)?;
                    self.adj_mut(receiver).derefs = derefs;
                    if name_text == "call_mut" {
                        self.mark_place_mut_capture(receiver);
                    }
                    self.set_res(expr, Res::Closure(id));
                    return Ok(output);
                }
                if k == K::Param
                    && let Some((_, inputs, output)) = self.param_fn_bound(self.t.def, s)
                {
                    let tuple_ty = self.world.tys.tuple(&inputs);
                    let arg_ty = self.check_expr(args[0], Expect::Has(tuple_ty))?;
                    self.coerce(args[0], arg_ty, tuple_ty)?;
                    self.adj_mut(receiver).derefs = derefs;
                    if name_text == "call_mut" {
                        self.mark_place_mut_capture(receiver);
                    }
                    self.set_res(expr, Res::FnTraitCall);
                    return Ok(output);
                }
            }
            if name_text == "into"
                && args.is_empty()
                && turbo.is_empty()
                && let Expect::Has(exp_ty) = expect
                && let Some(into_trait) = self.world.path_def("core::convert::Into")
                && let Some(into_method) = self.world.trait_method(into_trait, "into")
                && let Some(from_trait) = self.world.path_def("core::convert::From")
            {
                let exp_s = self.shallow(exp_ty);
                let recv_s = self.shallow(recv_ty);
                let from_sym = self.world.syms.intern("from");
                let local_from_impls: Vec<u32> = self
                    .world
                    .impl_self
                    .iter()
                    .filter(|&(_, &imp_self)| imp_self == exp_s)
                    .filter(|&(&imp, _)| self.world.impl_trait.get(&imp).is_some_and(|(it, _)| *it == from_trait))
                    .map(|(&imp, _)| imp)
                    .collect();
                for imp in local_from_impls {
                    if let Some(&from_method) = self.world.impl_items.get(&(imp, from_sym)) {
                        let from_sig = self.world.ext_def_ty(from_method);
                        let from_args = self.world.tys.args_of(from_sig);
                        if from_args.len() >= 2 {
                            let from_input = from_args[0];
                            let snap = self.snapshot();
                            if self.unify(from_input, recv_s) {
                                let generic = vec![recv_s, exp_s];
                                let tuple = self.world.tys.tuple(&generic);
                                self.adj_mut(receiver).derefs = derefs;
                                self.set_res(expr, Res::Def(into_method));
                                self.set_args(expr, tuple);
                                return Ok(exp_s);
                            }
                            self.rollback(snap);
                        }
                    }
                }
                let from_hash = self.world.def_hash.get(&from_trait).copied();
                for blanket in [false, true] {
                    let ext_cands = self.world.trait_candidates_keyed(exp_s, "from", from_hash, blanket);
                    for cand in ext_cands.iter() {
                        let method = cand.method;
                        let sig = self.world.ext_def_ty(method);
                        if sig.is_none() {
                            continue;
                        }
                        let mut generic = cand.trait_args.clone();
                        let parametric = generic.len() >= 2;
                        if !parametric {
                            generic = vec![recv_s, exp_s];
                        }
                        let msig = self.world.subst_ty(sig, &generic);
                        let m_args = self.world.tys.args_of(msig);
                        if m_args.len() >= 2 {
                            let mut from_input = m_args[0];
                            let snap = self.snapshot();
                            let mut fits = true;
                            if parametric {
                                let impl_generic = self.fresh_args(cand.impl_def)?;
                                let impl_self = self.world.tys.subst(cand.self_ty, &impl_generic);
                                from_input = self.world.tys.subst(from_input, &impl_generic);
                                fits = self.unify(impl_self, exp_s);
                            }
                            if fits && self.unify(from_input, recv_s) {
                                let into_generic = vec![recv_s, exp_s];
                                let tuple = self.world.tys.tuple(&into_generic);
                                self.adj_mut(receiver).derefs = derefs;
                                self.set_res(expr, Res::Def(into_method));
                                self.set_args(expr, tuple);
                                return Ok(exp_s);
                            }
                            self.rollback(snap);
                        }
                    }
                }
            }
            return unsupported("method not found", expr);
        }
    }

    fn note_local_use(&mut self, local: u32) {
        for frame in self.closure_stack.iter_mut().rev() {
            if local >= frame.min_local {
                break;
            }
            if !frame.captures.iter().any(|(l, _)| *l == local) {
                let mode = if frame.is_move { CaptureMode::ByValue } else { CaptureMode::ByRef };
                frame.captures.push((local, mode));
            }
        }
    }

    fn root_local(&self, mut expr: u32) -> Option<u32> {
        loop {
            match self.src.kind(expr) {
                N::ExprParen => expr = self.src.children(expr)[0],
                N::ExprField | N::ExprIndex => {
                    let base = self.src.children(expr)[0];
                    if self.t.adj(base).derefs != 0 {
                        return None;
                    }
                    expr = base;
                }
                N::ExprPath => {
                    return match self.t.res(expr) {
                        Res::Local(local) => Some(local),
                        _ => None,
                    };
                }
                _ => return None,
            }
        }
    }

    fn is_consumed_handle(&mut self, adt: u32) -> bool {
        self.is_owning_pointer(adt) || self.world.path_eq(adt, "core::task::wake::Waker")
    }

    fn mark_owned_receiver_capture(&mut self, receiver: u32) {
        let Some(local) = self.root_local(receiver) else {
            return;
        };
        for frame in self.closure_stack.iter_mut().rev() {
            if local >= frame.min_local {
                break;
            }
            if frame.kind != ClosureKind::Async {
                frame.kind = ClosureKind::FnOnce;
            }
            if let Some(entry) = frame.captures.iter_mut().find(|(l, _)| *l == local) {
                entry.1 = CaptureMode::ByValue;
            }
        }
    }

    fn mark_place_mut_capture(&mut self, expr: u32) {
        if self.closure_stack.is_empty() {
            return;
        }
        let Some(local) = self.root_local(expr) else {
            return;
        };
        for frame in self.closure_stack.iter_mut().rev() {
            if local >= frame.min_local {
                break;
            }
            if frame.kind == ClosureKind::Fn {
                frame.kind = ClosureKind::FnMut;
            }
            if let Some(entry) = frame.captures.iter_mut().find(|(l, _)| *l == local) {
                if !frame.is_move && entry.1 == CaptureMode::ByRef {
                    entry.1 = CaptureMode::ByMutRef;
                }
            } else {
                let mode = if frame.is_move {
                    CaptureMode::ByValue
                } else {
                    CaptureMode::ByMutRef
                };
                frame.captures.push((local, mode));
            }
        }
    }

    fn check_closure(&mut self, closure: u32, expected_params: Option<&[Ty]>, expect_ret: Expect) -> R<Ty> {
        let mut is_move = false;
        let mut is_async = false;
        let lo = self.src.lo(closure);
        let hi = self.src.hi(closure);
        for tok_i in lo..hi {
            match self.src.tok(tok_i) {
                T::KwAsync => is_async = true,
                T::KwGen => return unsupported("gen closure", closure),
                T::KwMove => is_move = true,
                T::Or => break,
                _ => {}
            }
        }
        let children = self.src.children(closure);
        let mut param_nodes = Vec::new();
        let mut ret_node = None;
        let mut body = None;
        for &child in &children {
            match self.src.kind(child) {
                N::ClosureParam => param_nodes.push(child),
                N::RetTy => ret_node = Some(child),
                _ => body = Some(child),
            }
        }
        let Some(body) = body else {
            return unsupported("closure without body", closure);
        };
        if let Some(exp) = expected_params
            && param_nodes.len() != exp.len()
        {
            return type_error("closure parameter count", closure);
        }
        let mut param_tys = Vec::with_capacity(param_nodes.len());
        let mut pat_nodes = Vec::with_capacity(param_nodes.len());
        for (idx, &param) in param_nodes.iter().enumerate() {
            let pchildren: Vec<u32> = self
                .src
                .children(param)
                .into_iter()
                .filter(|c| self.src.kind(*c) != N::Attr)
                .collect();
            let pat = pchildren[0];
            pat_nodes.push(pat);
            let pty = if pchildren.len() >= 2 {
                let annotated = self.lower_body_ty(pchildren[1])?;
                if let Some(exp) = expected_params
                    && !self.unify(annotated, exp[idx])
                {
                    return self.mismatch(param, exp[idx], annotated);
                }
                annotated
            } else if let Some(exp) = expected_params {
                exp[idx]
            } else {
                self.fresh(K::Var)
            };
            param_tys.push(pty);
        }
        let async_output = if is_async {
            ret_node.take().map(|rt| self.lower_body_ty(self.src.children(rt)[0])).transpose()?
        } else {
            None
        };
        let ret_ty = if let Some(rt) = ret_node {
            let t = self.lower_body_ty(self.src.children(rt)[0])?;
            if let Expect::Has(exp) = expect_ret
                && !self.unify(t, exp)
            {
                return self.mismatch(closure, exp, t);
            }
            t
        } else if let Expect::Has(exp) = expect_ret {
            exp
        } else {
            self.fresh(K::Var)
        };
        let min_local = self.t.locals.len() as u32;
        let saved_scope = self.scopes.len();
        let saved_ret = self.t.ret;
        let saved_div = self.diverges;
        let saved_loops = std::mem::take(&mut self.loops);
        self.t.ret = ret_ty;
        self.diverges = false;
        self.closure_stack.push(ClosureFrame {
            min_local,
            is_move,
            kind: ClosureKind::Fn,
            captures: Vec::new(),
        });
        let body_res = (|| -> R<()> {
            for (&pat, &pty) in pat_nodes.iter().zip(&param_tys) {
                let pty = self.normalize(pty);
                self.check_pat(pat, pty, 0)?;
            }
            let actual_ret = if is_async {
                let future = self.check_async_body(body, Expect::Has(ret_ty), Some(min_local), async_output)?;
                self.set_ty(body, future);
                future
            } else {
                self.check_expr(body, Expect::Has(ret_ty))?
            };
            self.coerce(body, actual_ret, ret_ty)?;
            Ok(())
        })();
        let frame = self.closure_stack.pop().expect("closure frame");
        self.scopes.truncate(saved_scope);
        self.t.ret = saved_ret;
        self.diverges = saved_div;
        self.loops = saved_loops;
        body_res?;
        for &(local, mode) in &frame.captures {
            if mode == CaptureMode::ByValue {
                let local_ty = self.resolve_vars(self.t.locals[local as usize].ty);
                let is_copy = !local_ty.is_scratch()
                    && !self.world.tys.has_infer(local_ty)
                    && crate::borrowck::is_copy_type(self.world, self.src, local_ty, self.t.def);
                if !is_copy {
                    for outer in self.closure_stack.iter_mut().rev() {
                        if local >= outer.min_local {
                            break;
                        }
                        if outer.kind != ClosureKind::Async {
                            outer.kind = ClosureKind::FnOnce;
                        }
                        if let Some(entry) = outer.captures.iter_mut().find(|(l, _)| *l == local) {
                            entry.1 = CaptureMode::ByValue;
                        }
                    }
                }
            }
        }
        let (kind, captures) = self.closure_captures(frame, body);
        let resolved_params: Vec<Ty> = param_tys.into_iter().map(|p| self.resolve_vars(p)).collect();
        let resolved_ret = self.resolve_vars(ret_ty);
        let id = self.world.closures.len() as u32;
        self.world.closures_by_parent.entry(self.t.def).or_default().push(id);
        self.world.closures.push(ClosureInfo {
            parent_def: self.t.def,
            node: closure,
            kind,
            is_move,
            captures,
            params: resolved_params,
            ret: resolved_ret,
            body,
            param_nodes: pat_nodes,
        });
        let enclosing_count = self.world.def_params[self.t.def as usize];
        let enclosing_args: Vec<Ty> = (0..enclosing_count).map(|i| self.world.tys.param(i)).collect();
        let closure_ty = self.world.tys.closure(id, &enclosing_args);
        self.set_res(closure, Res::Closure(id));
        self.set_ty(closure, closure_ty);
        Ok(closure_ty)
    }

    fn closure_captures(&mut self, frame: ClosureFrame, body: u32) -> (ClosureKind, Vec<ClosureCapture>) {
        let is_move = frame.is_move;
        let mut captures = Vec::with_capacity(frame.captures.len());
        let mut kind = frame.kind;
        let mut field_moves = None;
        let edition = self.items.files[self.t.file as usize]
            .file
            .edition
            .unwrap_or(nanorust_syntax::Edition::E2024);
        let precise = edition >= nanorust_syntax::Edition::E2021;
        for (local, mut mode) in frame.captures {
            let local_ty = self.t.locals[local as usize].ty;
            let root = self.shallow(local_ty);
            if precise
                && mode == CaptureMode::ByRef
                && self.world.tys.kind(root) == K::Ref
                && (self.src.first(body)..=body)
                    .filter(|&node| self.src.kind(node) == N::ExprPath && self.t.res(node) == Res::Local(local))
                    .all(|node| {
                        let adj = self.t.adj(node);
                        if adj.derefs != 0 {
                            return true;
                        }
                        let mut parent = node + 1;
                        while parent <= body && self.src.first(parent) > node {
                            parent += 1;
                        }
                        parent <= body
                            && self.src.first_child(parent) == Some(node)
                            && ((self.src.kind(parent) == N::ExprUnary && self.src.tok(self.src.lo(parent)) == T::Star)
                                || (self.src.kind(parent) == N::ExprMethod && adj.autoref == 0))
                    })
            {
                mode = CaptureMode::ByValue;
            }
            let drop_struct = self.world.tys.kind(root) == K::Adt && self.world.has_drop_impl(self.world.tys.a(root));
            if (self.world.tys.kind(root) == K::Tuple
                || (self.world.tys.kind(root) == K::Adt
                    && self.world.kind(self.world.tys.a(root)) == DefKind::Struct
                    && (!drop_struct || is_move)))
                && self
                    .closure_stack
                    .last()
                    .is_none_or(|outer| local >= outer.min_local || (kind == ClosureKind::Async && outer.kind == ClosureKind::Async))
            {
                let mut fields: Vec<(FieldPath, u32)> = Vec::new();
                for node in self.src.first(body)..=body {
                    if self.src.kind(node) != N::ExprPath || self.t.res(node) != Res::Local(local) {
                        continue;
                    }
                    let mut field = node + 1;
                    let Some((root, mut path)) = (field <= body).then(|| self.t.direct_field(self.src, field)).flatten() else {
                        fields.clear();
                        break;
                    };
                    assert_eq!(root, local);
                    while precise
                        && field < body
                        && self.src.kind(field + 1) == N::ExprField
                        && self.src.first_child(field + 1) == Some(field)
                    {
                        let ty = self.shallow(self.t.ty(field));
                        if self.world.tys.kind(ty) != K::Tuple
                            && !(self.world.tys.kind(ty) == K::Adt
                                && self.world.kind(self.world.tys.a(ty)) == DefKind::Struct
                                && !self.world.has_drop_impl(self.world.tys.a(ty)))
                        {
                            break;
                        }
                        let Some((_, next)) = self.t.direct_field(self.src, field + 1) else {
                            break;
                        };
                        field += 1;
                        path = next;
                    }
                    if !fields.iter().any(|(existing, _)| path.starts_with(existing)) {
                        fields.retain(|(existing, _)| !existing.starts_with(&path));
                        fields.push((path, field));
                    }
                }
                if !fields.is_empty() {
                    let moves =
                        field_moves.get_or_insert_with(|| crate::borrowck::closure_field_moves(self.world, self.src, &self.t, body));
                    let moved = |path: &FieldPath| {
                        moves
                            .iter()
                            .any(|(owner, fields)| *owner == local && fields.starts_with(path.as_slice()))
                    };
                    let consumes = !drop_struct && fields.iter().any(|(path, _)| moved(path));
                    if consumes {
                        if kind != ClosureKind::Async {
                            kind = ClosureKind::FnOnce;
                        }
                        if !precise {
                            mode = CaptureMode::ByValue;
                        }
                    }
                    let copies = is_move
                        && fields.iter().all(|&(_, node)| {
                            let ty = self.t.ty(node);
                            !ty.is_scratch() && crate::borrowck::is_copy_type(self.world, self.src, ty, self.t.def)
                        });
                    if precise && (consumes || copies) {
                        for (index, node) in fields {
                            let ty = self.t.ty(node);
                            let field_local = self.t.locals.len() as u32;
                            self.t.locals.push(Local {
                                ty,
                                node,
                                ..self.t.locals[local as usize]
                            });
                            let mode = if moved(&index) { CaptureMode::ByValue } else { mode };
                            let ty = match mode {
                                CaptureMode::ByValue => ty,
                                CaptureMode::ByRef => self.world.tys.reference(ty, false),
                                CaptureMode::ByMutRef => self.world.tys.reference(ty, true),
                            };
                            captures.push(ClosureCapture {
                                local: field_local,
                                mode,
                                ty,
                            });
                        }
                        continue;
                    }
                }
            }
            let cap_ty = match mode {
                CaptureMode::ByValue => local_ty,
                CaptureMode::ByRef => self.world.tys.reference(local_ty, false),
                CaptureMode::ByMutRef => self.world.tys.reference(local_ty, true),
            };
            captures.push(ClosureCapture { local, mode, ty: cap_ty });
        }
        (kind, captures)
    }

    fn check_callable(&mut self, arg: u32, param_tys: &[Ty], expect_ret: Expect) -> R<Ty> {
        if self.src.kind(arg) == N::ExprClosure {
            let closure_ty = self.check_closure(arg, Some(param_tys), expect_ret)?;
            let id = self.world.tys.a(closure_ty) as usize;
            let cargs = self.world.tys.args_of(closure_ty).to_vec();
            return Ok(self.world.subst_ty(self.world.closures[id].ret, &cargs));
        }
        let ty = self.check_expr(arg, Expect::None)?;
        let s = self.shallow(ty);
        let s_inner = if self.world.tys.kind(s).is_ref() {
            self.shallow(self.world.tys.inner(s))
        } else {
            s
        };
        match self.world.tys.kind(s_inner) {
            K::Closure => {
                let id = self.world.tys.a(s_inner) as usize;
                let cargs = self.world.tys.args_of(s_inner).to_vec();
                let inputs: Vec<Ty> = self.world.closures[id]
                    .params
                    .iter()
                    .map(|p| self.world.tys.subst(*p, &cargs))
                    .collect();
                let ret = self.world.subst_ty(self.world.closures[id].ret, &cargs);
                if inputs.len() != param_tys.len() {
                    return type_error("callable parameter count", arg);
                }
                for (&a, &b) in inputs.iter().zip(param_tys) {
                    if !self.unify(a, b) {
                        return self.mismatch(arg, b, a);
                    }
                }
                if let Expect::Has(exp) = expect_ret
                    && !self.unify(ret, exp)
                {
                    return self.mismatch(arg, exp, ret);
                }
                if self.world.tys.kind(s).is_ref() {
                    self.adj_mut(arg).derefs = 1;
                }
                Ok(ret)
            }
            K::FnDef => {
                let def = self.world.tys.a(s_inner);
                let generic = self.world.tys.args_of(s_inner).to_vec();
                let sig = self.world.ext_def_ty(def);
                if sig.is_none() || self.world.tys.kind(sig) != K::FnPtr {
                    return unsupported("callable fn item without signature", arg);
                }
                let sig = self.world.subst_ty(sig, &generic);
                let parts = self.world.tys.args_of(sig).to_vec();
                let (ret, inputs) = parts.split_last().expect("output");
                if inputs.len() != param_tys.len() {
                    return type_error("callable parameter count", arg);
                }
                for (&a, &b) in inputs.iter().zip(param_tys) {
                    if !self.unify(a, b) {
                        return self.mismatch(arg, b, a);
                    }
                }
                if let Expect::Has(exp) = expect_ret
                    && !self.unify(*ret, exp)
                {
                    return self.mismatch(arg, exp, *ret);
                }
                if let [input] = inputs
                    && self.has_unresolved(*input)
                    && self.world.name(def) == "into"
                    && self.world.path_def("core::convert::Into") == Some(self.world.def_parent[def as usize])
                    && let Some(from) = self.world.path_def("core::convert::From")
                {
                    self.unify_unique_trait_impl(from, &[*ret, *input])?;
                }
                let parent = self.world.def_parent[def as usize];
                if parent != NONE && self.world.kind(parent) == DefKind::Trait {
                    let count = self.world.def_params[parent as usize] as usize;
                    if count > 1 && count <= generic.len() {
                        self.unify_unique_trait_impl(parent, &generic[..count])?;
                    }
                }
                Ok(*ret)
            }
            K::FnPtr => {
                let parts = self.world.tys.args_of(s_inner).to_vec();
                let (ret, inputs) = parts.split_last().expect("output");
                if inputs.len() != param_tys.len() {
                    return type_error("callable parameter count", arg);
                }
                for (&a, &b) in inputs.iter().zip(param_tys) {
                    if !self.unify(a, b) {
                        return self.mismatch(arg, b, a);
                    }
                }
                if let Expect::Has(exp) = expect_ret
                    && !self.unify(*ret, exp)
                {
                    return self.mismatch(arg, exp, *ret);
                }
                Ok(*ret)
            }
            K::Param => {
                if let Some((_, inputs, ret)) = self.param_fn_bound(self.t.def, s_inner) {
                    if inputs.len() != param_tys.len() {
                        return type_error("callable parameter count", arg);
                    }
                    for (&a, &b) in inputs.iter().zip(param_tys) {
                        if !self.unify(a, b) {
                            return self.mismatch(arg, b, a);
                        }
                    }
                    if let Expect::Has(exp) = expect_ret
                        && !self.unify(ret, exp)
                    {
                        return self.mismatch(arg, exp, ret);
                    }
                    if self.world.tys.kind(s).is_ref() {
                        self.adj_mut(arg).derefs = 1;
                    }
                    return Ok(ret);
                }
                unsupported("expected callable", arg)
            }
            K::Adt | K::Dyn => {
                let sig = if self.world.tys.kind(s_inner) == K::Dyn {
                    self.world.dyn_fn_sig(self.world.tys.a(s_inner))
                } else {
                    self.opaque_fn_bound(s_inner)
                };
                if let Some((_, inputs, ret)) = sig {
                    if inputs.len() != param_tys.len() {
                        return type_error("callable parameter count", arg);
                    }
                    for (&a, &b) in inputs.iter().zip(param_tys) {
                        if !self.unify(a, b) {
                            return self.mismatch(arg, b, a);
                        }
                    }
                    if let Expect::Has(exp) = expect_ret
                        && !self.unify(ret, exp)
                    {
                        return self.mismatch(arg, exp, ret);
                    }
                    if self.world.tys.kind(s).is_ref() && self.world.tys.kind(s_inner) != K::Dyn {
                        self.adj_mut(arg).derefs = 1;
                    }
                    return Ok(ret);
                }
                unsupported("expected callable", arg)
            }
            _ => unsupported("expected callable", arg),
        }
    }

    fn is_simple_ctor_arg(&mut self, arg: u32) -> Option<u32> {
        if self.src.kind(arg) != N::ExprPath {
            return None;
        }
        let path = self.src.children(arg)[0];
        let segs = segments(&self.src, path);
        if segs.len() == 1 {
            let text = seg_name(&self.src, segs[0]);
            if matches!(text, "Some" | "Ok" | "Err") {
                let sym = self.sym(text);
                return crate::collect::lookup_in(self.world, self.items, self.tycx.module, sym, false, 0);
            }
        }
        None
    }

    fn peel_iter_stages(&self, mut node: u32) -> (u32, Vec<(String, Vec<u32>, u32)>) {
        let mut raw = Vec::new();
        loop {
            if self.src.kind(node) != N::ExprMethod {
                break;
            }
            let children = self.src.children(node);
            let base = children[0];
            let tok = self.src.hi(base) + 1;
            if self.src.tok(tok - 1) != T::Dot {
                break;
            }
            let mname = self.src.ident(tok);
            let margs: Vec<u32> = children[1..]
                .iter()
                .copied()
                .filter(|c| self.src.kind(*c) != N::GenericArgs)
                .collect();
            let is_stage = matches!(
                (mname, margs.len()),
                (
                    "filter" | "map" | "filter_map" | "take_while" | "skip_while" | "inspect" | "take" | "skip",
                    1
                ) | ("enumerate" | "copied" | "cloned", 0)
            );
            if !is_stage {
                break;
            }
            raw.push((mname.to_string(), margs, node));
            node = base;
        }
        raw.reverse();
        (node, raw)
    }

    fn unproven_iterator_ref(&mut self, ty: Ty) -> bool {
        if self.world.tys.kind(ty) != K::RefMut {
            return false;
        }
        let inner = self.world.tys.inner(ty);
        matches!(self.world.tys.kind(inner), K::Param | K::Alias)
            && self
                .world
                .lang_def("iterator")
                .is_some_and(|iter| !self.param_bounds(inner).iter().any(|(bound, _)| *bound == iter))
    }

    fn check_iter_chain(&mut self, base: u32, raw_stages: &[(String, Vec<u32>, u32)], require_closure_stage: bool) -> R<Option<IterChain>> {
        let has_closure_stage = raw_stages.iter().any(|(n, _, _)| {
            matches!(
                n.as_str(),
                "filter" | "map" | "filter_map" | "take_while" | "skip_while" | "inspect"
            )
        });
        if require_closure_stage && !has_closure_stage {
            return Ok(None);
        }
        let base_ty = self.check_expr(base, Expect::None)?;
        let base_ty_z = self.resolve_vars(base_ty);
        if self.world.tys.kind(base_ty_z).is_infer() {
            return Ok(None);
        }
        if self.unproven_iterator_ref(base_ty_z) {
            return Ok(None);
        }
        let mut builtin_base = false;
        let mut into_iter_def = NONE;
        let (base_iter_ty, base_item_ty) = if let Some(item) = self.repeat_with_item(base_ty_z) {
            (base_ty_z, item)
        } else if let Some(iterator_hash) = self.world.ext.lang.get("iterator").copied()
            && let Some(item_ty) = self.world.normalize(iterator_hash, base_ty_z, "Item")
        {
            (base_ty_z, self.world.normalize_deep(item_ty))
        } else if matches!(self.world.tys.kind(base_ty_z), K::Alias | K::Param)
            && let Some(iterator) = self.world.lang_def("iterator")
            && self.implemented(iterator, &[base_ty_z], 0)?
            && let Some(item) = self.iter_item_ty(base_ty_z, 0)
        {
            (base_ty_z, item)
        } else if self.world.tys.kind(base_ty_z) == K::Array {
            builtin_base = true;
            (base_ty_z, self.world.tys.inner(base_ty_z))
        } else if self.world.tys.kind(base_ty_z).is_ref()
            && matches!(self.world.tys.kind(self.world.tys.inner(base_ty_z)), K::Slice | K::Array)
        {
            builtin_base = true;
            let pointee = self.world.tys.inner(base_ty_z);
            let elem = self.world.tys.inner(pointee);
            let mutable = self.world.tys.kind(base_ty_z) == K::RefMut;
            (base_ty_z, self.world.tys.reference(elem, mutable))
        } else if let Some((into_iter, item)) = self.world.for_types(base_ty_z) {
            let Some(def) = self.world.lang_def("into_iter") else {
                return Ok(None);
            };
            into_iter_def = def;
            (into_iter, self.world.normalize_deep(item))
        } else {
            return Ok(None);
        };
        let opt_def = self.world.prelude_def("Option", true);
        let mut cur_item = base_item_ty;
        let mut stages = Vec::with_capacity(raw_stages.len());
        for (mname, margs, stage_node) in raw_stages {
            self.set_ty(*stage_node, base_iter_ty);
            match mname.as_str() {
                "filter" => {
                    let iref = self.world.tys.reference(cur_item, false);
                    self.check_callable(margs[0], &[iref], Expect::Has(Tys::BOOL))?;
                    stages.push(IterStage::Filter(margs[0]));
                }
                "map" => {
                    let out = self.check_callable(margs[0], &[cur_item], Expect::None)?;
                    stages.push(IterStage::Map(margs[0], out));
                    cur_item = out;
                }
                "filter_map" => {
                    let Some(od) = opt_def else { return Ok(None) };
                    let out_elem = self.fresh(K::Var);
                    let opt_ty = self.world.tys.adt(od, &[out_elem]);
                    self.check_callable(margs[0], &[cur_item], Expect::Has(opt_ty))?;
                    stages.push(IterStage::FilterMap(margs[0], opt_ty, out_elem));
                    cur_item = out_elem;
                }
                "take_while" => {
                    let iref = self.world.tys.reference(cur_item, false);
                    self.check_callable(margs[0], &[iref], Expect::Has(Tys::BOOL))?;
                    stages.push(IterStage::TakeWhile(margs[0]));
                }
                "skip_while" => {
                    let iref = self.world.tys.reference(cur_item, false);
                    self.check_callable(margs[0], &[iref], Expect::Has(Tys::BOOL))?;
                    stages.push(IterStage::SkipWhile(margs[0]));
                }
                "inspect" => {
                    let iref = self.world.tys.reference(cur_item, false);
                    self.check_callable(margs[0], &[iref], Expect::Has(Tys::UNIT))?;
                    stages.push(IterStage::Inspect(margs[0]));
                }
                "enumerate" => {
                    cur_item = self.world.tys.tuple(&[Tys::USIZE, cur_item]);
                    stages.push(IterStage::Enumerate);
                }
                "take" => {
                    let nty = self.check_expr(margs[0], Expect::Has(Tys::USIZE))?;
                    self.coerce(margs[0], nty, Tys::USIZE)?;
                    stages.push(IterStage::Take(margs[0]));
                }
                "skip" => {
                    let nty = self.check_expr(margs[0], Expect::Has(Tys::USIZE))?;
                    self.coerce(margs[0], nty, Tys::USIZE)?;
                    stages.push(IterStage::Skip(margs[0]));
                }
                "copied" => {
                    let s = self.shallow(cur_item);
                    if !self.world.tys.kind(s).is_ref() {
                        return Ok(None);
                    }
                    let inner = self.world.tys.inner(s);
                    stages.push(IterStage::Copied(inner));
                    cur_item = inner;
                }
                "cloned" => {
                    let s = self.shallow(cur_item);
                    if !self.world.tys.kind(s).is_ref() {
                        return Ok(None);
                    }
                    let inner = self.world.tys.inner(s);
                    let Some(clone_trait) = self.world.lang_def("clone").or_else(|| self.world.path_def("core::clone::Clone")) else {
                        return Ok(None);
                    };
                    let Some(clone_fn) = self.world.trait_method(clone_trait, "clone") else {
                        return Ok(None);
                    };
                    stages.push(IterStage::Cloned(inner, clone_fn));
                    cur_item = inner;
                }
                _ => return Ok(None),
            }
        }
        Ok(Some(IterChain {
            base,
            base_iter_ty,
            base_item_ty,
            builtin_base,
            into_iter_def,
            stages,
            out_item_ty: cur_item,
        }))
    }

    fn try_check_iter_pipeline_for(&mut self, body: u32, iter: u32) -> R<Option<IterChain>> {
        let (base, raw_stages) = self.peel_iter_stages(iter);
        if raw_stages.is_empty() {
            return Ok(None);
        }
        let has_closure_stage = raw_stages.iter().any(|(n, _, _)| {
            matches!(
                n.as_str(),
                "filter" | "map" | "filter_map" | "take_while" | "skip_while" | "inspect"
            )
        });
        if !has_closure_stage || crate::program::subtree_has_await(&self.src, body) {
            return Ok(None);
        }
        self.check_iter_chain(base, &raw_stages, true)
    }

    fn try_check_iter_chain_terminal(
        &mut self,
        expr: u32,
        receiver: u32,
        name: &str,
        args: &[u32],
        turbo: &[Ty],
        expect: Expect,
    ) -> R<Option<Ty>> {
        if name == "count" && args.is_empty() && turbo.is_empty() && self.src.kind(receiver) == N::ExprMethod {
            let rch = self.src.children(receiver);
            if rch.len() == 1 && self.src.tok(self.src.hi(rch[0])) == T::Dot && self.src.ident(self.src.hi(rch[0]) + 1) == "encode_utf16" {
                let base_ty = self.check_expr(rch[0], Expect::None)?;
                let bs = self.shallow(base_ty);
                let is_str_like = (self.world.tys.kind(bs).is_ref() && self.world.tys.inner(bs) == Tys::STR)
                    || (self.world.tys.kind(bs) == K::Adt && self.world.name(self.world.tys.a(bs)) == "String")
                    || (self.world.tys.kind(bs).is_ref()
                        && self.world.tys.kind(self.world.tys.inner(bs)) == K::Adt
                        && self.world.name(self.world.tys.a(self.world.tys.inner(bs))) == "String")
                    || bs == Tys::STR;
                if is_str_like {
                    self.set_res(expr, Res::Combinator(70));
                    return Ok(Some(Tys::USIZE));
                }
            }
        }
        let is_terminal = matches!(
            (name, args.len()),
            ("count" | "collect" | "sum" | "product" | "max" | "min" | "last" | "next", 0)
                | (
                    "any"
                        | "all"
                        | "find"
                        | "find_map"
                        | "position"
                        | "for_each"
                        | "partition"
                        | "try_for_each"
                        | "max_by"
                        | "min_by"
                        | "max_by_key"
                        | "min_by_key",
                    1
                )
                | ("fold", 2)
        );
        if !is_terminal {
            return Ok(None);
        }
        if name == "collect" {
            let hint = turbo.first().copied().unwrap_or_else(|| expect.ty());
            if !hint.is_none() {
                let target = self.normalize(hint);
                if self.world.tys.kind(target) == K::Adt && self.local_collect_item(target).is_some() {
                    return Ok(None);
                }
            }
        }
        let (base, raw_stages) = self.peel_iter_stages(receiver);
        let has_closure_stage = raw_stages.iter().any(|(n, _, _)| {
            matches!(
                n.as_str(),
                "filter" | "map" | "filter_map" | "take_while" | "skip_while" | "inspect"
            )
        });
        let terminal_is_closure = matches!(
            name,
            "any"
                | "all"
                | "find"
                | "find_map"
                | "position"
                | "fold"
                | "for_each"
                | "partition"
                | "try_for_each"
                | "max_by"
                | "min_by"
                | "max_by_key"
                | "min_by_key"
        );
        let terminal_always_pipeline = matches!(name, "sum" | "product" | "partition" | "try_for_each" | "fold");
        if !has_closure_stage
            && !terminal_always_pipeline
            && !(terminal_is_closure && !raw_stages.is_empty())
            && !(name == "collect" && !raw_stages.is_empty())
        {
            return Ok(None);
        }
        let Some(chain) = self.check_iter_chain(base, &raw_stages, false)? else {
            return Ok(None);
        };
        if raw_stages.is_empty() {
            let mut peeled = self.shallow(chain.base_iter_ty);
            while self.world.tys.kind(peeled).is_ref() {
                peeled = self.shallow(self.world.tys.inner(peeled));
            }
            let msym = self.world.syms.intern(name);
            if self.has_inherent_method(peeled, msym) {
                return Ok(None);
            }
        }
        let item = chain.out_item_ty;
        let opt_def = self.world.prelude_def("Option", true);
        let ord_def = self.world.path_def("core::cmp::Ordering");
        let (tag, out_ty) = match name {
            "count" => (40u8, Tys::USIZE),
            "collect" => {
                if turbo.len() > 1 {
                    return Ok(None);
                }
                let hint_ty = turbo.first().copied().unwrap_or_else(|| expect.ty());
                if !turbo.is_empty()
                    && let Expect::Has(target) = expect
                    && self.world.tys.kind(hint_ty) == K::Adt
                    && self.world.prelude_def("Result", true) == Some(self.world.tys.a(hint_ty))
                    && self.has_unresolved(hint_ty)
                {
                    let snap = self.snapshot();
                    if !self.unify(hint_ty, target) {
                        self.rollback(snap);
                    }
                }
                if !hint_ty.is_none() {
                    let h = self.normalize(hint_ty);
                    if let Some(tag) = self.resolve_collect_target(expr, item, h)? {
                        self.t.iter_chains.insert(expr, chain);
                        self.set_res(expr, Res::Combinator(tag));
                        return Ok(Some(h));
                    }
                    if self.world.tys.kind(h).is_infer()
                        || (self.world.tys.kind(h) == K::Adt && self.is_ext(self.world.tys.a(h)) && self.has_unresolved(item))
                    {
                        self.t.iter_chains.insert(expr, chain);
                        self.deferred_collects.push((expr, item, h));
                        return Ok(Some(h));
                    }
                    return Ok(None);
                }
                let out_var = self.fresh(K::Var);
                self.t.iter_chains.insert(expr, chain);
                self.deferred_collects.push((expr, item, out_var));
                return Ok(Some(out_var));
            }
            "sum" | "product" => {
                let item_s = self.shallow(item);
                let item_val = if self.world.tys.kind(item_s) == K::Ref {
                    self.world.tys.inner(item_s)
                } else {
                    item
                };
                let target = if let Some(&exp) = turbo.first() {
                    exp
                } else if !expect.ty().is_none() {
                    expect.ty()
                } else {
                    item_val
                };
                if !self.unify(target, item_val) {
                    return Ok(None);
                }
                let s = self.shallow(target);
                let k = self.world.tys.kind(s);
                if !(k.is_int() || k.is_float() || k == K::IntVar || k == K::FloatVar) {
                    return Ok(None);
                }
                (if name == "sum" { 44u8 } else { 45u8 }, target)
            }
            "any" => {
                self.check_callable(args[0], &[item], Expect::Has(Tys::BOOL))?;
                (46u8, Tys::BOOL)
            }
            "all" => {
                self.check_callable(args[0], &[item], Expect::Has(Tys::BOOL))?;
                (47u8, Tys::BOOL)
            }
            "find" => {
                let Some(od) = opt_def else { return Ok(None) };
                let iref = self.world.tys.reference(item, false);
                self.check_callable(args[0], &[iref], Expect::Has(Tys::BOOL))?;
                (48u8, self.world.tys.adt(od, &[item]))
            }
            "find_map" => {
                let Some(od) = opt_def else { return Ok(None) };
                let u = self.fresh(K::Var);
                let out = self.world.tys.adt(od, &[u]);
                self.check_callable(args[0], &[item], Expect::Has(out))?;
                (49u8, out)
            }
            "position" => {
                let Some(od) = opt_def else { return Ok(None) };
                self.check_callable(args[0], &[item], Expect::Has(Tys::BOOL))?;
                (50u8, self.world.tys.adt(od, &[Tys::USIZE]))
            }
            "fold" => {
                let init_ty = self.check_expr(args[0], expect)?;
                self.check_callable(args[1], &[init_ty, item], Expect::Has(init_ty))?;
                (51u8, init_ty)
            }
            "for_each" => {
                self.check_callable(args[0], &[item], Expect::Has(Tys::UNIT))?;
                (52u8, Tys::UNIT)
            }
            "partition" => {
                let expected = expect.ty();
                let mut collection = turbo.first().copied().unwrap_or(Ty::NONE);
                if !expected.is_none() {
                    let pair = self.shallow(expected);
                    if self.world.tys.kind(pair) == K::Tuple && self.world.tys.args_of(pair).len() == 2 {
                        for field in self.world.tys.args_small(pair) {
                            let field = self.shallow(field);
                            if (collection.is_none() || self.world.tys.kind(collection).is_infer())
                                && !self.world.tys.kind(field).is_infer()
                            {
                                collection = field;
                            }
                        }
                    }
                }
                if collection.is_none() || self.world.tys.kind(collection).is_infer() {
                    let Some(vd) = self.world.prelude_def("Vec", true) else {
                        return Ok(None);
                    };
                    let mut args = vec![item];
                    if let Some(g) = self.world.path_def("alloc::alloc::Global") {
                        args.push(self.world.tys.adt(g, &[]));
                    }
                    collection = self.world.tys.adt(vd, &args);
                } else if self.world.tys.kind(collection) == K::Adt
                    && self.world.prelude_def("Vec", true) == Some(self.world.tys.a(collection))
                    && let Some(&elem) = self.world.tys.args_of(collection).first()
                    && self.kind_of(elem) == K::Var
                {
                    self.unify(elem, item);
                } else if let Some(extend) = self.world.path_def("core::iter::traits::collect::Extend") {
                    self.unify_unique_trait_impl(extend, &[collection, item])?;
                }
                let out_ty = self.world.tys.tuple(&[collection, collection]);
                if !expected.is_none() && !self.unify(expected, out_ty) {
                    return self.mismatch(expr, expected, out_ty);
                }
                let iref = self.world.tys.reference(item, false);
                self.check_callable(args[0], &[iref], Expect::Has(Tys::BOOL))?;
                (68u8, out_ty)
            }
            "try_for_each" => {
                let res_ty = self.check_callable(args[0], &[item], expect)?;
                let rs = self.shallow(res_ty);
                if self.world.tys.kind(rs) != K::Adt {
                    return Ok(None);
                }
                let rname = self.world.name(self.world.tys.a(rs));
                if !matches!(rname, "Result" | "Option") {
                    return Ok(None);
                }
                if let Some(&ok_t) = self.world.tys.args_of(rs).first() {
                    let _ = self.unify(ok_t, Tys::UNIT);
                }
                (69u8, res_ty)
            }
            "max_by" | "min_by" => {
                let (Some(od), Some(ord)) = (opt_def, ord_def) else {
                    return Ok(None);
                };
                let ord_ty = self.world.tys.adt(ord, &[]);
                let iref = self.world.tys.reference(item, false);
                self.check_callable(args[0], &[iref, iref], Expect::Has(ord_ty))?;
                let tag = if name == "max_by" { 53u8 } else { 54u8 };
                (tag, self.world.tys.adt(od, &[item]))
            }
            "max_by_key" | "min_by_key" => {
                let Some(od) = opt_def else { return Ok(None) };
                let iref = self.world.tys.reference(item, false);
                let _key_ty = self.check_callable(args[0], &[iref], Expect::None)?;
                let tag = if name == "max_by_key" { 55u8 } else { 56u8 };
                (tag, self.world.tys.adt(od, &[item]))
            }
            "max" | "min" => {
                let Some(od) = opt_def else { return Ok(None) };
                let tag = if name == "max" { 57u8 } else { 58u8 };
                (tag, self.world.tys.adt(od, &[item]))
            }
            "last" => {
                let Some(od) = opt_def else { return Ok(None) };
                (59u8, self.world.tys.adt(od, &[item]))
            }
            "next" => {
                let Some(od) = opt_def else { return Ok(None) };
                (61u8, self.world.tys.adt(od, &[item]))
            }
            _ => return Ok(None),
        };
        self.t.iter_chains.insert(expr, chain);
        self.set_res(expr, Res::Combinator(tag));
        Ok(Some(out_ty))
    }

    #[allow(clippy::too_many_arguments)]
    fn try_check_combinator(
        &mut self,
        expr: u32,
        receiver: u32,
        recv_ty: Ty,
        name: &str,
        args: &[u32],
        turbo: &[Ty],
        expect: Expect,
    ) -> R<Option<Ty>> {
        if !turbo.is_empty() {
            return Ok(None);
        }
        let has_closure = args.iter().any(|&a| {
            self.src.kind(a) == N::ExprClosure
                || (self.src.kind(a) == N::ExprPath
                    && matches!(
                        name,
                        "filter"
                            | "sort_by"
                            | "sort_by_key"
                            | "sort_unstable_by"
                            | "sort_unstable_by_key"
                            | "retain"
                            | "max_by"
                            | "min_by"
                            | "max_by_key"
                            | "min_by_key"
                    ))
        });
        let ctor_arg = if !has_closure && args.len() == 1 && matches!(name, "map" | "map_err") {
            self.is_simple_ctor_arg(args[0])
        } else {
            None
        };
        let s = self.normalize(recv_ty);
        let opt_def = self.world.prelude_def("Option", true);
        let res_def = self.world.prelude_def("Result", true);
        let ord_def = self.world.path_def("core::cmp::Ordering");
        let vec_def = self.world.prelude_def("Vec", true);
        if !has_closure && ctor_arg.is_none() {
            let may_take_callable = matches!(
                name,
                "map"
                    | "and_then"
                    | "unwrap_or_else"
                    | "ok_or_else"
                    | "filter"
                    | "map_or_else"
                    | "is_some_and"
                    | "is_none_or"
                    | "map_or"
                    | "or_else"
                    | "inspect"
                    | "inspect_err"
                    | "map_err"
                    | "is_ok_and"
                    | "is_err_and"
                    | "any"
                    | "all"
                    | "find"
                    | "position"
                    | "find_map"
                    | "fold"
                    | "for_each"
                    | "partition_point"
                    | "sort_by"
                    | "sort_by_key"
                    | "sort_unstable_by"
                    | "sort_unstable_by_key"
                    | "binary_search_by"
                    | "binary_search_by_key"
                    | "retain"
                    | "max_by"
                    | "min_by"
                    | "max_by_key"
                    | "min_by_key"
            );
            if !may_take_callable {
                return Ok(None);
            }
            let has_closure_var = args.iter().any(|&a| {
                if self.src.kind(a) == N::ExprPath {
                    let path = self.src.children(a).first().copied().unwrap_or(NONE);
                    if path != NONE {
                        let segs = segments(&self.src, path);
                        if segs.len() == 1 {
                            let sym = self.world.syms.get(seg_name(&self.src, segs[0])).unwrap_or(NONE);
                            if let Some(local) = self.lookup_local(sym) {
                                let lt = self.shallow(self.t.locals[local as usize].ty);
                                let lk = self.world.tys.kind(lt);
                                if lk == K::Closure {
                                    return true;
                                }
                                if lk.is_ref() {
                                    let inner = self.world.tys.inner(lt);
                                    let inner_s = self.shallow(inner);
                                    return self.world.tys.kind(inner_s) == K::Closure;
                                }
                                return false;
                            }
                        } else if segs.len() >= 2 {
                            return true;
                        }
                    }
                }
                false
            });
            if !has_closure_var {
                return Ok(None);
            }
        }
        if self.world.tys.kind(s) == K::Adt && Some(self.world.tys.a(s)) == opt_def && self.world.tys.args_of(s).len() == 1 {
            let t = self.world.tys.arg(s, 0);
            let od = opt_def.unwrap();
            if let Some(ctor) = ctor_arg {
                if name == "map" && args.len() == 1 {
                    let parent = self.world.def_parent[ctor as usize];
                    let out = if Some(parent) == opt_def {
                        self.world.tys.adt(od, &[t])
                    } else if Some(parent) == res_def {
                        let rd = res_def.unwrap();
                        let other = self.fresh(K::Var);
                        if self.world.name(ctor) == "Ok" {
                            self.world.tys.adt(rd, &[t, other])
                        } else {
                            self.world.tys.adt(rd, &[other, t])
                        }
                    } else {
                        return Ok(None);
                    };
                    self.set_res(args[0], Res::Def(ctor));
                    self.set_ty(args[0], out);
                    self.set_res(expr, Res::Combinator(8));
                    return Ok(Some(self.world.tys.adt(od, &[out])));
                }
                return Ok(None);
            }
            match (name, args.len()) {
                ("map", 1) => {
                    let exp_u = match expect {
                        Expect::Has(e) => {
                            let es = self.shallow(e);
                            if self.world.tys.kind(es) == K::Adt && self.world.tys.a(es) == od && self.world.tys.args_of(es).len() == 1 {
                                Expect::Has(self.world.tys.arg(es, 0))
                            } else {
                                Expect::None
                            }
                        }
                        _ => Expect::None,
                    };
                    let u = self.check_callable(args[0], &[t], exp_u)?;
                    self.set_res(expr, Res::Combinator(0));
                    return Ok(Some(self.world.tys.adt(od, &[u])));
                }
                ("and_then", 1) => {
                    let u = match expect {
                        Expect::Has(e) => {
                            let es = self.shallow(e);
                            if self.world.tys.kind(es) == K::Adt && self.world.tys.a(es) == od && self.world.tys.args_of(es).len() == 1 {
                                self.world.tys.arg(es, 0)
                            } else {
                                self.fresh(K::Var)
                            }
                        }
                        _ => self.fresh(K::Var),
                    };
                    let out = self.world.tys.adt(od, &[u]);
                    self.check_callable(args[0], &[t], Expect::Has(out))?;
                    self.set_res(expr, Res::Combinator(1));
                    return Ok(Some(out));
                }
                ("unwrap_or_else", 1) => {
                    self.check_callable(args[0], &[], Expect::Has(t))?;
                    self.set_res(expr, Res::Combinator(2));
                    return Ok(Some(t));
                }
                ("ok_or_else", 1) => {
                    let Some(rd) = res_def else { return Ok(None) };
                    let exp_e = match expect {
                        Expect::Has(ex) => {
                            let es = self.shallow(ex);
                            if self.world.tys.kind(es) == K::Adt && self.world.tys.a(es) == rd && self.world.tys.args_of(es).len() == 2 {
                                Expect::Has(self.world.tys.arg(es, 1))
                            } else {
                                Expect::None
                            }
                        }
                        _ => Expect::None,
                    };
                    let e = self.check_callable(args[0], &[], exp_e)?;
                    self.set_res(expr, Res::Combinator(3));
                    return Ok(Some(self.world.tys.adt(rd, &[t, e])));
                }
                ("filter", 1) => {
                    let tref = self.world.tys.reference(t, false);
                    self.check_callable(args[0], &[tref], Expect::Has(Tys::BOOL))?;
                    self.set_res(expr, Res::Combinator(4));
                    return Ok(Some(s));
                }
                ("map_or_else", 2) => {
                    let d = match expect {
                        Expect::Has(e) => {
                            let d0 = self.check_callable(args[0], &[], Expect::Has(e))?;
                            self.coerce(args[0], d0, e)?;
                            self.check_callable(args[1], &[t], Expect::Has(e))?;
                            e
                        }
                        _ => {
                            let d0 = self.check_callable(args[0], &[], Expect::None)?;
                            let e1 = if self.is_coercible_ref(d0) { Expect::None } else { Expect::Has(d0) };
                            let d1 = self.check_callable(args[1], &[t], e1)?;
                            let snap = self.snapshot();
                            if self.unify(d0, d1) {
                                d0
                            } else {
                                self.rollback(snap);
                                if let Some(lub) = self.lub_ref(d0, d1) { lub } else { d0 }
                            }
                        }
                    };
                    self.set_res(expr, Res::Combinator(5));
                    return Ok(Some(d));
                }
                ("is_some_and", 1) => {
                    self.check_callable(args[0], &[t], Expect::Has(Tys::BOOL))?;
                    self.set_res(expr, Res::Combinator(6));
                    return Ok(Some(Tys::BOOL));
                }
                ("map_or", 2) => {
                    let d = match expect {
                        Expect::Has(e) => {
                            let d0 = self.check_expr(args[0], Expect::Has(e))?;
                            self.coerce(args[0], d0, e)?;
                            self.check_callable(args[1], &[t], Expect::Has(e))?;
                            e
                        }
                        _ => {
                            let d0 = self.check_expr(args[0], Expect::None)?;
                            if self.is_coercible_ref(d0) {
                                let d1 = self.check_callable(args[1], &[t], Expect::None)?;
                                let snap = self.snapshot();
                                if self.coerce(args[0], d0, d1).is_ok() {
                                    d1
                                } else {
                                    self.rollback(snap);
                                    if let Some(lub) = self.lub_ref(d0, d1) {
                                        self.coerce(args[0], d0, lub)?;
                                        lub
                                    } else {
                                        self.check_callable(args[1], &[t], Expect::Has(d0))?;
                                        d0
                                    }
                                }
                            } else {
                                self.check_callable(args[1], &[t], Expect::Has(d0))?;
                                d0
                            }
                        }
                    };
                    self.set_res(expr, Res::Combinator(7));
                    return Ok(Some(d));
                }
                ("is_none_or", 1) => {
                    self.check_callable(args[0], &[t], Expect::Has(Tys::BOOL))?;
                    self.set_res(expr, Res::Combinator(9));
                    return Ok(Some(Tys::BOOL));
                }
                ("or_else", 1) => {
                    self.check_callable(args[0], &[], Expect::Has(s))?;
                    self.set_res(expr, Res::Combinator(18));
                    return Ok(Some(s));
                }
                ("inspect", 1) => {
                    let tref = self.world.tys.reference(t, false);
                    self.check_callable(args[0], &[tref], Expect::Has(Tys::UNIT))?;
                    self.set_res(expr, Res::Combinator(19));
                    return Ok(Some(s));
                }
                _ => {}
            }
        }
        if self.world.tys.kind(s) == K::Adt && Some(self.world.tys.a(s)) == res_def && self.world.tys.args_of(s).len() == 2 {
            let t = self.world.tys.arg(s, 0);
            let e = self.world.tys.arg(s, 1);
            let rd = res_def.unwrap();
            if ctor_arg.is_some() {
                return Ok(None);
            }
            match (name, args.len()) {
                ("map", 1) => {
                    let exp_u = match expect {
                        Expect::Has(ex) => {
                            let es = self.shallow(ex);
                            if self.world.tys.kind(es) == K::Adt && self.world.tys.a(es) == rd && self.world.tys.args_of(es).len() == 2 {
                                Expect::Has(self.world.tys.arg(es, 0))
                            } else {
                                Expect::None
                            }
                        }
                        _ => Expect::None,
                    };
                    let u = self.check_callable(args[0], &[t], exp_u)?;
                    self.set_res(expr, Res::Combinator(10));
                    return Ok(Some(self.world.tys.adt(rd, &[u, e])));
                }
                ("map_err", 1) => {
                    let exp_f = match expect {
                        Expect::Has(ex) => {
                            let es = self.shallow(ex);
                            if self.world.tys.kind(es) == K::Adt && self.world.tys.a(es) == rd && self.world.tys.args_of(es).len() == 2 {
                                Expect::Has(self.world.tys.arg(es, 1))
                            } else {
                                Expect::None
                            }
                        }
                        _ => Expect::None,
                    };
                    let f = self.check_callable(args[0], &[e], exp_f)?;
                    self.set_res(expr, Res::Combinator(11));
                    return Ok(Some(self.world.tys.adt(rd, &[t, f])));
                }
                ("and_then", 1) => {
                    let u = match expect {
                        Expect::Has(ex) => {
                            let es = self.shallow(ex);
                            if self.world.tys.kind(es) == K::Adt && self.world.tys.a(es) == rd && self.world.tys.args_of(es).len() == 2 {
                                self.world.tys.arg(es, 0)
                            } else {
                                self.fresh(K::Var)
                            }
                        }
                        _ => self.fresh(K::Var),
                    };
                    let out = self.world.tys.adt(rd, &[u, e]);
                    self.check_callable(args[0], &[t], Expect::Has(out))?;
                    self.set_res(expr, Res::Combinator(12));
                    return Ok(Some(out));
                }
                ("or_else", 1) => {
                    let f = match expect {
                        Expect::Has(ex) => {
                            let es = self.shallow(ex);
                            if self.world.tys.kind(es) == K::Adt && self.world.tys.a(es) == rd && self.world.tys.args_of(es).len() == 2 {
                                self.world.tys.arg(es, 1)
                            } else {
                                self.fresh(K::Var)
                            }
                        }
                        _ => self.fresh(K::Var),
                    };
                    let out = self.world.tys.adt(rd, &[t, f]);
                    self.check_callable(args[0], &[e], Expect::Has(out))?;
                    self.set_res(expr, Res::Combinator(13));
                    return Ok(Some(out));
                }
                ("unwrap_or_else", 1) => {
                    self.check_callable(args[0], &[e], Expect::Has(t))?;
                    self.set_res(expr, Res::Combinator(14));
                    return Ok(Some(t));
                }
                ("is_ok_and", 1) => {
                    self.check_callable(args[0], &[t], Expect::Has(Tys::BOOL))?;
                    self.set_res(expr, Res::Combinator(15));
                    return Ok(Some(Tys::BOOL));
                }
                ("is_err_and", 1) => {
                    self.check_callable(args[0], &[e], Expect::Has(Tys::BOOL))?;
                    self.set_res(expr, Res::Combinator(16));
                    return Ok(Some(Tys::BOOL));
                }
                ("map_or_else", 2) => {
                    let d = match expect {
                        Expect::Has(ex) => {
                            let d0 = self.check_callable(args[0], &[e], Expect::Has(ex))?;
                            self.coerce(args[0], d0, ex)?;
                            self.check_callable(args[1], &[t], Expect::Has(ex))?;
                            ex
                        }
                        _ => {
                            let d0 = self.check_callable(args[0], &[e], Expect::None)?;
                            self.check_callable(args[1], &[t], Expect::Has(d0))?;
                            d0
                        }
                    };
                    self.set_res(expr, Res::Combinator(17));
                    return Ok(Some(d));
                }
                ("map_or", 2) => {
                    let d = match expect {
                        Expect::Has(ex) => {
                            let d0 = self.check_expr(args[0], Expect::Has(ex))?;
                            self.coerce(args[0], d0, ex)?;
                            self.check_callable(args[1], &[t], Expect::Has(ex))?;
                            ex
                        }
                        _ => {
                            let d0 = self.check_expr(args[0], Expect::None)?;
                            self.check_callable(args[1], &[t], Expect::Has(d0))?;
                            d0
                        }
                    };
                    self.set_res(expr, Res::Combinator(27));
                    return Ok(Some(d));
                }
                ("inspect", 1) => {
                    let tref = self.world.tys.reference(t, false);
                    self.check_callable(args[0], &[tref], Expect::Has(Tys::UNIT))?;
                    self.set_res(expr, Res::Combinator(28));
                    return Ok(Some(s));
                }
                ("inspect_err", 1) => {
                    let eref = self.world.tys.reference(e, false);
                    self.check_callable(args[0], &[eref], Expect::Has(Tys::UNIT))?;
                    self.set_res(expr, Res::Combinator(29));
                    return Ok(Some(s));
                }
                _ => {}
            }
        }
        if ctor_arg.is_some() {
            return Ok(None);
        }
        if name == "retain" && args.len() == 1 {
            let mut cur = s;
            let mut derefs = 0u8;
            while self.world.tys.kind(cur).is_ref() && derefs < 7 {
                cur = self.world.tys.inner(cur);
                derefs += 1;
            }
            if self.world.tys.kind(cur) == K::Adt && Some(self.world.tys.a(cur)) == vec_def && !self.world.tys.args_of(cur).is_empty() {
                let elem = self.world.tys.arg(cur, 0);
                let elem_ref = self.world.tys.reference(elem, false);
                self.check_callable(args[0], &[elem_ref], Expect::Has(Tys::BOOL))?;
                self.adj_mut(receiver).derefs = derefs;
                self.mark_place_mut_capture(receiver);
                self.set_res(expr, Res::Combinator(37));
                return Ok(Some(Tys::UNIT));
            }
        }
        if matches!(
            name,
            "partition_point"
                | "sort_by"
                | "sort_by_key"
                | "sort_unstable_by"
                | "sort_unstable_by_key"
                | "binary_search_by"
                | "binary_search_by_key"
        ) && ((matches!(name, "binary_search_by_key") && args.len() == 2)
            || (!matches!(name, "binary_search_by_key") && args.len() == 1))
        {
            let mut cur = s;
            let mut derefs = 0u8;
            let mut overloaded = 0u8;
            let mut slice_elem = None;
            loop {
                let k = self.world.tys.kind(cur);
                if k == K::Slice || k == K::Array {
                    slice_elem = Some(self.world.tys.inner(cur));
                    break;
                }
                let zonked = self.zonk(cur);
                if let Some((target, ov)) = self.world.deref_target(zonked)
                    && derefs < 7
                {
                    if ov {
                        overloaded |= 1 << derefs;
                    }
                    derefs += 1;
                    cur = target;
                } else {
                    break;
                }
            }
            if let Some(elem) = slice_elem {
                let elem_ref = self.world.tys.reference(elem, false);
                match name {
                    "partition_point" => {
                        self.check_callable(args[0], &[elem_ref], Expect::Has(Tys::BOOL))?;
                        let adj = self.adj_mut(receiver);
                        adj.derefs = derefs;
                        adj.overloaded = overloaded;
                        self.set_res(expr, Res::Combinator(30));
                        return Ok(Some(Tys::USIZE));
                    }
                    "sort_by" | "sort_unstable_by" => {
                        let Some(ord) = ord_def else { return Ok(None) };
                        let ord_ty = self.world.tys.adt(ord, &[]);
                        self.check_callable(args[0], &[elem_ref, elem_ref], Expect::Has(ord_ty))?;
                        let adj = self.adj_mut(receiver);
                        adj.derefs = derefs;
                        adj.overloaded = overloaded;
                        adj.autoref = 2;
                        self.mark_place_mut_capture(receiver);
                        self.set_res(expr, Res::Combinator(if name == "sort_by" { 31 } else { 33 }));
                        return Ok(Some(Tys::UNIT));
                    }
                    "sort_by_key" | "sort_unstable_by_key" => {
                        let _key_ty = self.check_callable(args[0], &[elem_ref], Expect::None)?;
                        let adj = self.adj_mut(receiver);
                        adj.derefs = derefs;
                        adj.overloaded = overloaded;
                        adj.autoref = 2;
                        self.mark_place_mut_capture(receiver);
                        self.set_res(expr, Res::Combinator(if name == "sort_by_key" { 32 } else { 34 }));
                        return Ok(Some(Tys::UNIT));
                    }
                    "binary_search_by" => {
                        let (Some(ord), Some(rd)) = (ord_def, res_def) else {
                            return Ok(None);
                        };
                        let ord_ty = self.world.tys.adt(ord, &[]);
                        self.check_callable(args[0], &[elem_ref], Expect::Has(ord_ty))?;
                        let adj = self.adj_mut(receiver);
                        adj.derefs = derefs;
                        adj.overloaded = overloaded;
                        self.set_res(expr, Res::Combinator(35));
                        return Ok(Some(self.world.tys.adt(rd, &[Tys::USIZE, Tys::USIZE])));
                    }
                    "binary_search_by_key" => {
                        let Some(rd) = res_def else { return Ok(None) };
                        let target_ref = self.check_expr(args[0], Expect::None)?;
                        let s_ref = self.shallow(target_ref);
                        let key_ty = if self.world.tys.kind(s_ref).is_ref() {
                            self.world.tys.inner(s_ref)
                        } else {
                            return Ok(None);
                        };
                        self.check_callable(args[1], &[elem_ref], Expect::Has(key_ty))?;
                        let adj = self.adj_mut(receiver);
                        adj.derefs = derefs;
                        adj.overloaded = overloaded;
                        self.set_res(expr, Res::Combinator(36));
                        return Ok(Some(self.world.tys.adt(rd, &[Tys::USIZE, Tys::USIZE])));
                    }
                    _ => {}
                }
            }
        }
        if matches!(
            name,
            "any" | "all" | "find" | "position" | "find_map" | "fold" | "for_each" | "max_by" | "min_by" | "max_by_key" | "min_by_key"
        ) {
            let iter_ty = self.resolve_vars(s);
            if self.unproven_iterator_ref(iter_ty) {
                return Ok(None);
            }
            if let Some(iterator_hash) = self.world.ext.lang.get("iterator").copied()
                && let Some(item_ty) = self.world.normalize(iterator_hash, iter_ty, "Item")
            {
                let item_ty = self.world.normalize_deep(item_ty);
                match (name, args.len()) {
                    ("any", 1) => {
                        self.check_callable(args[0], &[item_ty], Expect::Has(Tys::BOOL))?;
                        self.set_res(expr, Res::Combinator(20));
                        return Ok(Some(Tys::BOOL));
                    }
                    ("all", 1) => {
                        self.check_callable(args[0], &[item_ty], Expect::Has(Tys::BOOL))?;
                        self.set_res(expr, Res::Combinator(21));
                        return Ok(Some(Tys::BOOL));
                    }
                    ("find", 1) => {
                        let Some(od) = opt_def else { return Ok(None) };
                        let iref = self.world.tys.reference(item_ty, false);
                        self.check_callable(args[0], &[iref], Expect::Has(Tys::BOOL))?;
                        self.set_res(expr, Res::Combinator(22));
                        return Ok(Some(self.world.tys.adt(od, &[item_ty])));
                    }
                    ("position", 1) => {
                        let Some(od) = opt_def else { return Ok(None) };
                        self.check_callable(args[0], &[item_ty], Expect::Has(Tys::BOOL))?;
                        self.set_res(expr, Res::Combinator(23));
                        return Ok(Some(self.world.tys.adt(od, &[Tys::USIZE])));
                    }
                    ("find_map", 1) => {
                        let Some(od) = opt_def else { return Ok(None) };
                        let u = self.fresh(K::Var);
                        let out = self.world.tys.adt(od, &[u]);
                        self.check_callable(args[0], &[item_ty], Expect::Has(out))?;
                        self.set_res(expr, Res::Combinator(24));
                        return Ok(Some(out));
                    }
                    ("fold", 2) => {
                        let init_ty = self.check_expr(args[0], expect)?;
                        self.check_callable(args[1], &[init_ty, item_ty], Expect::Has(init_ty))?;
                        self.set_res(expr, Res::Combinator(25));
                        return Ok(Some(init_ty));
                    }
                    ("for_each", 1) => {
                        self.check_callable(args[0], &[item_ty], Expect::Has(Tys::UNIT))?;
                        self.set_res(expr, Res::Combinator(26));
                        return Ok(Some(Tys::UNIT));
                    }
                    ("max_by" | "min_by", 1) => {
                        let (Some(od), Some(ord)) = (opt_def, ord_def) else {
                            return Ok(None);
                        };
                        let ord_ty = self.world.tys.adt(ord, &[]);
                        let iref = self.world.tys.reference(item_ty, false);
                        self.check_callable(args[0], &[iref, iref], Expect::Has(ord_ty))?;
                        self.t.iter_chains.insert(
                            expr,
                            IterChain {
                                base: receiver,
                                base_iter_ty: iter_ty,
                                base_item_ty: item_ty,
                                builtin_base: false,
                                into_iter_def: NONE,
                                stages: Vec::new(),
                                out_item_ty: item_ty,
                            },
                        );
                        self.set_res(expr, Res::Combinator(if name == "max_by" { 53 } else { 54 }));
                        return Ok(Some(self.world.tys.adt(od, &[item_ty])));
                    }
                    ("max_by_key" | "min_by_key", 1) => {
                        let Some(od) = opt_def else { return Ok(None) };
                        let iref = self.world.tys.reference(item_ty, false);
                        let _ = self.check_callable(args[0], &[iref], Expect::None)?;
                        self.t.iter_chains.insert(
                            expr,
                            IterChain {
                                base: receiver,
                                base_iter_ty: iter_ty,
                                base_item_ty: item_ty,
                                builtin_base: false,
                                into_iter_def: NONE,
                                stages: Vec::new(),
                                out_item_ty: item_ty,
                            },
                        );
                        self.set_res(expr, Res::Combinator(if name == "max_by_key" { 55 } else { 56 }));
                        return Ok(Some(self.world.tys.adt(od, &[item_ty])));
                    }
                    _ => {}
                }
            }
        }
        Ok(None)
    }

    fn method_xs(&mut self, method: u32, generic: &[Ty]) -> Option<Ty> {
        let sig = self.world.ext_def_ty(method);
        if sig.is_none() {
            return None;
        }
        let sig = self.world.tys.subst(sig, generic);
        let inputs = self.world.tys.args_of(sig);
        if inputs.len() < 2 {
            return None;
        }
        Some(inputs[0])
    }

    fn expected_trait_arg(&mut self, method: u32, expect: Expect) -> Option<(usize, Ty)> {
        let Expect::Has(target) = expect else { return None };
        let sig = self.world.ext_def_ty(method);
        if sig.is_none() {
            return None;
        }
        let &output = self.world.tys.args_of(sig).last()?;
        if self.world.tys.kind(output) != K::Param {
            return None;
        }
        let target = self.resolve_vars(target);
        if self.has_unresolved(target) || self.world.tys.has_alias_or_opaque(target) || self.world.tys.kind(target) == K::Param {
            return None;
        }
        Some((self.world.tys.a(output) as usize, target))
    }

    fn trait_prefix_into(&mut self, trait_def: u32, method: u32, expect: Expect, out: &mut Vec<Ty>) -> R<()> {
        out.clear();
        let count = self.world.def_params[trait_def as usize] as usize;
        let range = self.world.param_kinds_range(trait_def);
        let expected = if count > 1 { self.expected_trait_arg(method, expect) } else { None };
        out.reserve(count.max(1));
        out.push(self.fresh(K::Var));
        for index in 1..count {
            let kind = range.and_then(|(s, len)| (index < len as usize).then(|| self.world.ext.param_kinds_pool[s as usize + index]));
            match (kind, expected) {
                (Some(nanorust_export::schema::PARAM_LIFETIME), _) => out.push(Tys::REGION),
                (Some(nanorust_export::schema::PARAM_CONST), _) => return unsupported("const generic trait", NONE),
                (_, Some((param, target))) if param == index => out.push(target),
                _ => out.push(self.fresh(K::Var)),
            }
        }
        Ok(())
    }

    fn trait_prefix(&mut self, trait_def: u32, method: u32, expect: Expect) -> R<Vec<Ty>> {
        let mut prefix = Vec::new();
        self.trait_prefix_into(trait_def, method, expect, &mut prefix)?;
        Ok(prefix)
    }

    fn fill_method_args_into(&mut self, method: u32, prefix_len: usize, out: &mut Vec<Ty>) -> R<()> {
        let total = self.world.def_params[method as usize] as usize;
        let range = self.world.param_kinds_range(method);
        out.reserve(total.saturating_sub(prefix_len));
        for index in prefix_len..total {
            let kind = range.and_then(|(s, len)| (index < len as usize).then(|| self.world.ext.param_kinds_pool[s as usize + index]));
            match kind {
                Some(nanorust_export::schema::PARAM_LIFETIME) => out.push(Tys::REGION),
                Some(nanorust_export::schema::PARAM_TYPE | nanorust_export::schema::PARAM_CONST) | None => out.push(self.fresh(K::Var)),
                _ => return unsupported("generic method parameter", NONE),
            }
        }
        Ok(())
    }

    fn fill_method_args(&mut self, method: u32, prefix: &[Ty]) -> R<Vec<Ty>> {
        let mut generic = prefix.to_vec();
        self.fill_method_args_into(method, prefix.len(), &mut generic)?;
        Ok(generic)
    }

    fn traits_in_scope(&mut self) -> std::rc::Rc<[u32]> {
        if let Some(found) = self.world.ext.scope_traits.get(&self.tycx.module) {
            return std::rc::Rc::clone(found);
        }
        let cur_crate = self.world.crate_root_of(self.tycx.module);
        let cache_key = u32::MAX - cur_crate;
        let mut out: Vec<u32> = match self.world.ext.scope_traits.get(&cache_key) {
            Some(crate_traits) => crate_traits.to_vec(),
            None => {
                let mut crate_traits = Vec::new();
                for def in 1..self.world.def_kind.len() as u32 {
                    if self.world.kind(def) == DefKind::Trait
                        && !self.is_ext(def)
                        && !self.items.body_trait_scopes.contains_key(&def)
                        && self.world.crate_root_of(def) == cur_crate
                    {
                        crate_traits.push(def);
                    }
                }
                self.world
                    .ext
                    .scope_traits
                    .insert(cache_key, std::rc::Rc::from(crate_traits.as_slice()));
                crate_traits
            }
        };
        let edition = self.items.files[self.t.file as usize].file.edition;
        for &(name, _) in crate::deps::PRELUDE_TYPES {
            if matches!(name, "Future" | "IntoFuture") && edition != Some(nanorust_syntax::Edition::E2024) {
                continue;
            }
            if let Some(def) = self.world.prelude_def(name, true)
                && self.world.kind(def) == DefKind::Trait
            {
                out.push(def);
            }
        }
        let mut scopes = vec![self.tycx.module];
        let mut index = 0;
        while index < scopes.len() {
            let module = scopes[index];
            index += 1;
            let mut ancestor = self.tycx.module;
            while ancestor != NONE && ancestor != module {
                let parent = self.world.def_parent[ancestor as usize];
                if parent == ancestor {
                    break;
                }
                ancestor = parent;
            }
            if self.world.ext.def_src.contains_key(&module) {
                out.extend(self.world.ext_module_traits(module));
                if module != self.tycx.module {
                    continue;
                }
            }
            if module != self.tycx.module {
                for (&(owner, _), &def) in self.world.types_ns.iter() {
                    if owner == module && self.world.kind(def) == DefKind::Trait {
                        out.push(def);
                    }
                }
            }
            let names: Vec<u32> = if ancestor == module {
                self.items
                    .uses
                    .range((module, 0)..=(module, u32::MAX))
                    .map(|(&(_, name), _)| name)
                    .collect()
            } else {
                self.items
                    .pub_uses
                    .iter()
                    .filter_map(|&(owner, name, _, _)| (owner == module).then_some(name))
                    .collect()
            };
            for name in names {
                if let Some(def) = crate::collect::lookup_in(self.world, self.items, self.tycx.module, name, true, 0)
                    && self.world.kind(def) == DefKind::Trait
                {
                    out.push(def);
                }
            }
            if let Some(globs) = self.items.globs.get(&module) {
                for glob in globs {
                    if glob.private && ancestor != module {
                        continue;
                    }
                    let src = self.items.files[glob.file as usize].src();
                    if let Some(crate::collect::PathRes::Def(target) | crate::collect::PathRes::Module(target)) =
                        crate::collect::resolve_module_path(self.world, self.items, module, &src, &glob.segments, 1)
                        && !scopes.contains(&target)
                    {
                        scopes.push(target);
                    }
                }
            }
        }
        out.sort();
        out.dedup();
        let rc: std::rc::Rc<[u32]> = std::rc::Rc::from(out);
        self.world.ext.scope_traits.insert(self.tycx.module, std::rc::Rc::clone(&rc));
        rc
    }

    fn param_bounds(&mut self, s: Ty) -> Vec<(u32, Vec<Ty>)> {
        let mut cursor = self.t.def;
        let mut raw_bounds = Vec::new();
        while cursor != NONE {
            self.world.load_ext_bounds_meta(cursor);
            if self.world.kind(cursor) == DefKind::Trait && s == self.world.tys.param(0) {
                let count = self.world.def_params[cursor as usize];
                let prefix = (0..count).map(|i| self.world.tys.param(i)).collect::<Vec<_>>();
                raw_bounds.push((cursor, prefix));
            }
            if let Some(found) = self.world.bounds.get(&cursor) {
                for (ty, trait_def, args) in found {
                    if *ty == s {
                        let mut prefix = Vec::with_capacity(args.len() + 1);
                        prefix.push(s);
                        prefix.extend_from_slice(args);
                        if !raw_bounds.iter().any(|(td, prior)| *td == *trait_def && *prior == prefix) {
                            raw_bounds.push((*trait_def, prefix));
                        }
                    }
                }
            }
            cursor = self.world.def_parent[cursor as usize];
            if cursor != NONE && matches!(self.world.kind(cursor), DefKind::Mod | DefKind::Crate) {
                break;
            }
        }
        if self.world.tys.kind(s) == K::Alias {
            let assoc = self.world.tys.a(s);
            let args = self.world.tys.args_small(s);
            self.world.load_ext_bounds_meta(assoc);
            let declared = self.world.bounds.get(&assoc).cloned().unwrap_or_default();
            self.world.load_ext_opaque_meta(assoc);
            let opaque = self.world.opaque_bounds.get(&assoc).cloned().unwrap_or_default();
            for (trait_def, bound_args) in declared.into_iter().map(|(_, td, args)| (td, args)).chain(opaque) {
                let mut prefix = Vec::with_capacity(bound_args.len() + 1);
                prefix.push(s);
                for arg in bound_args {
                    prefix.push(self.world.subst_ty(arg, &args));
                }
                if !raw_bounds.iter().any(|(td, prior)| *td == trait_def && *prior == prefix) {
                    raw_bounds.push((trait_def, prefix));
                }
            }
        }
        let mut all_bounds = raw_bounds.clone();
        for (trait_def, prefix) in raw_bounds {
            for (super_def, super_prefix) in self.world.supertraits(trait_def, &prefix) {
                if !all_bounds.iter().any(|(t, p)| *t == super_def && *p == super_prefix) {
                    all_bounds.push((super_def, super_prefix));
                }
            }
        }
        all_bounds
    }

    fn bound_args_match(&mut self, trait_def: u32, bound: &[Ty], args: &[Ty]) -> bool {
        if args.len() == 1 || (bound.len() == 1 && args[1..].iter().all(|&a| a == Tys::REGION)) {
            return true;
        }
        let snapshot = self.snapshot();
        let matches = if bound.len() == 1 && args.len() == 2 && self.world.trait_defaults_rhs_to_self(trait_def) {
            self.unify(bound[0], args[1])
        } else {
            bound.len() == args.len() && bound.iter().zip(args).skip(1).all(|(&a, &b)| self.unify(a, b))
        };
        if matches {
            return true;
        }
        self.rollback(snapshot);
        false
    }

    fn param_trait_visible(&mut self, trait_def: u32) -> bool {
        let module = self.tycx.module;
        if self.is_ext(trait_def) || self.world.def_parent[trait_def as usize] == module {
            return true;
        }
        self.module_imports_trait(trait_def)
    }

    fn module_imports_trait(&mut self, trait_def: u32) -> bool {
        let module = self.tycx.module;
        let name = self.world.def_name[trait_def as usize];
        if crate::collect::lookup_in(self.world, self.items, module, name, true, 0) == Some(trait_def) {
            return true;
        }
        self.items.uses.keys().any(|&(owner, alias)| {
            owner == module && crate::collect::lookup_in(self.world, self.items, module, alias, true, 0) == Some(trait_def)
        })
    }

    fn implemented(&mut self, trait_def: u32, args: &[Ty], depth: u32) -> R<bool> {
        if depth > 4 || args.is_empty() {
            return Ok(false);
        }
        let self_ty = self.zonk(args[0]);
        let kind = self.world.tys.kind(self_ty);
        if args.len() == 2
            && self_ty == args[1]
            && (self.world.path_eq(trait_def, "core::borrow::Borrow") || self.world.path_eq(trait_def, "core::borrow::BorrowMut"))
        {
            return Ok(true);
        }
        if kind == K::RefMut
            && (self.world.lang_def("clone") == Some(trait_def)
                || self.world.lang_def("copy") == Some(trait_def)
                || self.world.path_eq(trait_def, "core::clone::Clone")
                || self.world.path_eq(trait_def, "core::marker::Copy"))
        {
            return Ok(false);
        }
        if kind == K::Adt
            && self.world.tys.has_dyn(self_ty)
            && self.world.path_eq(self.world.tys.a(self_ty), "core::pin::Pin")
            && self.world.lang_def("future_trait") == Some(trait_def)
            && let &[pointer] = self.world.tys.args_of(self_ty)
            && let Some((target, _)) = self.world.deref_target(pointer)
            && self.world.tys.kind(target) == K::Dyn
            && !self.implemented(trait_def, &[target], depth + 1)?
        {
            return Ok(false);
        }
        if kind == K::Dyn {
            let dyn_id = self.world.tys.a(self_ty);
            if let Some((principal, pargs)) = self.world.dyn_principal_trait(dyn_id) {
                if principal == trait_def {
                    if args.len() > 1 && pargs.len() + 1 == args.len() {
                        let snap = self.snapshot();
                        let mut ok = true;
                        for (&a, &p) in args[1..].iter().zip(&pargs) {
                            if !self.unify(a, p) {
                                ok = false;
                                break;
                            }
                        }
                        if ok {
                            return Ok(true);
                        }
                        self.rollback(snap);
                    } else {
                        return Ok(true);
                    }
                }
                let mut prefix = Vec::with_capacity(pargs.len() + 1);
                prefix.push(self_ty);
                prefix.extend_from_slice(&pargs);
                for (super_def, _) in self.world.supertraits(principal, &prefix) {
                    if super_def == trait_def {
                        return Ok(true);
                    }
                }
            }
        }
        if kind == K::Alias {
            let assoc = self.world.tys.a(self_ty);
            self.world.load_ext_bounds_meta(assoc);
            let parent = self.world.def_parent[assoc as usize];
            if self.world.name(assoc) == "IntoIter"
                && (self.world.lang_def("into_iter") == Some(parent)
                    || self.world.path_eq(parent, "core::iter::traits::collect::IntoIterator"))
                && (self.world.lang_def("iterator") == Some(trait_def)
                    || self.world.path_eq(trait_def, "core::iter::traits::iterator::Iterator"))
            {
                return Ok(true);
            }
            let inner_args = self.world.tys.args_of(self_ty).to_vec();
            let mut direct: Vec<(u32, Vec<Ty>)> = Vec::new();
            let mut cursor = self.t.def;
            while cursor != NONE {
                if let Some(found) = self.world.bounds.get(&cursor) {
                    for (ty, bound, bargs) in found {
                        if *ty == self_ty {
                            if *bound == trait_def {
                                return Ok(true);
                            }
                            let mut prefix = Vec::with_capacity(bargs.len() + 1);
                            prefix.push(self_ty);
                            prefix.extend_from_slice(bargs);
                            direct.push((*bound, prefix));
                        }
                    }
                }
                cursor = self.world.def_parent[cursor as usize];
                if cursor != NONE && matches!(self.world.kind(cursor), DefKind::Mod | DefKind::Crate) {
                    break;
                }
            }
            if let Some(found) = self.world.bounds.get(&assoc).cloned() {
                for (_, bound, bargs) in found {
                    if bound == trait_def {
                        return Ok(true);
                    }
                    let mut prefix = Vec::with_capacity(bargs.len() + 1);
                    prefix.push(self_ty);
                    for a in bargs {
                        prefix.push(self.world.subst_ty(a, &inner_args));
                    }
                    direct.push((bound, prefix));
                }
            }
            self.world.load_ext_opaque_meta(assoc);
            if let Some(found) = self.world.opaque_bounds.get(&assoc).cloned() {
                for (bound, bargs) in found {
                    if bound == trait_def {
                        return Ok(true);
                    }
                    let mut prefix = Vec::with_capacity(bargs.len() + 1);
                    prefix.push(self_ty);
                    for a in bargs {
                        prefix.push(self.world.subst_ty(a, &inner_args));
                    }
                    direct.push((bound, prefix));
                }
            }
            for (bound, prefix) in direct {
                for (super_def, _) in self.world.supertraits(bound, &prefix) {
                    if super_def == trait_def {
                        return Ok(true);
                    }
                }
            }
        }
        if kind != K::Param && kind != K::Alias {
            let mut scope = self.t.def;
            while scope != NONE {
                if let Some(found) = self.world.bounds.get(&scope).cloned() {
                    for (ty, bound, bargs) in found {
                        if ty == self_ty {
                            let mut prefix = Vec::with_capacity(bargs.len() + 1);
                            prefix.push(self_ty);
                            prefix.extend_from_slice(&bargs);
                            if bound == trait_def && self.bound_args_match(trait_def, &prefix, args) {
                                return Ok(true);
                            }
                            for (super_def, sargs) in self.world.supertraits(bound, &prefix) {
                                if super_def == trait_def && self.bound_args_match(trait_def, &sargs, args) {
                                    return Ok(true);
                                }
                            }
                        }
                    }
                }
                let next = self.world.def_parent[scope as usize];
                if next == scope || matches!(self.world.kind(next), DefKind::Mod | DefKind::Crate) {
                    break;
                }
                scope = next;
            }
        }
        if kind == K::Param {
            for (bound, prefix) in self.param_bounds(self_ty) {
                if bound == trait_def && self.bound_args_match(trait_def, &prefix, args) {
                    return Ok(true);
                }
            }
            if depth >= 3 {
                return Ok(false);
            }
            for &imp in &*self.world.trait_impls_for_owned(trait_def, self_ty) {
                let Some(impl_self) = self.world.impl_self.get(&imp).copied() else {
                    continue;
                };
                if self.world.tys.kind(impl_self) != K::Param {
                    continue;
                }
                let Some(bounds) = self.world.bounds.get(&imp).cloned() else {
                    continue;
                };
                if bounds.is_empty() {
                    continue;
                }
                let snapshot = self.snapshot();
                let generic = self.fresh_args(imp)?;
                let pattern = self.world.tys.subst(impl_self, &generic);
                let mut fits = self.unify(pattern, self_ty);
                if fits
                    && let Some((_, impl_args)) = self.world.impl_trait.get(&imp).cloned()
                    && impl_args.len() + 1 == args.len()
                {
                    for (impl_arg, arg) in impl_args.iter().zip(args.iter().skip(1)) {
                        let sub = self.world.tys.subst(*impl_arg, &generic);
                        if !self.unify(sub, *arg) {
                            fits = false;
                            break;
                        }
                    }
                }
                if fits {
                    let mut saw_bound = false;
                    for (bty, btrait, bargs) in bounds {
                        if self.world.def_hash.get(&btrait).is_some_and(|h| {
                            ["sized", "meta_sized", "pointee_sized"]
                                .iter()
                                .any(|key| self.world.ext.lang.get(*key) == Some(h))
                        }) {
                            continue;
                        }
                        saw_bound = true;
                        let sub_bty = self.world.tys.subst(bty, &generic);
                        let sub_self = self.zonk(sub_bty);
                        let mut pred_args = Vec::with_capacity(bargs.len() + 1);
                        pred_args.push(sub_self);
                        for a in bargs {
                            let sub_a = self.world.tys.subst(a, &generic);
                            pred_args.push(self.zonk(sub_a));
                        }
                        if !self.implemented(btrait, &pred_args, depth + 1)? {
                            fits = false;
                            break;
                        }
                    }
                    if !saw_bound {
                        fits = false;
                    }
                }
                if fits && let Some(projections) = self.world.proj_bounds.get(&imp).cloned() {
                    for (subject, bound, name, expected) in projections {
                        let name = self.world.syms.str(name).to_string();
                        let Some(assoc) = self.world.trait_assoc_def(bound, &name) else {
                            fits = false;
                            break;
                        };
                        let subject = self.world.tys.subst(subject, &generic);
                        let alias = self.world.tys.intern(K::Alias, assoc, 0, &[subject]);
                        let actual = self.normalize(alias);
                        let expected = self.world.tys.subst(expected, &generic);
                        if !self.unify(actual, expected) {
                            fits = false;
                            break;
                        }
                    }
                }
                self.rollback(snapshot);
                if fits {
                    return Ok(true);
                }
            }
            if let Some(trait_hash) = self.world.def_hash.get(&trait_def).copied() {
                let rows = self.world.impl_rows_for(trait_hash, self_ty);
                for &(rec_id, row, blanket) in rows.iter() {
                    if !blanket {
                        continue;
                    }
                    let Some(self_args) = self.world.impl_self_and_args(rec_id, row) else {
                        continue;
                    };
                    let (impl_def, impl_self, ref impl_args) = *self_args;
                    if self.world.tys.kind(impl_self) != K::Param {
                        continue;
                    }
                    let Some(preds) = self.world.impl_trait_preds(rec_id, row) else {
                        continue;
                    };
                    let snapshot = self.snapshot();
                    let generic = self.fresh_args(impl_def)?;
                    let pattern = self.world.tys.subst(impl_self, &generic);
                    let mut fits = self.unify(pattern, self_ty);
                    if fits && impl_args.len() == args.len() {
                        for (impl_arg, arg) in impl_args.iter().zip(args).skip(1) {
                            let impl_arg = self.world.tys.subst(*impl_arg, &generic);
                            if !self.unify(impl_arg, *arg) {
                                fits = false;
                                break;
                            }
                        }
                    }
                    if fits {
                        let mut saw_non_marker = false;
                        for &(pred_trait, ref pred_args) in preds.iter() {
                            if self.world.ext.lang.get("sized") == Some(&pred_trait)
                                || self.world.ext.marker_hashes[..self.world.ext.marker_hashes_len].contains(&pred_trait)
                            {
                                continue;
                            }
                            saw_non_marker = true;
                            let pred_args: Vec<Ty> = pred_args.iter().map(|arg| self.world.tys.subst(*arg, &generic)).collect();
                            let Some(pred_def) = self.world.def_for_hash(pred_trait) else {
                                fits = false;
                                break;
                            };
                            if !self.implemented(pred_def, &pred_args, depth + 1)? {
                                fits = false;
                                break;
                            }
                        }
                        if !saw_non_marker {
                            fits = false;
                        }
                    }
                    self.rollback(snapshot);
                    if fits {
                        return Ok(true);
                    }
                }
            }
            return Ok(false);
        }
        if kind == K::Adt {
            let adt_def = self.world.tys.a(self_ty);
            if self.world.kind(adt_def) == DefKind::Opaque {
                self.world.load_ext_opaque_meta(adt_def);
                if let Some(bounds) = self.world.opaque_bounds.get(&adt_def).cloned() {
                    if bounds.iter().any(|(td, _)| *td == trait_def) {
                        return Ok(true);
                    }
                    let oargs = self.world.tys.args_of(self_ty).to_vec();
                    for (td, bargs) in &bounds {
                        let mut prefix = Vec::with_capacity(bargs.len() + 1);
                        prefix.push(self_ty);
                        for &a in bargs {
                            prefix.push(self.world.subst_ty(a, &oargs));
                        }
                        if self.world.supertraits(*td, &prefix).iter().any(|(st, _)| *st == trait_def) {
                            return Ok(true);
                        }
                    }
                    let is_into_future = self.world.lang_def("into_future") == Some(trait_def)
                        || self.world.path_eq(trait_def, "core::future::into_future::IntoFuture")
                        || self.world.path_eq(trait_def, "core::future::IntoFuture");
                    if is_into_future {
                        let fut_def = self
                            .world
                            .lang_def("future_trait")
                            .or_else(|| self.world.path_def("core::future::future::Future"))
                            .or_else(|| self.world.path_def("core::future::Future"));
                        if fut_def.is_some_and(|fd| bounds.iter().any(|(td, _)| *td == fd)) {
                            return Ok(true);
                        }
                    }
                    let is_into_iter = self.world.path_eq(trait_def, "core::iter::traits::collect::IntoIterator")
                        || self.world.path_def("core::iter::IntoIterator") == Some(trait_def);
                    if is_into_iter
                        && let Some(iter_def) = self.world.lang_def("iterator")
                        && bounds.iter().any(|(td, _)| *td == iter_def)
                    {
                        return Ok(true);
                    }
                }
            }
        }
        if kind == K::Tuple {
            let is_clone = self.world.lang_def("clone") == Some(trait_def) || self.world.path_eq(trait_def, "core::clone::Clone");
            if is_clone {
                let elems = self.world.tys.args_of(self_ty).to_vec();
                for elem in elems {
                    if !self.implemented(trait_def, &[elem], depth + 1)? {
                        return Ok(false);
                    }
                }
                return Ok(true);
            }
        }
        if kind == K::Closure {
            let id = self.world.tys.a(self_ty) as usize;
            let ckind = self.world.closures[id].kind;
            if ckind == ClosureKind::Async {
                let is_future = self.world.lang_def("future_trait") == Some(trait_def)
                    || self.world.path_eq(trait_def, "core::future::future::Future")
                    || self.world.path_eq(trait_def, "core::future::Future");
                let is_into_future = self.world.lang_def("into_future") == Some(trait_def)
                    || self.world.path_eq(trait_def, "core::future::into_future::IntoFuture")
                    || self.world.path_eq(trait_def, "core::future::IntoFuture");
                if is_future || is_into_future {
                    return Ok(true);
                }
                if self.fn_trait_kind(trait_def).is_some() {
                    return Ok(false);
                }
            } else if let Some(req) = self.fn_trait_kind(trait_def) {
                let ok = match req {
                    ClosureKind::FnOnce => true,
                    ClosureKind::FnMut => matches!(ckind, ClosureKind::Fn | ClosureKind::FnMut),
                    ClosureKind::Fn => ckind == ClosureKind::Fn,
                    ClosureKind::Async => false,
                };
                return Ok(ok);
            }
            if let Some(hash) = self.world.def_hash.get(&trait_def).copied()
                && [
                    "sized",
                    "meta_sized",
                    "pointee_sized",
                    "send",
                    "sync",
                    "unpin",
                    "freeze",
                    "copy",
                    "clone",
                ]
                .iter()
                .any(|lang| self.world.ext.lang.get(*lang) == Some(&hash))
            {
                return Ok(true);
            }
        }
        let cacheable = args.len() == 1 && !self.world.tys.has_infer(self_ty) && !self.world.tys.has_param(self_ty);
        if cacheable {
            self.world.sync_ext_caches();
            if let Some(&cached) = self.world.ext.implemented_cache.get(&(trait_def, self_ty)) {
                return Ok(cached);
            }
        }
        if kind.is_infer() {
            if let Some(hash) = self.world.def_hash.get(&trait_def).copied()
                && ["sized", "meta_sized", "pointee_sized", "send", "sync", "unpin", "freeze"]
                    .iter()
                    .any(|lang| self.world.ext.lang.get(*lang) == Some(&hash))
            {
                return Ok(true);
            }
            if let Some(hash) = self.world.def_hash.get(&trait_def).copied()
                && ["from", "try_from"].iter().any(|name| {
                    self.world
                        .path_def(if *name == "from" {
                            "core::convert::From"
                        } else {
                            "core::convert::TryFrom"
                        })
                        .and_then(|d| self.world.def_hash.get(&d).copied())
                        == Some(hash)
                })
            {
                return Ok(true);
            }
            return Ok(false);
        }
        let self_adt_def = if kind == K::Adt { self.world.tys.a(self_ty) } else { NONE };
        let self_concrete_kind = !kind.is_infer()
            && !matches!(kind, K::Alias | K::Param | K::Array | K::ArrayConst | K::FnDef | K::FnPtr)
            && !(kind == K::Adt && self.world.kind(self_adt_def) == DefKind::Opaque);
        for &imp in &*self.world.trait_impls_for_owned(trait_def, self_ty) {
            let Some(impl_self) = self.world.impl_self.get(&imp).copied() else {
                continue;
            };
            if self_concrete_kind {
                let ik = self.world.tys.kind(impl_self);
                if !matches!(ik, K::Param | K::Alias | K::Array | K::ArrayConst | K::FnDef | K::FnPtr)
                    && (ik != kind
                        || (ik == K::Adt
                            && self.world.tys.a(impl_self) != self_adt_def
                            && self.world.kind(self.world.tys.a(impl_self)) != DefKind::Opaque))
                {
                    continue;
                }
            }
            let snapshot = self.snapshot();
            let generic = self.fresh_args(imp)?;
            let pattern = self.world.tys.subst(impl_self, &generic);
            let mut fits = self.unify(pattern, self_ty);
            if fits
                && let Some((_, impl_args)) = self.world.impl_trait.get(&imp).cloned()
                && impl_args.len() + 1 == args.len()
            {
                for (impl_arg, arg) in impl_args.iter().zip(args.iter().skip(1)) {
                    let sub = self.world.tys.subst(*impl_arg, &generic);
                    if !self.unify(sub, *arg) {
                        fits = false;
                        break;
                    }
                }
            }
            let ik = self.world.tys.kind(impl_self);
            let is_blanket = ik == K::Param
                || (ik.is_ref() && self.world.tys.has_param(impl_self))
                || (ik == K::Adt
                    && self.world.lang_def("owned_box") == Some(self.world.tys.a(impl_self))
                    && self
                        .world
                        .tys
                        .args_of(impl_self)
                        .first()
                        .copied()
                        .is_some_and(|t| self.world.tys.kind(t) == K::Param));
            if fits && self.world.proj_bounds.contains_key(&imp) && generic.iter().any(|&t| self.has_unresolved(t)) {
                self.apply_def_projections_inner(imp, &generic, NONE, false)?;
            }
            if fits && let Some(bounds) = self.world.bounds.get(&imp).cloned() {
                for (bty, btrait, bargs) in bounds {
                    if !is_blanket && (btrait != trait_def || self.world.tys.kind(bty) != K::Param) {
                        continue;
                    }
                    let sub_bty = self.world.tys.subst(bty, &generic);
                    let sub_self = self.zonk(sub_bty);
                    let mut pred_args = Vec::with_capacity(bargs.len() + 1);
                    pred_args.push(sub_self);
                    for a in bargs {
                        let sub_a = self.world.tys.subst(a, &generic);
                        pred_args.push(self.zonk(sub_a));
                    }
                    if !self.implemented(btrait, &pred_args, depth + 1)? {
                        fits = false;
                        break;
                    }
                }
            }
            self.rollback(snapshot);
            if fits {
                if cacheable {
                    self.world.ext.implemented_cache.insert((trait_def, self_ty), true);
                }
                return Ok(true);
            }
        }
        if !self.is_ext(trait_def) {
            if cacheable {
                self.world.ext.implemented_cache.insert((trait_def, self_ty), false);
            }
            return Ok(false);
        }
        let Some(trait_hash) = self.world.def_hash.get(&trait_def).copied() else {
            return Ok(false);
        };
        if self.world.ext.lang.get("sized") == Some(&trait_hash) {
            return Ok(!crate::layout::is_unsized(self.world, self_ty, 0));
        }
        let marker = self.world.ext.marker_hashes[..self.world.ext.marker_hashes_len].contains(&trait_hash);
        if marker {
            return Ok(true);
        }
        let rows = self.world.impl_rows_for(trait_hash, self_ty);
        for &(rec_id, row, blanket) in rows.iter() {
            let Some(self_args) = self.world.impl_self_and_args(rec_id, row) else {
                continue;
            };
            let (impl_def, impl_self, ref impl_args) = *self_args;
            let ik = self.world.tys.kind(impl_self);
            if self_concrete_kind
                && !matches!(ik, K::Param | K::Alias | K::Array | K::ArrayConst | K::FnDef | K::FnPtr)
                && (ik != kind
                    || (ik == K::Adt
                        && self.world.tys.a(impl_self) != self_adt_def
                        && self.world.kind(self.world.tys.a(impl_self)) != DefKind::Opaque))
            {
                continue;
            }
            let snapshot = self.snapshot();
            let generic = self.fresh_args(impl_def)?;
            let pattern = self.world.tys.subst(impl_self, &generic);
            let mut fits = self.unify(pattern, self_ty);
            if fits && impl_args.len() == args.len() {
                for (impl_arg, arg) in impl_args.iter().zip(args).skip(1) {
                    let impl_arg = self.world.tys.subst(*impl_arg, &generic);
                    if !self.unify(impl_arg, *arg) {
                        fits = false;
                        break;
                    }
                }
            }
            let pointer_param = if fits
                && ik == K::Adt
                && (self.is_owning_pointer(self.world.tys.a(impl_self))
                    || self.world.path_eq(self.world.tys.a(impl_self), "core::pin::Pin"))
            {
                self.world
                    .tys
                    .args_of(impl_self)
                    .first()
                    .copied()
                    .filter(|&t| self.world.tys.kind(t) == K::Param)
            } else {
                None
            };
            let ref_param = ik.is_ref() && self.world.tys.kind(self.world.tys.inner(impl_self)) == K::Param;
            let check_all = blanket || ref_param || pointer_param.is_some();
            if fits && (check_all || (ik == K::Adt && self.world.tys.has_dyn(self_ty))) {
                let Some(preds) = self.world.impl_trait_preds(rec_id, row) else {
                    self.rollback(snapshot);
                    continue;
                };
                for &(pred_trait, ref pred_args) in preds.iter() {
                    if !check_all {
                        let Some(&subject) = pred_args.first() else { continue };
                        if self.world.tys.kind(subject) != K::Alias {
                            continue;
                        }
                        let subject = self.world.tys.subst(subject, &generic);
                        let projected = self.zonk(subject);
                        if self.world.tys.kind(projected) != K::Dyn {
                            continue;
                        }
                    }
                    if self.world.ext.lang.get("meta_sized") == Some(&pred_trait)
                        && let [subject] = pred_args.as_slice()
                        && pointer_param == Some(*subject)
                        && self.world.lang_def("clone") == Some(trait_def)
                        && self.world.lang_def("owned_box") != Some(self.world.tys.a(impl_self))
                        && self
                            .world
                            .tys
                            .args_of(self_ty)
                            .first()
                            .is_some_and(|&t| self.world.tys.kind(t) == K::Param)
                    {
                        continue;
                    }
                    let pred_args: Vec<Ty> = pred_args.iter().map(|arg| self.world.tys.subst(*arg, &generic)).collect();
                    let Some(pred_def) = self.world.def_for_hash(pred_trait) else {
                        fits = false;
                        break;
                    };
                    if !self.implemented(pred_def, &pred_args, depth + 1)? {
                        fits = false;
                        break;
                    }
                }
            }
            self.rollback(snapshot);
            if fits {
                if cacheable {
                    self.world.ext.implemented_cache.insert((trait_def, self_ty), true);
                }
                return Ok(true);
            }
        }
        if cacheable {
            self.world.ext.implemented_cache.insert((trait_def, self_ty), false);
        }
        Ok(false)
    }

    fn scope_trait_method_index(&mut self) -> std::rc::Rc<FastMap<u32, Vec<(u32, u32)>>> {
        let module = self.tycx.module;
        if let Some(found) = self.world.ext.scope_trait_methods.get(&module) {
            return std::rc::Rc::clone(found);
        }
        let traits = self.traits_in_scope();
        let mut index: FastMap<u32, Vec<(u32, u32)>> = FastMap::default();
        for &trait_def in traits.iter() {
            let methods = self.world.trait_all_self_methods(trait_def);
            for &(sym, method) in methods.iter() {
                let entry = index.entry(sym).or_default();
                if !entry.iter().any(|&(t, m)| t == trait_def && m == method) {
                    entry.push((trait_def, method));
                }
            }
        }
        let rc = std::rc::Rc::new(index);
        self.world.ext.scope_trait_methods.insert(module, std::rc::Rc::clone(&rc));
        rc
    }

    fn same_object_bounds(&mut self, left: Ty, right: Ty) -> bool {
        let left = self.shallow(left);
        let right = self.shallow(right);
        if left == right {
            return true;
        }
        match (self.world.tys.kind(left), self.world.tys.kind(right)) {
            (K::Dyn, K::Dyn) => {
                let a = self.world.dyn_preds_of(self.world.tys.a(left)).expect("receiver predicates");
                let b = self.world.dyn_preds_of(self.world.tys.a(right)).expect("receiver predicates");
                a.len() == b.len() && a.iter().all(|p| b.iter().any(|q| (p.0, p.1) == (q.0, q.1)))
            }
            (a, b) if a.is_ref() && b.is_ref() => self.same_object_bounds(self.world.tys.inner(left), self.world.tys.inner(right)),
            (K::Adt, K::Adt) => {
                let a = self.world.tys.args_small(left);
                let b = self.world.tys.args_small(right);
                a.iter().zip(b.iter()).all(|(&x, &y)| self.same_object_bounds(x, y))
            }
            _ => true,
        }
    }

    fn dyn_receiver_score(&mut self, xs: Ty, receiver: Ty) -> Option<usize> {
        let xs_s = self.shallow(xs);
        let recv_s = self.shallow(receiver);
        let xk = self.world.tys.kind(xs_s);
        let rk = self.world.tys.kind(recv_s);
        let (dx, dr) = if xk == K::Dyn && rk == K::Dyn {
            (xs_s, recv_s)
        } else if (xk == K::Ref && rk == K::Ref) || (xk == K::RefMut && rk == K::RefMut) {
            let xi = self.shallow(self.world.tys.inner(xs_s));
            let ri = self.shallow(self.world.tys.inner(recv_s));
            if self.world.tys.kind(xi) == K::Dyn && self.world.tys.kind(ri) == K::Dyn {
                (xi, ri)
            } else {
                return None;
            }
        } else {
            return None;
        };
        let da = self.world.tys.a(dx);
        let db = self.world.tys.a(dr);
        let (ta, args_a) = self.world.dyn_principal_trait(da)?;
        let (tb, args_b) = self.world.dyn_principal_trait(db)?;
        if ta != tb || args_a.len() != args_b.len() {
            return None;
        }
        let pa = self.world.dyn_preds_of(da).map(|p| p.to_vec())?;
        let pb = self.world.dyn_preds_of(db).map(|p| p.to_vec())?;
        let mut auto_count = 0usize;
        for (pkind, phash, _, _) in &pa {
            if *pkind == 0 {
                if !pb.iter().any(|(kb, hb, _, _)| kb == pkind && hb == phash) {
                    return None;
                }
                auto_count += 1;
            }
        }
        for (&a, &b) in args_a.iter().zip(args_b.iter()) {
            if !self.unify(a, b) {
                return None;
            }
        }
        Some(auto_count)
    }

    fn has_inherent_method(&mut self, s: Ty, name: u32) -> bool {
        let skind = self.world.tys.kind(s);
        if skind == K::Param || matches!(skind, K::Ref | K::RefMut) {
            return false;
        }
        let mut is_local_adt = false;
        if skind == K::Adt {
            let adt = self.world.tys.a(s);
            is_local_adt = !self.is_ext(adt);
            if let Some(imps) = self.world.inherent.get(&adt) {
                for &imp in imps {
                    if let Some(&item) = self.world.impl_items.get(&(imp, name))
                        && self.world.kind(item) == DefKind::AssocFn
                        && self.world.def_has_self.contains(item)
                    {
                        return true;
                    }
                }
            }
        }
        !is_local_adt && !self.world.ext.recs.is_empty() && !self.world.ext_methods_sym(s, name, true).is_empty()
    }

    fn pin_pointer(&mut self, ty: Ty) -> Ty {
        if self.world.tys.kind(ty) == K::Adt && self.world.path_eq(self.world.tys.a(ty), "core::pin::Pin") {
            self.shallow(self.world.tys.arg(ty, 0))
        } else {
            ty
        }
    }

    fn is_owning_pointer(&mut self, adt: u32) -> bool {
        !self.items.def_file.contains_key(&adt) && self.world.is_owning_pointer(adt)
    }

    fn probe_step(&mut self, s: Ty, name: u32, expr: u32, expect: Expect, turbo_empty: bool) -> R<Option<(u32, Vec<Ty>, u8)>> {
        let skind = self.world.tys.kind(s);
        let is_param = skind == K::Param;
        let mut inherent_buf = [0u32; 8];
        let mut inherent_len = 0usize;
        let mut receiver_target = None;
        let mut inherent_heap: Vec<u32> = Vec::new();
        if !is_param && !matches!(skind, K::Ref | K::RefMut) {
            let mut is_local_adt = false;
            let owner = match skind {
                K::Adt => Some(self.world.tys.a(s)),
                K::Dyn => self.world.dyn_principal_trait(self.world.tys.a(s)).map(|(principal, _)| principal),
                _ => None,
            };
            if let Some(adt) = owner {
                is_local_adt = !self.is_ext(adt);
                if !is_local_adt
                    && self.world.path_eq(adt, "core::pin::Pin")
                    && let Some(&pointer) = self.world.tys.args_of(s).first()
                    && let pointer = self.shallow(pointer)
                    && self.world.tys.kind(pointer).is_ref()
                {
                    receiver_target = Some(self.shallow(self.world.tys.inner(pointer)));
                } else if self.is_owning_pointer(adt)
                    && let Some(&inner) = self.world.tys.args_of(s).first()
                {
                    receiver_target = Some(self.shallow(inner));
                }
                let inner_adt = receiver_target.and_then(|t| match self.world.tys.kind(t) {
                    K::Adt => Some(self.world.tys.a(t)),
                    K::Dyn => self.world.dyn_principal_trait(self.world.tys.a(t)).map(|(principal, _)| principal),
                    _ => None,
                });
                for owner in std::iter::once(adt).chain(inner_adt) {
                    let Some(imps) = self.world.inherent.get(&owner) else {
                        continue;
                    };
                    for &imp in imps {
                        if let Some(&item) = self.world.impl_items.get(&(imp, name))
                            && self.world.kind(item) == DefKind::AssocFn
                            && self.world.def_has_self.contains(item)
                        {
                            if inherent_heap.is_empty() && inherent_len < 8 {
                                if !inherent_buf[..inherent_len].contains(&item) {
                                    inherent_buf[inherent_len] = item;
                                    inherent_len += 1;
                                }
                            } else {
                                if inherent_heap.is_empty() {
                                    inherent_heap.extend_from_slice(&inherent_buf[..inherent_len]);
                                }
                                if !inherent_heap.contains(&item) {
                                    inherent_heap.push(item);
                                }
                            }
                        }
                    }
                }
            }
            if !is_local_adt && !self.world.ext.recs.is_empty() {
                let mut query_s = s;
                if skind == K::Dyn
                    && self.world.dyn_preds_of(self.world.tys.a(s)).is_some_and(|p| p.is_empty())
                    && matches!(self.world.syms.str(name), "downcast_ref" | "downcast_mut" | "is" | "type_id")
                    && let Some(any_def) = self.world.path_def("core::any::Any")
                    && let Some(&any_hash) = self.world.def_hash.get(&any_def)
                {
                    query_s = self.world.intern_dyn(vec![(0, any_hash, Vec::new(), None)]);
                }
                for &(def, _) in self.world.ext_methods_sym(query_s, name, true).iter() {
                    if inherent_heap.is_empty() && inherent_len < 8 {
                        if !inherent_buf[..inherent_len].contains(&def) {
                            inherent_buf[inherent_len] = def;
                            inherent_len += 1;
                        }
                    } else {
                        if inherent_heap.is_empty() {
                            inherent_heap.extend_from_slice(&inherent_buf[..inherent_len]);
                        }
                        if !inherent_heap.contains(&def) {
                            inherent_heap.push(def);
                        }
                    }
                }
                if let Some(inner) = receiver_target {
                    for &(def, _) in self.world.ext_methods_sym(inner, name, true).iter() {
                        if inherent_heap.is_empty() && inherent_len < 8 {
                            if !inherent_buf[..inherent_len].contains(&def) {
                                inherent_buf[inherent_len] = def;
                                inherent_len += 1;
                            }
                        } else {
                            if inherent_heap.is_empty() {
                                inherent_heap.extend_from_slice(&inherent_buf[..inherent_len]);
                            }
                            if !inherent_heap.contains(&def) {
                                inherent_heap.push(def);
                            }
                        }
                    }
                }
            }
        }
        let inherent: &[u32] = if !inherent_heap.is_empty() {
            &inherent_heap
        } else {
            &inherent_buf[..inherent_len]
        };
        let mut trait_modes = 3u8;
        let mut deferred_inherent: Option<(u32, u8)> = None;
        for mode in 0..3u8 {
            let receiver = match mode {
                0 => s,
                1 => self.world.tys.reference(s, false),
                _ => self.world.tys.reference(s, true),
            };
            let mut exact_picks: Vec<u32> = Vec::new();
            let mut dyn_picks: Vec<(u32, usize)> = Vec::new();
            let mut probe_args = std::mem::take(&mut self.probe_args);
            for method in inherent {
                let snapshot = self.snapshot();
                self.fresh_args_into(*method, &mut probe_args)?;
                let (exact, dyn_score) = match self.method_xs(*method, &probe_args) {
                    Some(xs) => {
                        let xs_s = self.shallow(xs);
                        let r_s = self.shallow(receiver);
                        let dyn_pair = if self.world.tys.kind(xs_s) == K::Dyn && self.world.tys.kind(r_s) == K::Dyn {
                            Some((self.world.tys.a(xs_s), self.world.tys.a(r_s)))
                        } else if self.world.tys.kind(xs_s).is_ref() && self.world.tys.kind(r_s).is_ref() {
                            let xi = self.shallow(self.world.tys.inner(xs_s));
                            let ri = self.shallow(self.world.tys.inner(r_s));
                            if self.world.tys.kind(xi) == K::Dyn && self.world.tys.kind(ri) == K::Dyn {
                                Some((self.world.tys.a(xi), self.world.tys.a(ri)))
                            } else {
                                None
                            }
                        } else {
                            None
                        };
                        if let Some((da, db)) = dyn_pair {
                            if da == db && self.unify(xs, receiver) {
                                (true, None)
                            } else if self.world.dyn_preds_of(db).is_some_and(|p| p.is_empty())
                                && let Some(pa) = self.world.dyn_preds_of(da)
                                && !pa.is_empty()
                            {
                                (false, Some(100usize.saturating_sub(pa.len())))
                            } else if let Some(score) = self.dyn_receiver_score(xs, receiver) {
                                (false, Some(score))
                            } else {
                                (false, None)
                            }
                        } else if let Some(score) = self.dyn_receiver_score(xs, receiver) {
                            (false, Some(score))
                        } else if self.unify(xs, receiver) && self.same_object_bounds(xs, receiver) {
                            (true, None)
                        } else {
                            (false, None)
                        }
                    }
                    None => (false, None),
                };
                self.rollback(snapshot);
                if exact {
                    if !exact_picks.contains(method) {
                        exact_picks.push(*method);
                    }
                } else if let Some(score) = dyn_score
                    && !dyn_picks.iter().any(|&(m, _)| m == *method)
                {
                    dyn_picks.push((*method, score));
                }
            }
            self.probe_args = probe_args;
            if exact_picks.len() > 1 {
                return unsupported("several applicable methods of that name", expr);
            }
            let picked = if let Some(method) = exact_picks.pop() {
                Some(method)
            } else if !dyn_picks.is_empty() {
                let max_score = dyn_picks.iter().map(|&(_, sc)| sc).max().unwrap_or(0);
                let best: Vec<u32> = dyn_picks.into_iter().filter(|&(_, sc)| sc == max_score).map(|(m, _)| m).collect();
                if best.len() > 1 {
                    return unsupported("several applicable methods of that name", expr);
                }
                best.into_iter().next()
            } else {
                None
            };
            if let Some(method) = picked {
                if mode != 0
                    && skind == K::Adt
                    && self.world.trait_impls_by_method.get(&name).is_some_and(|impls| {
                        impls.iter().any(|imp| {
                            self.world.impl_self.get(imp).is_some_and(|&pattern| {
                                self.world.tys.kind(pattern) == K::Adt && self.world.tys.a(pattern) == self.world.tys.a(s)
                            })
                        })
                    })
                {
                    deferred_inherent = Some((method, mode));
                    trait_modes = mode;
                    break;
                }
                if turbo_empty && (skind.is_int() || skind.is_float()) && self.is_ext(method) {
                    let sig = self.world.ext_def_ty(method);
                    if !sig.is_none() && self.world.tys.kind(sig) == K::FnPtr {
                        let sargs = self.world.tys.args_small(sig);
                        if sargs.len() == 2 && self.world.tys.kind(sargs[1]) == K::Param {
                            deferred_inherent = Some((method, mode));
                            break;
                        }
                    }
                }
                let generic = self.fresh_args(method)?;
                let Some(xs) = self.method_xs(method, &generic) else {
                    return unsupported("method signature", expr);
                };
                if !self.unify(xs, receiver) && self.dyn_receiver_score(xs, receiver).is_none() {
                    return unsupported("method receiver", expr);
                }
                return Ok(Some((method, generic, mode)));
            }
        }
        type TraitMethodHit = (u32, u32, Option<Vec<Ty>>);
        let mut trait_methods_opt: Option<Vec<TraitMethodHit>> = None;
        for mode in 0..trait_modes {
            let receiver = match mode {
                0 => s,
                1 => self.world.tys.reference(s, false),
                _ => self.world.tys.reference(s, true),
            };
            let mut picks: Vec<(u32, Option<Vec<Ty>>, u32)> = Vec::new();
            if trait_methods_opt.is_none() {
                let mut filtered = Vec::new();
                if is_param {
                    let display_def = self.world.path_def("core::fmt::Display");
                    let to_string_sym = self.world.syms.intern("to_string");
                    let mut has_display = false;
                    for (trait_def, prefix) in self.param_bounds(s) {
                        if display_def == Some(trait_def) {
                            has_display = true;
                        }
                        if let Some(method) = self.world.trait_method_sym(trait_def, name)
                            && self.world.def_has_self.contains(method)
                        {
                            filtered.push((trait_def, method, Some(prefix)));
                        }
                    }
                    if has_display
                        && name == to_string_sym
                        && let Some(ts_trait) = self.world.path_def("alloc::string::ToString")
                        && let Some(ts_method) = self.world.trait_method_sym(ts_trait, name)
                        && self.world.def_has_self.contains(ts_method)
                    {
                        filtered.push((ts_trait, ts_method, Some(vec![s])));
                    }
                } else {
                    if matches!(skind, K::Alias | K::Tuple)
                        || self.world.tys.has_param(s)
                        || (skind == K::Adt && self.world.tys.has_infer(s))
                    {
                        let resolved = self.resolve_vars(s);
                        let mut bounds = self.param_bounds(resolved);
                        if let Some(target) = receiver_target {
                            let target = self.resolve_vars(target);
                            bounds.extend(self.param_bounds(target));
                        }
                        for (trait_def, prefix) in bounds {
                            let prefix: Vec<_> = prefix.into_iter().map(|arg| self.resolve_vars(arg)).collect();
                            if let Some(method) = self.world.trait_method_sym(trait_def, name)
                                && self.world.def_has_self.contains(method)
                                && !filtered
                                    .iter()
                                    .any(|(t, m, p)| *t == trait_def && *m == method && p.as_ref() == Some(&prefix))
                            {
                                filtered.push((trait_def, method, Some(prefix)));
                            }
                        }
                    }
                    if skind == K::Adt {
                        let odef = self.world.tys.a(s);
                        if self.world.kind(odef) == DefKind::Opaque {
                            self.world.load_ext_opaque_meta(odef);
                            let oargs = self.world.tys.args_of(s).to_vec();
                            let mut raw_bounds: Vec<(u32, Vec<Ty>)> = Vec::new();
                            if let Some(found) = self.world.opaque_bounds.get(&odef).cloned() {
                                for (trait_def, bargs) in found {
                                    let mut prefix = Vec::with_capacity(bargs.len() + 1);
                                    prefix.push(s);
                                    for a in bargs {
                                        prefix.push(self.world.subst_ty(a, &oargs));
                                    }
                                    raw_bounds.push((trait_def, prefix));
                                }
                            }
                            let mut all_bounds = raw_bounds.clone();
                            for (trait_def, prefix) in raw_bounds {
                                for (super_def, super_prefix) in self.world.supertraits(trait_def, &prefix) {
                                    if !all_bounds.iter().any(|(t, p)| *t == super_def && *p == super_prefix) {
                                        all_bounds.push((super_def, super_prefix));
                                    }
                                }
                            }
                            for (trait_def, prefix) in all_bounds {
                                if let Some(method) = self.world.trait_method_sym(trait_def, name)
                                    && self.world.def_has_self.contains(method)
                                    && !filtered
                                        .iter()
                                        .any(|(t, m, p)| *t == trait_def && *m == method && p.as_ref() == Some(&prefix))
                                {
                                    filtered.push((trait_def, method, Some(prefix)));
                                }
                            }
                        }
                    }
                    if skind == K::Dyn
                        && let Some((trait_def, args)) = self.world.dyn_principal_trait(self.world.tys.a(s))
                    {
                        let mut base_prefix = Vec::with_capacity(args.len() + 1);
                        base_prefix.push(s);
                        base_prefix.extend(args);
                        let mut dyn_traits = vec![(trait_def, base_prefix.clone())];
                        for (super_def, super_prefix) in self.world.supertraits(trait_def, &base_prefix) {
                            if !dyn_traits.iter().any(|(t, _)| *t == super_def) {
                                dyn_traits.push((super_def, super_prefix));
                            }
                        }
                        let display_def = self.world.path_def("core::fmt::Display");
                        let to_string_sym = self.world.syms.intern("to_string");
                        let mut has_display = false;
                        for (td, prefix) in dyn_traits {
                            if display_def == Some(td) {
                                has_display = true;
                            }
                            if let Some(method) = self.world.trait_method_sym(td, name)
                                && self.world.def_has_self.contains(method)
                                && !filtered.iter().any(|&(t, m, _)| t == td && m == method)
                            {
                                filtered.push((td, method, Some(prefix)));
                            }
                        }
                        if has_display
                            && name == to_string_sym
                            && let Some(ts_trait) = self.world.path_def("alloc::string::ToString")
                            && let Some(ts_method) = self.world.trait_method_sym(ts_trait, name)
                            && self.world.def_has_self.contains(ts_method)
                            && !filtered.iter().any(|&(t, _, _)| t == ts_trait)
                        {
                            filtered.push((ts_trait, ts_method, Some(vec![s])));
                        }
                    }
                }
                if !is_param || filtered.is_empty() {
                    let mod_idx = self.scope_trait_method_index();
                    if let Some(hits) = mod_idx.get(&name) {
                        filtered.reserve(hits.len());
                        for &(trait_def, method) in hits {
                            if is_param && !self.param_trait_visible(trait_def) {
                                continue;
                            }
                            if !filtered.iter().any(|&(t, m, _)| t == trait_def && m == method) {
                                filtered.push((trait_def, method, None));
                            }
                        }
                    }
                    if !self.local_uses.is_empty() {
                        let local_traits: Vec<u32> = self
                            .local_uses
                            .iter()
                            .filter(|&&(_, def, is_type)| is_type && self.world.kind(def) == DefKind::Trait)
                            .map(|&(_, def, _)| def)
                            .collect();
                        for trait_def in local_traits {
                            if !filtered.iter().any(|&(t, _, _)| t == trait_def)
                                && let Some(method) = self.world.trait_method_sym(trait_def, name)
                                && self.world.def_has_self.contains(method)
                            {
                                filtered.push((trait_def, method, None));
                            }
                        }
                    }
                    let mut encl_traits = Vec::new();
                    let mut cur_def = self.t.def;
                    while cur_def != NONE {
                        if let Some(&(td, _)) = self.world.impl_trait.get(&cur_def) {
                            encl_traits.push(td);
                        } else if self.world.kind(cur_def) == DefKind::Trait {
                            encl_traits.push(cur_def);
                        }
                        cur_def = self.world.def_parent[cur_def as usize];
                        if cur_def != NONE && matches!(self.world.kind(cur_def), DefKind::Mod | DefKind::Crate) {
                            break;
                        }
                    }
                    let mut all_encl = encl_traits.clone();
                    for td in encl_traits {
                        for (super_def, _) in self.world.supertraits(td, &[s]) {
                            if !all_encl.contains(&super_def) {
                                all_encl.push(super_def);
                            }
                        }
                    }
                    for trait_def in all_encl {
                        if !filtered.iter().any(|&(t, _, _)| t == trait_def)
                            && let Some(method) = self.world.trait_method_sym(trait_def, name)
                            && self.world.def_has_self.contains(method)
                        {
                            filtered.push((trait_def, method, None));
                        }
                    }
                }
                if skind == K::Adt
                    && self.world.lang_def("owned_box") == Some(self.world.tys.a(s))
                    && let Some(&inner) = self.world.tys.args_of(s).first()
                {
                    for (trait_def, _, bound) in &mut filtered {
                        if self.world.path_eq(*trait_def, "core::convert::AsRef") {
                            *bound = Some(vec![s, inner]);
                        }
                    }
                }
                trait_methods_opt = Some(filtered);
            }
            if matches!(skind, K::Ref | K::RefMut) {
                let mut probe_ty = self.normalize(self.world.tys.inner(s));
                let mut has_deeper_inherent = false;
                for _ in 0..8 {
                    let pk = self.world.tys.kind(probe_ty);
                    if !matches!(pk, K::Ref | K::RefMut | K::Param) {
                        has_deeper_inherent = self.has_inherent_method(probe_ty, name);
                        break;
                    }
                    if matches!(pk, K::Ref | K::RefMut) {
                        probe_ty = self.normalize(self.world.tys.inner(probe_ty));
                    } else {
                        break;
                    }
                }
                if has_deeper_inherent {
                    return Ok(None);
                }
            }
            let trait_methods = trait_methods_opt.as_ref().unwrap();
            let mut probe_args = std::mem::take(&mut self.probe_args);
            for (trait_def, method, bound_prefix) in trait_methods {
                let method = *method;
                let snapshot = self.snapshot();
                let prefix_len = match bound_prefix {
                    Some(prefix) => {
                        probe_args.clear();
                        probe_args.extend_from_slice(prefix);
                        prefix.len()
                    }
                    None => {
                        self.trait_prefix_into(*trait_def, method, expect, &mut probe_args)?;
                        probe_args.len()
                    }
                };
                self.fill_method_args_into(method, prefix_len, &mut probe_args)?;
                let mut fits = match self.method_xs(method, &probe_args) {
                    Some(xs) => self.unify(xs, receiver),
                    None => false,
                };
                if fits && bound_prefix.is_none() {
                    fits = self.implemented(*trait_def, &probe_args[..prefix_len], 0)?;
                }
                self.rollback(snapshot);
                if fits && !picks.iter().any(|(def, bp, _)| *def == method && bp == bound_prefix) {
                    picks.push((method, bound_prefix.clone(), *trait_def));
                }
            }
            self.probe_args = probe_args;
            if picks.len() > 1 {
                let mut deduped: Vec<(u32, Option<Vec<Ty>>, u32)> = Vec::with_capacity(picks.len());
                for item in picks {
                    let h = self.world.def_hash.get(&item.0).copied();
                    let p = self.world.path_small(item.0);
                    let dup = deduped.iter().any(|existing| {
                        existing.1 == item.1
                            && ((h.is_some() && self.world.def_hash.get(&existing.0).copied() == h)
                                || *self.world.path_small(existing.0) == *p)
                    });
                    if !dup {
                        deduped.push(item);
                    }
                }
                picks = deduped;
            }
            if picks.len() > 1 && picks.iter().all(|(m, _, td)| *m == picks[0].0 && *td == picks[0].2) {
                if let Expect::Has(exp_ty) = expect {
                    let mut exp_picks = Vec::new();
                    for item in &picks {
                        let snap = self.snapshot();
                        let g = match (&item.1, item.2) {
                            (Some(prefix), _) => self.fill_method_args(item.0, prefix)?,
                            (None, NONE) => self.fresh_args(item.0)?,
                            (None, td) => {
                                let pref = self.trait_prefix(td, item.0, expect)?;
                                self.fill_method_args(item.0, &pref)?
                            }
                        };
                        let ok = if let Some(xs) = self.method_xs(item.0, &g)
                            && self.unify(xs, receiver)
                        {
                            let sig = self.world.ext_def_ty(item.0);
                            let sub = self.world.subst_ty(sig, &g);
                            if let Some(&raw_out) = self.world.tys.args_small(sub).last() {
                                let out = self.normalize(raw_out);
                                self.unify(out, exp_ty)
                            } else {
                                false
                            }
                        } else {
                            false
                        };
                        self.rollback(snap);
                        if ok {
                            exp_picks.push(item.clone());
                        }
                    }
                    if exp_picks.len() == 1 {
                        picks = exp_picks;
                    }
                }
                if picks.len() > 1 {
                    let m = picks[0].0;
                    let td = picks[0].2;
                    picks.clear();
                    picks.push((m, None, td));
                }
            }
            if picks.len() > 1 {
                let mut visible = picks.iter().filter(|(_, _, td)| {
                    let trait_def = *td;
                    trait_def != NONE
                        && (self.local_uses.iter().any(|&(_, def, types)| types && def == trait_def)
                            || self.module_imports_trait(trait_def))
                });
                if let Some(pick) = visible.next().cloned()
                    && visible.next().is_none()
                {
                    picks.clear();
                    picks.push(pick);
                }
            }
            if picks.len() > 1 {
                let mut bound = picks.iter().filter(|(_, prefix, td)| *td != NONE && prefix.is_some());
                if let Some(pick) = bound.next().cloned()
                    && bound.next().is_none()
                {
                    picks.clear();
                    picks.push(pick);
                }
            }
            if picks.len() > 1 {
                return unsupported("several applicable methods of that name", expr);
            }
            if let Some((method, bound_prefix, trait_def)) = picks.pop() {
                let mut trait_prefix_len = 0usize;
                let generic = match (bound_prefix, trait_def) {
                    (Some(prefix), _) => self.fill_method_args(method, &prefix)?,
                    (None, NONE) => self.fresh_args(method)?,
                    (None, trait_def) => {
                        let prefix = self.trait_prefix(trait_def, method, expect)?;
                        trait_prefix_len = prefix.len();
                        self.fill_method_args(method, &prefix)?
                    }
                };
                let Some(xs) = self.method_xs(method, &generic) else {
                    return unsupported("method signature", expr);
                };
                if !self.unify(xs, receiver) {
                    return unsupported("method receiver", expr);
                }
                if trait_prefix_len > 1 && trait_def != NONE {
                    self.unify_unique_trait_impl(trait_def, &generic[..trait_prefix_len])?;
                    let prefix = generic[..trait_prefix_len]
                        .iter()
                        .map(|&ty| self.resolve_vars(ty))
                        .collect::<Vec<_>>();
                    if !self.has_unresolved(prefix[0]) && prefix.iter().skip(1).any(|&arg| self.has_unresolved(arg)) {
                        for (parent, args) in self.world.supertraits(trait_def, &prefix) {
                            if args.len() > 1 && args[0] == prefix[0] {
                                self.unify_unique_trait_impl(parent, &args)?;
                            }
                        }
                    }
                }
                return Ok(Some((method, generic, mode)));
            }
        }
        if let Some((method, mode)) = deferred_inherent {
            let receiver = match mode {
                0 => s,
                1 => self.world.tys.reference(s, false),
                _ => self.world.tys.reference(s, true),
            };
            let generic = self.fresh_args(method)?;
            let Some(xs) = self.method_xs(method, &generic) else {
                return unsupported("method signature", expr);
            };
            if !self.unify(xs, receiver) && self.dyn_receiver_score(xs, receiver).is_none() {
                return unsupported("method receiver", expr);
            }
            return Ok(Some((method, generic, mode)));
        }
        Ok(None)
    }

    fn param_projection(&mut self, trait_def: u32, self_ty: Ty, assoc: &str) -> Option<Ty> {
        if self.world.tys.kind(self_ty) != K::Param {
            return None;
        }
        let arity = self.world.def_params[trait_def as usize] as usize;
        let prefix = if arity == 1 {
            vec![self_ty]
        } else {
            let mut bounds = self
                .param_bounds(self_ty)
                .into_iter()
                .filter(|(tr, args)| *tr == trait_def && args.len() == arity);
            let (_, prefix) = bounds.next()?;
            if bounds.next().is_some() {
                return None;
            }
            prefix
        };
        let item = self.world.trait_assoc_def(trait_def, assoc)?;
        let alias = self.world.tys.intern(K::Alias, item, 0, &prefix);
        let norm = self.normalize(alias);
        (norm != alias).then_some(norm)
    }

    fn call_bounds_hold(&mut self, def: u32, generic: &[Ty]) -> R<bool> {
        if let Some(projections) = self.world.proj_bounds.get(&def).cloned() {
            for (subject, bound, name, expected) in projections {
                let name = self.world.syms.str(name).to_string();
                let Some(assoc) = self.world.trait_assoc_def(bound, &name) else {
                    return Ok(false);
                };
                if self.world.def_params[assoc as usize] != 1 {
                    return Ok(false);
                }
                let subject = self.world.tys.subst(subject, generic);
                let subject = self.resolve_vars(subject);
                let alias = self.world.tys.intern(K::Alias, assoc, 0, &[subject]);
                let actual = self.normalize(alias);
                let expected = self.world.tys.subst(expected, generic);
                let expected = self.resolve_vars(expected);
                if self.has_unresolved(actual) || self.has_unresolved(expected) || !self.unify(actual, expected) {
                    return Ok(false);
                }
            }
        }
        let Some(bounds) = self.world.bounds.get(&def).cloned() else {
            return Ok(true);
        };
        for (subject, trait_def, args) in bounds {
            let mut predicate = Vec::with_capacity(args.len() + 1);
            for raw in std::iter::once(subject).chain(args) {
                let sub = self.world.tys.subst(raw, generic);
                let value = self.resolve_vars(sub);
                if self.has_unresolved(value) {
                    return Ok(false);
                }
                predicate.push(value);
            }
            if !self.implemented(trait_def, &predicate, 0)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn infer_bound_argument(&mut self, mut trait_def: u32, subject: Ty, arg: Ty) -> R<bool> {
        let mut subject = self.resolve_vars(subject);
        let mut arg = self.resolve_vars(arg);
        let array_source = self.world.tys.kind(subject) == K::ArrayConst && self.world.tys.has_infer(subject);
        if self.world.path_eq(trait_def, "core::convert::Into")
            && self.world.tys.has_infer(subject)
            && !self.world.tys.kind(subject).is_infer()
            && self.world.tys.kind(arg) == K::Adt
            && (array_source
                || self.world.tys.kind(subject) == K::Array
                || !self.is_ext(self.world.tys.a(arg))
                || (self.world.tys.kind(subject) == K::Adt && self.world.tys.a(subject) == self.world.tys.a(arg)))
            && self.world.trait_impls_for_owned(trait_def, subject).iter().all(|imp| {
                array_source
                    && self
                        .world
                        .impl_self
                        .get(imp)
                        .is_some_and(|&pattern| !matches!(self.world.tys.kind(pattern), K::Array | K::ArrayConst | K::Param))
            })
            && let Some(from) = self.world.path_def("core::convert::From")
        {
            trait_def = from;
            arg = self.world.normalize_deep(arg);
            std::mem::swap(&mut subject, &mut arg);
        }
        if self.world.tys.kind(subject) == K::Array && self.world.tys.has_infer(subject) && !self.has_unresolved(arg) {
            let snapshot = self.snapshot();
            self.unify_unique_trait_impl(trait_def, &[subject, arg])?;
            let value = self.resolve_vars(subject);
            if !self.has_unresolved(value) && self.implemented(trait_def, &[value, arg], 0)? {
                return Ok(true);
            }
            self.rollback(snapshot);
            return Ok(false);
        }
        let infer_subject = self.has_unresolved(subject);
        if infer_subject {
            if self.world.tys.kind(subject).is_infer() || self.has_unresolved(arg) {
                return Ok(false);
            }
            arg = self.world.normalize_deep(arg);
        } else if !self.world.tys.has_infer(arg) {
            return Ok(false);
        }
        let snapshot = self.snapshot();
        let infer_length =
            array_source && self.world.tys.kind(arg) == K::ArrayConst && self.world.path_eq(trait_def, "core::convert::From");
        self.unify_trait_args(trait_def, &[subject, arg], !infer_length)?;
        let value = self.resolve_vars(if infer_subject { subject } else { arg });
        if self.has_unresolved(value) {
            self.rollback(snapshot);
            return Ok(false);
        }
        Ok(true)
    }

    fn infer_multi_argument_bound(&mut self, raw: Ty, bound: u32, params: &[Ty], generic: &[Ty]) -> R<()> {
        if params.len() < 2 {
            return Ok(());
        }
        let predicate: Vec<_> = std::iter::once(raw)
            .chain(params.iter().copied())
            .map(|p| {
                let sub = self.world.tys.subst(p, generic);
                self.resolve_vars(sub)
            })
            .collect();
        if !self.has_unresolved(predicate[0]) && predicate[1..].iter().any(|&arg| self.has_unresolved(arg)) {
            let snap = self.snapshot();
            if self.is_ext(bound) {
                self.unify_trait_args(bound, &predicate, true)?;
                if predicate[1..].iter().any(|&arg| {
                    let resolved = self.resolve_vars(arg);
                    self.has_unresolved(resolved)
                }) {
                    self.rollback(snap);
                }
            } else if !self.infer_local_predicate(bound, &predicate, 0)? {
                self.rollback(snap);
            }
        }
        Ok(())
    }

    fn infer_local_predicate(&mut self, trait_def: u32, args: &[Ty], depth: u32) -> R<bool> {
        const MAX_PREDICATE_DEPTH: u32 = 12;
        if depth >= MAX_PREDICATE_DEPTH || args.is_empty() {
            return Ok(false);
        }
        let args: Vec<_> = args.iter().map(|&arg| self.resolve_vars(arg)).collect();
        if self.world.tys.kind(args[0]).is_infer() {
            return Ok(false);
        }
        if self.world.tys.kind(args[0]) == K::Param && self.world.path_eq(trait_def, "core::marker::Sized") {
            return Ok(self.implicitly_sized(args[0]));
        }
        if self.is_ext(trait_def) {
            return self.implemented(trait_def, &args, 0);
        }
        let mut answer = None;
        for (bound, prefix) in self.param_bounds(args[0]) {
            if bound != trait_def || prefix.len() != args.len() {
                continue;
            }
            let snap = self.snapshot();
            let fits = self.bound_args_match(trait_def, &prefix, &args);
            self.rollback(snap);
            if fits {
                if answer.as_ref().is_some_and(|prior| *prior != prefix) {
                    return Ok(false);
                }
                answer = Some(prefix);
            }
        }
        if let Some(prefix) = answer {
            return Ok(self.bound_args_match(trait_def, &prefix, &args));
        }
        for &imp in &*self.world.trait_impls_for_owned(trait_def, args[0]) {
            let Some(&pattern) = self.world.impl_self.get(&imp) else { continue };
            if self.world.tys.kind(pattern) == K::Tuple
                && self.world.tys.kind(args[0]) == K::Tuple
                && self.world.tys.args_of(pattern).len() != self.world.tys.args_of(args[0]).len()
            {
                continue;
            }
            let Some((_, raw)) = self.world.impl_trait.get(&imp).cloned() else {
                continue;
            };
            if raw.len() + 1 != args.len() {
                continue;
            }
            let snap = self.snapshot();
            let generic = self.fresh_args(imp)?;
            let mut fits = std::iter::once(pattern).chain(raw).zip(&args).all(|(raw, &actual)| {
                let sub = self.world.tys.subst(raw, &generic);
                self.unify(sub, actual)
            });
            if fits && let Some(preds) = self.world.bounds.get(&imp).cloned() {
                let mut pending: Vec<_> = preds
                    .into_iter()
                    .map(|(subject, bound, params)| {
                        let pred: Vec<_> = std::iter::once(subject)
                            .chain(params)
                            .map(|p| self.world.tys.subst(p, &generic))
                            .collect();
                        (bound, pred)
                    })
                    .collect();
                while !pending.is_empty() {
                    let count = pending.len();
                    let mut retry = Vec::new();
                    for (bound, pred) in pending {
                        let sub_snap = self.snapshot();
                        if !self.infer_local_predicate(bound, &pred, depth + 1)? {
                            self.rollback(sub_snap);
                            retry.push((bound, pred));
                        }
                    }
                    if retry.len() == count {
                        fits = false;
                        break;
                    }
                    pending = retry;
                }
            }
            if fits && let Some(projs) = self.world.proj_bounds.get(&imp).cloned() {
                for (subject, bound, name, expected) in projs {
                    let name = self.world.syms.str(name).to_string();
                    let Some(assoc) = self.world.trait_assoc_def(bound, &name) else {
                        fits = false;
                        break;
                    };
                    let subject = self.world.tys.subst(subject, &generic);
                    let alias = self.world.tys.intern(K::Alias, assoc, 0, &[subject]);
                    let expected = self.world.tys.subst(expected, &generic);
                    if !self.unify(alias, expected) {
                        fits = false;
                        break;
                    }
                }
            }
            if !fits {
                self.rollback(snap);
                continue;
            }
            let result: Vec<_> = args.iter().map(|&arg| self.resolve_vars(arg)).collect();
            self.rollback(snap);
            if result.iter().any(|&ty| self.world.tys.has_infer(ty)) || answer.as_ref().is_some_and(|prior| *prior != result) {
                return Ok(false);
            }
            answer = Some(result);
        }
        Ok(answer.is_some_and(|values| values.into_iter().zip(args).all(|(a, b)| self.unify(a, b))))
    }

    fn infer_impl_predicates(&mut self, trait_def: u32, subject: Ty, depth: u8) -> R<()> {
        const MAX_FORWARD_DEPTH: u8 = 8;
        let subject = self.normalize(subject);
        let kind = self.world.tys.kind(subject);
        if depth >= MAX_FORWARD_DEPTH || !(kind.is_ref() || kind == K::Adt) {
            return Ok(());
        }
        let mut candidates = Vec::new();
        for &imp in &*self.world.trait_impls_for_owned(trait_def, subject) {
            if let Some(&pattern) = self.world.impl_self.get(&imp)
                && self
                    .world
                    .impl_trait
                    .get(&imp)
                    .is_some_and(|(_, args)| args.iter().all(|&arg| self.world.tys.kind(arg) == K::Region))
            {
                candidates.push((imp, pattern));
            }
        }
        if let Some(&hash) = self.world.def_hash.get(&trait_def) {
            for &(rec, row, _) in self.world.impl_rows_for(hash, subject).iter() {
                if let Some(data) = self.world.impl_self_and_args(rec, row)
                    && data.2.iter().skip(1).all(|&arg| self.world.tys.kind(arg) == K::Region)
                {
                    candidates.push((data.0, data.1));
                }
            }
        }
        let mut selected = None;
        for (imp, pattern) in candidates {
            let mut binds = Vec::new();
            if self.world.tys.kind(pattern) != kind || !self.world.match_ty(pattern, subject, &mut binds) {
                continue;
            }
            if selected.is_some() {
                return Ok(());
            }
            selected = Some((imp, binds));
        }
        let Some((imp, binds)) = selected else { return Ok(()) };
        self.world.load_ext_bounds_meta(imp);
        let Some(bounds) = self.world.bounds.get(&imp).cloned() else {
            return Ok(());
        };
        let mut generic = self.fresh_args(imp)?;
        for (value, binding) in generic.iter_mut().zip(binds) {
            if !binding.is_none() {
                value.clone_from(&binding);
            }
        }
        self.apply_def_projections_inner(imp, &generic, NONE, false)?;
        for (raw, bound, params) in bounds {
            let target = self.world.subst_ty(raw, &generic);
            let target = self.normalize(target);
            if bound == trait_def
                && params.iter().all(|&arg| self.world.tys.kind(arg) == K::Region)
                && kind.is_ref()
                && self.world.tys.inner(subject) == target
            {
                self.infer_impl_predicates(bound, target, depth + 1)?;
            } else if !params.is_empty() {
                let mut args = vec![target];
                for param in params {
                    let sub = self.world.subst_ty(param, &generic);
                    args.push(self.normalize(sub));
                }
                if args.iter().any(|&t| self.has_unresolved(t)) {
                    self.unify_unique_trait_impl(bound, &args)?;
                }
            }
        }
        Ok(())
    }

    fn infer_deferred_bounds(&mut self) -> R<()> {
        for index in 0..self.deferred_bounds.len() {
            let (def, tuple) = match self.deferred_bounds[index] {
                DeferredBound::Call(def, tuple) => (def, tuple),
                DeferredBound::Collect { item, target } => {
                    let target = self.normalize(target);
                    if self.world.tys.kind(target) == K::Adt
                        && self.world.prelude_def("Vec", true) == Some(self.world.tys.a(target))
                        && let Some(&elem) = self.world.tys.args_of(target).first()
                    {
                        self.unify(elem, item);
                    }
                    continue;
                }
                DeferredBound::From { trait_def, source, target } => {
                    self.unify_unique_trait_impl(trait_def, &[target, source])?;
                    continue;
                }
                DeferredBound::Associated { .. } => continue,
            };
            let generic = self.world.tys.args_small(tuple);
            let resolved = self.resolve_vars(tuple);
            let open_closure = self.closure_start < self.world.closures.len() && crate::program::ty_has_closure(self.world, resolved, 0);
            if !self.world.tys.has_infer(resolved) && !open_closure {
                continue;
            }
            let mut pending = Vec::new();
            let parent = self.world.def_parent[def as usize];
            if parent != NONE
                && self.world.kind(parent) == DefKind::Trait
                && self.world.def_params[parent as usize] == 2
                && let &[subject, arg, ..] = &*generic
            {
                pending.push((parent, subject, arg));
            }
            self.world.load_ext_bounds_meta(def);
            let mut call_bounds = self.world.bounds.get(&def).cloned().unwrap_or_default();
            if parent != NONE
                && self.world.kind(parent) == DefKind::Impl
                && self.world.kind(def) == DefKind::AssocFn
                && !self.is_ext(def)
                && let Some(inherited) = self.world.bounds.get(&parent)
            {
                for entry in inherited {
                    if !call_bounds.contains(entry) {
                        call_bounds.push(entry.clone());
                    }
                }
            }
            if !call_bounds.is_empty() {
                for (raw, trait_def, args) in call_bounds {
                    if args.iter().all(|&arg| self.world.tys.kind(arg) == K::Region) {
                        let raw_sub = self.world.tys.subst(raw, &generic);
                        let subject = self.resolve_vars(raw_sub);
                        if self.world.tys.has_infer(subject) || open_closure && crate::program::ty_has_closure(self.world, subject, 0) {
                            self.infer_impl_predicates(trait_def, subject, 0)?;
                        }
                        if matches!(self.world.tys.kind(subject), K::Array | K::Tuple) && self.world.tys.has_infer(subject) {
                            self.unify_trait_args(trait_def, &[subject], true)?;
                        }
                        if self.world.tys.kind(subject) == K::IntVar
                            && !self.implemented(trait_def, &[Tys::I32], 0)?
                            && self.implemented(trait_def, &[Tys::USIZE], 0)?
                        {
                            let _ = self.unify(subject, Tys::USIZE);
                        }
                        continue;
                    }
                    self.infer_multi_argument_bound(raw, trait_def, &args, &generic)?;
                    let &[arg] = args.as_slice() else { continue };
                    let subject = self.world.tys.subst(raw, &generic);
                    let arg = self.world.tys.subst(arg, &generic);
                    if self.world.path_eq(trait_def, "core::borrow::Borrow") || self.world.path_eq(trait_def, "core::borrow::BorrowMut") {
                        let source = self.zonk(subject);
                        let target = self.zonk(arg);
                        if self.world.tys.has_infer(source) && !self.world.tys.kind(source).is_infer() && !self.has_unresolved(target) {
                            self.unify_trait_args(trait_def, &[source, target], true)?;
                        }
                    }
                    pending.push((trait_def, subject, arg));
                }
            }
            let snapshot = self.snapshot();
            for _ in 0..pending.len() {
                let mut progress = false;
                for &(trait_def, subject, arg) in &pending {
                    progress |= self.infer_bound_argument(trait_def, subject, arg)?;
                }
                if !progress {
                    break;
                }
            }
            if self.var_trail.len() > snapshot.0 && !self.call_bounds_hold(def, &generic)? {
                self.rollback(snapshot);
            }
        }
        Ok(())
    }

    fn local_proj_bounds(&mut self, def: u32) -> Vec<(Ty, u32, u32, Ty)> {
        let mut projs = self.world.proj_bounds.get(&def).cloned().unwrap_or_default();
        let parent = self.world.def_parent[def as usize];
        if parent != NONE && self.world.kind(parent) == DefKind::Impl && self.world.kind(def) == DefKind::AssocFn {
            self.world.load_ext_bounds_meta(parent);
            if let Some(inherited) = self.world.proj_bounds.get(&parent) {
                for entry in inherited {
                    if !projs.contains(entry) {
                        projs.push(*entry);
                    }
                }
            }
        }
        projs
    }

    fn apply_def_projections(&mut self, def: u32, generic: &[Ty], node: u32) -> R<()> {
        let parent = self.world.def_parent[def as usize];
        if parent != NONE
            && self.world.kind(parent) == DefKind::Trait
            && let Some(&receiver) = generic.first()
        {
            let receiver = self.resolve_vars(receiver);
            if self.world.tys.kind(receiver) == K::Adt && self.world.tys.has_infer(receiver) {
                let args = generic.iter().map(|&arg| self.resolve_vars(arg)).collect::<Vec<_>>();
                if let Some((method, binds)) = self.world.resolve_trait_call(def, &args)
                    && method != def
                {
                    let implementation = self.world.def_parent[method as usize];
                    if implementation != NONE && self.world.kind(implementation) == DefKind::Impl {
                        self.apply_def_projections_inner(implementation, &binds, node, false)?;
                    }
                }
            }
        }
        self.apply_def_projections_inner(def, generic, node, true)
    }

    fn apply_def_projections_inner(&mut self, def: u32, generic: &[Ty], node: u32, defer_bounds: bool) -> R<()> {
        let fut_def = self
            .world
            .lang_def("future_trait")
            .or_else(|| self.world.path_def("core::future::future::Future"))
            .or_else(|| self.world.path_def("core::future::Future"));
        self.world.load_ext_bounds_meta(def);
        if defer_bounds
            && !self.is_ext(def)
            && let Some(preds) = self.world.bounds.get(&def).cloned()
        {
            for (subject, bound, params) in preds {
                self.infer_multi_argument_bound(subject, bound, &params, generic)?;
            }
        }
        let local_projs = self.local_proj_bounds(def);
        if !local_projs.is_empty() {
            let iter_def = self.world.lang_def("iterator");
            for _pass in 0..2 {
                for (pred_self, trait_def, assoc_sym, eq_ty) in &local_projs {
                    let s0 = self.world.subst_ty(*pred_self, generic);
                    let self_ty = self.resolve_vars(s0);
                    if self.world.tys.kind(self_ty).is_infer() {
                        continue;
                    }
                    let assoc_name = self.world.syms.str(*assoc_sym).to_string();
                    let iter_item = iter_def == Some(*trait_def) && assoc_name == "Item";
                    let fut_out = fut_def == Some(*trait_def) && assoc_name == "Output";
                    let norm_opt = if let Some(item) = self.param_projection(*trait_def, self_ty, &assoc_name) {
                        Some(item)
                    } else if iter_item {
                        self.iter_item_ty(self_ty, 0)
                    } else if fut_out {
                        self.future_output_of(self_ty)
                    } else if !self.is_ext(*trait_def)
                        && let Some(assoc) = self.world.trait_assoc_ty(*trait_def, &assoc_name)
                    {
                        let alias = self.world.tys.intern(K::Alias, assoc, 0, &[self_ty]);
                        let normalized = self.normalize(alias);
                        (normalized != alias || self.world.tys.kind(self_ty) == K::Param).then_some(normalized)
                    } else {
                        let th = self.world.def_hash.get(trait_def).copied().unwrap_or(*trait_def as u128);
                        self.world.normalize(th, self_ty, &assoc_name)
                    };
                    let Some(norm) = norm_opt else {
                        continue;
                    };
                    let norm = self.normalize(norm);
                    let term_sub = self.world.subst_ty(*eq_ty, generic);
                    let snap = self.snapshot();
                    if !self.unify(norm, term_sub) {
                        self.rollback(snap);
                        if defer_bounds && iter_item {
                            return self.mismatch(node, term_sub, norm);
                        }
                    }
                }
            }
        }
        if defer_bounds
            && generic.iter().any(|&t| {
                let r = self.resolve_vars(t);
                self.has_unresolved(r)
            })
        {
            self.world.load_ext_bounds_meta(def);
            let parent = self.world.def_parent[def as usize];
            if self.world.bounds.contains_key(&def)
                || (parent != NONE && self.world.kind(parent) == DefKind::Trait && self.world.def_params[parent as usize] == 2)
                || (parent != NONE
                    && self.world.kind(parent) == DefKind::Impl
                    && self.world.bounds.contains_key(&parent)
                    && !self.is_ext(def))
            {
                let tuple = self.world.tys.tuple(generic);
                self.deferred_bounds.push(DeferredBound::Call(def, tuple));
            }
        }
        if !generic.iter().any(|&t| {
            let z = self.zonk(t);
            self.has_unresolved(z)
        }) {
            return Ok(());
        }
        let projs = self.world.ext_def_projections(def);
        if projs.is_empty() {
            return Ok(());
        }
        let fut_hash = fut_def.and_then(|d| self.world.def_hash.get(&d).copied());
        for _pass in 0..2 {
            for (trait_hash, assoc_name, pred_args, term_ty) in projs.iter() {
                let sub_args: Vec<Ty> = pred_args
                    .iter()
                    .map(|a| {
                        let s = self.world.subst_ty(*a, generic);
                        self.zonk(s)
                    })
                    .collect();
                let Some(&self_ty) = sub_args.first() else {
                    continue;
                };
                if self.world.tys.kind(self_ty).is_infer() {
                    continue;
                }
                let param_item = if sub_args.len() == 1 && self.world.tys.kind(self_ty) == K::Param {
                    self.world
                        .def_for_hash(*trait_hash)
                        .and_then(|td| self.param_projection(td, self_ty, assoc_name))
                } else {
                    None
                };
                let fut_item = if param_item.is_none() && sub_args.len() == 1 && assoc_name == "Output" && fut_hash == Some(*trait_hash) {
                    self.future_output_of(self_ty)
                } else {
                    None
                };
                let Some(norm) = param_item
                    .or(fut_item)
                    .or_else(|| self.world.normalize_with(*trait_hash, self_ty, &sub_args[1..], assoc_name))
                else {
                    continue;
                };
                let norm = self.normalize(norm);
                let term_sub = self.world.subst_ty(*term_ty, generic);
                let snap = self.snapshot();
                if !self.unify(norm, term_sub) {
                    self.rollback(snap);
                }
            }
        }
        Ok(())
    }

    fn repeat_with_item(&mut self, ty: Ty) -> Option<Ty> {
        if self.world.tys.kind(ty) != K::Adt
            || !self
                .world
                .path_eq(self.world.tys.a(ty), "core::iter::sources::repeat_with::RepeatWith")
        {
            return None;
        }
        let &[function] = self.world.tys.args_of(ty) else { return None };
        let function = self.shallow(function);
        self.world.poll_fn_return(function)
    }

    fn optional_callable_item(&mut self, callable: Ty) -> Option<Ty> {
        let ret = self.closure_or_fn_ret_ty(callable)?;
        let option = self.shallow(ret);
        if self.world.tys.kind(option) != K::Adt || self.world.prelude_def("Option", true) != Some(self.world.tys.a(option)) {
            return None;
        }
        self.world.tys.args_of(option).first().copied()
    }

    fn iter_item_ty(&mut self, ty: Ty, depth: u8) -> Option<Ty> {
        if depth > 8 {
            return None;
        }
        let rv = self.resolve_vars(ty);
        let s = self.normalize(rv);
        let k = self.world.tys.kind(s);
        if k == K::Dyn {
            if let Some(iter_hash) = self.world.ext.lang.get("iterator").copied()
                && let Some(item) = self.world.normalize(iter_hash, s, "Item")
            {
                return Some(item);
            }
            let dyn_id = self.world.tys.a(s);
            if let Some(preds) = self.world.dyn_preds_of(dyn_id).map(|p| p.to_vec()) {
                for (_, pdef_hash, _, term) in preds {
                    if let Some(item_ty) = term
                        && let Some(assoc_def) = self.world.def_for_hash(pdef_hash)
                        && self.world.name(assoc_def) == "Item"
                    {
                        return Some(item_ty);
                    }
                }
            }
        }
        if k == K::Adt {
            let def = self.world.tys.a(s);
            if !self.is_ext(def)
                && let Some(iter) = self.world.lang_def("iterator")
                && let Some(item) = self.world.trait_assoc_def(iter, "Item")
                && let Some(ty) = self.world.normalize_assoc(item, &[s])
            {
                return Some(ty);
            }
            let name = self.world.name(def);
            let args: Vec<Ty> = self
                .world
                .tys
                .args_of(s)
                .iter()
                .copied()
                .filter(|&t| self.world.tys.kind(t) != K::Region)
                .collect();
            match name {
                "Box" if !args.is_empty() => return self.iter_item_ty(args[0], depth + 1),
                "OnceWith" if args.len() == 1 && self.world.path_eq(def, "core::iter::sources::once_with::OnceWith") => {
                    return self.closure_or_fn_ret_ty(args[0]);
                }
                "RepeatWith" => {
                    if let Some(item) = self.repeat_with_item(s) {
                        return Some(item);
                    }
                }
                "Map" if args.len() >= 2 => {
                    if let Some(ret) = self.closure_or_fn_ret_ty(args[1]) {
                        return Some(ret);
                    }
                }
                "FromFn" if args.len() == 1 && self.world.path_eq(def, "core::iter::sources::from_fn::FromFn") => {
                    if let Some(item) = self.optional_callable_item(args[0]) {
                        return Some(item);
                    }
                }
                "FilterMap" if args.len() >= 2 => {
                    if let Some(item) = self.optional_callable_item(args[1]) {
                        return Some(item);
                    }
                }
                "Filter" | "Take" | "Skip" | "Rev" | "Peekable" | "Inspect" | "TakeWhile" | "SkipWhile" | "StepBy" | "Fuse" | "Cycle"
                    if !args.is_empty() =>
                {
                    return self.iter_item_ty(args[0], depth + 1);
                }
                "Flatten" if args.len() == 1 && self.world.path_eq(def, "core::iter::adapters::flatten::Flatten") => {
                    if let Some(outer) = self.iter_item_ty(args[0], depth + 1)
                        && let Some(into) = self.world.trait_hash_of("core::iter::IntoIterator")
                    {
                        let outer = self.normalize(outer);
                        if let Some(item) = self.world.normalize(into, outer, "Item") {
                            return Some(self.normalize(item));
                        }
                    }
                }
                "Chain" if args.len() >= 2 => {
                    return self
                        .iter_item_ty(args[0], depth + 1)
                        .or_else(|| self.iter_item_ty(args[1], depth + 1));
                }
                "Copied" | "Cloned" if !args.is_empty() => {
                    if let Some(inner) = self.iter_item_ty(args[0], depth + 1) {
                        let is = self.shallow(inner);
                        if self.world.tys.kind(is).is_ref() {
                            return Some(self.world.tys.inner(is));
                        }
                    }
                }
                "Enumerate" if !args.is_empty() => {
                    if let Some(inner) = self.iter_item_ty(args[0], depth + 1) {
                        return Some(self.world.tys.tuple(&[Tys::USIZE, inner]));
                    }
                }
                "Zip" if args.len() >= 2 => {
                    if let (Some(a), Some(b)) = (self.iter_item_ty(args[0], depth + 1), self.iter_item_ty(args[1], depth + 1)) {
                        return Some(self.world.tys.tuple(&[a, b]));
                    }
                }
                "Flatten" if !args.is_empty() => {
                    if let Some(inner) = self.iter_item_ty(args[0], depth + 1) {
                        return self.iter_item_ty(inner, depth + 1);
                    }
                }
                "FlatMap" if args.len() == 3 && self.world.path_eq(def, "core::iter::adapters::flatten::FlatMap") => {
                    let inner = self.resolve_vars(args[1]);
                    if let Some(item) = self.iter_item_ty(inner, depth + 1) {
                        return Some(item);
                    }
                    if let Some(into) = self.world.trait_hash_of("core::iter::IntoIterator")
                        && let Some(item) = self.world.normalize(into, inner, "Item")
                    {
                        return Some(self.normalize(item));
                    }
                }
                "FlatMap" if args.len() >= 2 => {
                    let f = self.shallow(args[1]);
                    let ret = match self.world.tys.kind(f) {
                        K::Closure => {
                            let cid = self.world.tys.a(f) as usize;
                            let cargs = self.world.tys.args_of(f).to_vec();
                            Some(self.world.subst_ty(self.world.closures[cid].ret, &cargs))
                        }
                        K::FnPtr => self.world.tys.args_of(f).last().copied(),
                        K::FnDef => {
                            let fdef = self.world.tys.a(f);
                            let fargs = self.world.tys.args_of(f).to_vec();
                            let sig = self.world.ext_def_ty(fdef);
                            if !sig.is_none() && self.world.tys.kind(sig) == K::FnPtr {
                                let sub = self.world.subst_ty(sig, &fargs);
                                self.world.tys.args_of(sub).last().copied()
                            } else {
                                None
                            }
                        }
                        _ => None,
                    };
                    if let Some(r) = ret {
                        return self.iter_item_ty(r, depth + 1);
                    }
                }
                "Option" | "RangeInclusive" | "RangeFrom" if !args.is_empty() => {
                    return Some(args[0]);
                }
                "Range" if !args.is_empty() => {
                    let p = self.world.path_small(def);
                    if p.contains("btree::map") && args.len() >= 2 {
                        let rk = self.world.tys.reference(args[0], false);
                        let rv = self.world.tys.reference(args[1], false);
                        return Some(self.world.tys.tuple(&[rk, rv]));
                    }
                    if p.contains("btree::set") {
                        return Some(self.world.tys.reference(args[0], false));
                    }
                    return Some(args[0]);
                }
                "RangeMut" if args.len() >= 2 => {
                    let p = self.world.path_small(def);
                    if p.contains("btree::map") {
                        let rk = self.world.tys.reference(args[0], false);
                        let rv = self.world.tys.reference(args[1], true);
                        return Some(self.world.tys.tuple(&[rk, rv]));
                    }
                }
                "IntoIter" if !args.is_empty() => {
                    let p = self.world.path_small(def);
                    if p.contains("btree::map") || p.contains("hash::map") {
                        if args.len() >= 2 {
                            return Some(self.world.tys.tuple(&[args[0], args[1]]));
                        }
                    } else {
                        return Some(args[0]);
                    }
                }
                "Iter" if !args.is_empty() => {
                    let p = self.world.path_small(def);
                    if (p.contains("btree::map") || p.contains("hash::map")) && args.len() >= 2 {
                        let rk = self.world.tys.reference(args[0], false);
                        let rv = self.world.tys.reference(args[1], false);
                        return Some(self.world.tys.tuple(&[rk, rv]));
                    }
                    if p.contains("slice::iter")
                        || p.contains("btree::set")
                        || p.contains("hash::set")
                        || p.contains("vec_deque")
                        || p.contains("option")
                    {
                        return Some(self.world.tys.reference(args[0], false));
                    }
                }
                "IterMut" if !args.is_empty() => {
                    let p = self.world.path_small(def);
                    if (p.contains("btree::map") || p.contains("hash::map")) && args.len() >= 2 {
                        let rk = self.world.tys.reference(args[0], false);
                        let rv = self.world.tys.reference(args[1], true);
                        return Some(self.world.tys.tuple(&[rk, rv]));
                    }
                    if p.contains("slice::iter") || p.contains("vec_deque") || p.contains("option") {
                        return Some(self.world.tys.reference(args[0], true));
                    }
                }
                "Vec" | "VecDeque" | "BTreeSet" | "HashSet" if !args.is_empty() => {
                    return Some(args[0]);
                }
                "Chars" => return Some(Tys::CHAR),
                "Bytes" if self.world.path_small(def).contains("str::iter") => return Some(Tys::U8),
                "Lines" | "Split" | "RSplit" | "SplitWhitespace" | "SplitAsciiWhitespace" => {
                    let p = self.world.path_small(def);
                    if p.contains("str::iter") {
                        return Some(self.world.tys.reference(Tys::STR, false));
                    }
                }
                _ => {}
            }
        }
        if k == K::Array {
            return Some(self.world.tys.inner(s));
        }
        if k.is_ref() {
            let is_mut = k == K::RefMut;
            let inner = self.normalize(self.world.tys.inner(s));
            match self.world.tys.kind(inner) {
                K::Dyn if is_mut => {
                    return self.iter_item_ty(inner, depth + 1);
                }
                K::Slice | K::Array => {
                    return Some(self.world.tys.reference(self.world.tys.inner(inner), is_mut));
                }
                K::Adt => {
                    let def = self.world.tys.a(inner);
                    let aname = self.world.name(def);
                    let aargs = self.world.tys.args_of(inner).to_vec();
                    if matches!(aname, "Vec" | "VecDeque" | "BTreeSet" | "HashSet" | "Option") && !aargs.is_empty() {
                        return Some(self.world.tys.reference(aargs[0], is_mut));
                    }
                    if matches!(aname, "BTreeMap" | "HashMap") && aargs.len() >= 2 {
                        let rk = self.world.tys.reference(aargs[0], false);
                        let rv = self.world.tys.reference(aargs[1], is_mut);
                        return Some(self.world.tys.tuple(&[rk, rv]));
                    }
                }
                _ => {}
            }
        }
        if k.is_ref()
            && self.world.tys.kind(self.world.tys.inner(s)) == K::Param
            && let Some(into) = self.world.path_def("core::iter::IntoIterator")
            && self.param_bounds(s).iter().any(|(bound, _)| *bound == into)
            && let Some(assoc) = self.world.trait_assoc_def(into, "Item")
        {
            let alias = self.world.tys.intern(K::Alias, assoc, 0, &[s]);
            return Some(self.normalize(alias));
        }
        if let Some(iter_def) = self
            .world
            .lang_def("iterator")
            .or_else(|| self.world.path_def("core::iter::traits::iterator::Iterator"))
        {
            if matches!(k, K::Alias | K::Param)
                && let Some(item_def) = self.world.trait_assoc_def(iter_def, "Item")
            {
                let alias = self.world.tys.intern(K::Alias, item_def, 0, &[s]);
                let norm = self.normalize(alias);
                if norm != alias {
                    return Some(norm);
                }
            }
            if let Some(&iter_hash) = self.world.def_hash.get(&iter_def)
                && let Some(item) = self.world.normalize(iter_hash, s, "Item")
            {
                return Some(item);
            }
        }
        if let Some(into_def) = self
            .world
            .path_def("core::iter::IntoIterator")
            .or_else(|| self.world.path_def("core::iter::traits::collect::IntoIterator"))
        {
            if matches!(k, K::Alias | K::Param)
                && let Some(item_def) = self.world.trait_assoc_def(into_def, "Item")
            {
                let alias = self.world.tys.intern(K::Alias, item_def, 0, &[s]);
                let norm = self.normalize(alias);
                if norm != alias {
                    return Some(norm);
                }
            }
            if let Some(&into_hash) = self.world.def_hash.get(&into_def) {
                return self.world.normalize(into_hash, s, "Item");
            }
        }
        None
    }

    fn std_closure_fn_bound(&mut self, def: u32, generic: &[Ty]) -> Option<(Vec<Ty>, Ty)> {
        let name = self.world.name(def).to_string();
        let parent = self.world.def_parent[def as usize];
        if parent == NONE || generic.is_empty() {
            return None;
        }
        let ppath = self.world.path_small(parent).to_string();
        let is_iter = ppath == "core::iter::traits::iterator::Iterator"
            || ppath == "core::iter::Iterator"
            || self.world.lang_def("iterator") == Some(parent);
        if is_iter {
            let item = self.iter_item_ty(generic[0], 0)?;
            let ref_item = self.world.tys.reference(item, false);
            return match name.as_str() {
                "for_each" => Some((vec![item], Tys::UNIT)),
                "try_for_each" => Some((vec![item], Ty::NONE)),
                "map" | "flat_map" | "filter_map" | "find_map" => Some((vec![item], Ty::NONE)),
                "filter" | "find" | "take_while" | "skip_while" => Some((vec![ref_item], Tys::BOOL)),
                "inspect" => Some((vec![ref_item], Tys::UNIT)),
                "any" | "all" | "position" | "rposition" | "partition" => Some((vec![item], Tys::BOOL)),
                "fold" if generic.len() >= 2 => {
                    let acc = self.resolve_vars(generic[1]);
                    Some((vec![acc, item], acc))
                }
                "try_fold" if generic.len() >= 2 => {
                    let acc = self.resolve_vars(generic[1]);
                    Some((vec![acc, item], Ty::NONE))
                }
                "reduce" => Some((vec![item, item], item)),
                "min_by" | "max_by" => Some((vec![ref_item, ref_item], Ty::NONE)),
                "min_by_key" | "max_by_key" => Some((vec![ref_item], Ty::NONE)),
                _ => None,
            };
        }
        if ppath.contains("slice") {
            let elem = match self.world.tys.kind(generic[0]) {
                K::Slice | K::Array => Some(self.world.tys.inner(generic[0])),
                _ => Some(generic[0]),
            }?;
            let ref_elem = self.world.tys.reference(elem, false);
            let mut_elem = self.world.tys.reference(elem, true);
            return match name.as_str() {
                "sort_by" | "sort_unstable_by" | "dedup_by" => Some((vec![ref_elem, ref_elem], Ty::NONE)),
                "sort_by_key" | "sort_unstable_by_key" | "binary_search_by" | "binary_search_by_key" | "partition_point" => {
                    Some((vec![ref_elem], Ty::NONE))
                }
                "split" | "rsplit" | "split_mut" | "rsplit_mut" | "splitn" | "rsplitn" | "split_inclusive" => {
                    Some((vec![ref_elem], Tys::BOOL))
                }
                "retain" => Some((vec![ref_elem], Tys::BOOL)),
                "retain_mut" => Some((vec![mut_elem], Tys::BOOL)),
                _ => None,
            };
        }
        if ppath.contains("option::Option") {
            let t = generic[0];
            let ref_t = self.world.tys.reference(t, false);
            return match name.as_str() {
                "map" | "and_then" | "map_or" | "map_or_else" => Some((vec![t], Ty::NONE)),
                "filter" | "is_some_and" => Some((vec![ref_t], Tys::BOOL)),
                "inspect" => Some((vec![ref_t], Tys::UNIT)),
                "unwrap_or_else" => Some((vec![], t)),
                "or_else" | "ok_or_else" => Some((vec![], Ty::NONE)),
                _ => None,
            };
        }
        if ppath.contains("result::Result") && generic.len() >= 2 {
            let (t, e) = (generic[0], generic[1]);
            let ref_t = self.world.tys.reference(t, false);
            let ref_e = self.world.tys.reference(e, false);
            return match name.as_str() {
                "map" | "and_then" | "map_or" => Some((vec![t], Ty::NONE)),
                "map_err" | "or_else" => Some((vec![e], Ty::NONE)),
                "unwrap_or_else" => Some((vec![e], t)),
                "is_ok_and" => Some((vec![ref_t], Tys::BOOL)),
                "is_err_and" => Some((vec![ref_e], Tys::BOOL)),
                "inspect" => Some((vec![ref_t], Tys::UNIT)),
                "inspect_err" => Some((vec![ref_e], Tys::UNIT)),
                _ => None,
            };
        }
        if ppath.contains("once_lock::") || ppath.contains("cell::once::") {
            let t = generic[0];
            return match name.as_str() {
                "get_or_init" | "get_mut_or_init" => Some((vec![], t)),
                "get_or_try_init" | "get_mut_or_try_init" | "initialize" if generic.len() >= 3 => {
                    if let Some(res_def) = self.world.prelude_def("Result", true) {
                        Some((vec![], self.world.tys.adt(res_def, &[t, generic[2]])))
                    } else {
                        Some((vec![], Ty::NONE))
                    }
                }
                _ => None,
            };
        }
        if ppath.contains("thread::local::") {
            let t = generic[0];
            return match name.as_str() {
                "with" | "try_with" | "with_borrow" | "with_borrow_mut" | "initialize_with" if generic.len() >= 3 => {
                    Some((vec![self.world.tys.reference(t, false)], generic[2]))
                }
                "update" => Some((vec![t], t)),
                _ => None,
            };
        }
        if (ppath.contains("vec::") || ppath.contains("vec_deque::")) && !generic.is_empty() {
            let t = generic[0];
            return match name.as_str() {
                "resize_with" => Some((vec![], t)),
                "retain" => Some((vec![self.world.tys.reference(t, false)], Tys::BOOL)),
                "retain_mut" => Some((vec![self.world.tys.reference(t, true)], Tys::BOOL)),
                _ => None,
            };
        }
        if ppath.contains("entry::") && generic.len() >= 2 {
            let (k, v) = (generic[0], generic[1]);
            return match name.as_str() {
                "or_insert_with" => Some((vec![], v)),
                "or_insert_with_key" => Some((vec![self.world.tys.reference(k, false)], v)),
                "and_modify" => Some((vec![self.world.tys.reference(v, true)], Tys::UNIT)),
                _ => None,
            };
        }
        if ppath.contains("cell::") && name == "update" {
            return Some((vec![generic[0]], generic[0]));
        }
        None
    }

    fn closure_or_fn_ret_ty(&mut self, fn_ty: Ty) -> Option<Ty> {
        let mut s = self.shallow(fn_ty);
        if self.world.tys.kind(s).is_ref() {
            s = self.shallow(self.world.tys.inner(s));
        }
        match self.world.tys.kind(s) {
            K::Closure => {
                let cid = self.world.tys.a(s) as usize;
                let cargs = self.world.tys.args_of(s).to_vec();
                Some(self.world.subst_ty(self.world.closures[cid].ret, &cargs))
            }
            K::FnPtr => self.world.tys.args_of(s).last().copied(),
            K::FnDef => {
                let fdef = self.world.tys.a(s);
                let fargs = self.world.tys.args_of(s).to_vec();
                let sig = self.world.ext_def_ty(fdef);
                if !sig.is_none() && self.world.tys.kind(sig) == K::FnPtr {
                    let sub = self.world.subst_ty(sig, &fargs);
                    self.world.tys.args_of(sub).last().copied()
                } else {
                    None
                }
            }
            K::Dyn => self.world.dyn_fn_sig(self.world.tys.a(s)).map(|(_, _, out)| out),
            K::Param => self.param_fn_bound(self.t.def, s).map(|(_, _, out)| out),
            K::Adt => self.opaque_fn_bound(s).map(|(_, _, out)| out),
            _ => None,
        }
    }

    fn infer_std_method_generics(&mut self, name: &str, method_parent: u32, self_ty: Ty, generic: &[Ty], args: &[u32]) {
        if matches!(name, "strip_prefix" | "strip_suffix")
            && self.world.tys.kind(self_ty) == K::Slice
            && let [arg] = args
            && !self.t.ty(*arg).is_none()
            && let pat = self.shallow(self.t.ty(*arg))
            && self.world.tys.kind(pat).is_ref()
            && let inner = self.shallow(self.world.tys.inner(pat))
            && matches!(self.world.tys.kind(inner), K::Array | K::Slice)
        {
            let _ = self.unify(self.world.tys.inner(self_ty), self.world.tys.inner(inner));
        }
        if name == "unzip"
            && args.is_empty()
            && generic.len() >= 3
            && let Some(item) = self.iter_item_ty(self_ty, 0)
        {
            let is = self.resolve_vars(item);
            if self.world.tys.kind(is) == K::Tuple && self.world.tys.args_of(is).len() == 2 {
                let a = self.world.tys.arg(is, 0);
                let b = self.world.tys.arg(is, 1);
                let vars: Vec<Ty> = generic[1..].iter().copied().filter(|&g| self.kind_of(g) == K::Var).collect();
                if let Some(&ga) = vars.first() {
                    let _ = self.unify(ga, a);
                }
                if let Some(&gb) = vars.get(1) {
                    let _ = self.unify(gb, b);
                }
            }
        }
        if matches!(name, "copied" | "cloned")
            && generic.len() >= 2
            && let Some(item) = self.iter_item_ty(self_ty, 0)
        {
            let is = self.shallow(item);
            if self.world.tys.kind(is).is_ref() {
                let inner = self.world.tys.inner(is);
                for &g in &generic[1..] {
                    if self.kind_of(g) == K::Var {
                        let _ = self.unify(g, inner);
                        break;
                    }
                }
            }
        }
        if matches!(name, "map" | "filter_map" | "find_map" | "flat_map" | "try_for_each")
            && args.len() == 1
            && let Some(f_ty) = self
                .t
                .ty(args[0])
                .is_none()
                .then_some(Ty::NONE)
                .or_else(|| Some(self.t.ty(args[0])))
            && !f_ty.is_none()
            && let Some(ret) = self.closure_or_fn_ret_ty(f_ty)
        {
            let ret_s = self.resolve_vars(ret);
            if matches!(name, "map" | "flat_map" | "try_for_each") {
                for &g in &generic[1..] {
                    if self.kind_of(g) == K::Var {
                        let _ = self.unify(g, ret_s);
                        break;
                    }
                }
            } else if matches!(name, "filter_map" | "find_map")
                && self.world.tys.kind(ret_s) == K::Adt
                && self.world.prelude_def("Option", true) == Some(self.world.tys.a(ret_s))
                && !self.world.tys.args_of(ret_s).is_empty()
            {
                let elem = self.world.tys.arg(ret_s, 0);
                for &g in &generic[1..] {
                    if self.kind_of(g) == K::Var {
                        let _ = self.unify(g, elem);
                        break;
                    }
                }
            }
        }
        if name == "args"
            && args.len() == 1
            && method_parent != NONE
            && self.world.tys.kind(self_ty) == K::Adt
            && self.world.name(self.world.tys.a(self_ty)) == "Command"
        {
            let arg_ty = self.t.ty(args[0]);
            if !arg_ty.is_none()
                && let Some(item_ty) = self.iter_item_ty(arg_ty, 0)
            {
                for &g in generic {
                    if self.kind_of(g) == K::Var {
                        let _ = self.unify(g, item_ty);
                        break;
                    }
                }
            }
        }
    }

    fn refine_trait_path_args(&mut self, node: u32) -> R<()> {
        let Res::Def(def) = self.t.res(node) else {
            return Ok(());
        };
        let trait_def = self.world.def_parent[def as usize];
        if trait_def == NONE || self.world.kind(trait_def) != DefKind::Trait {
            return Ok(());
        }
        let args = self.t.args(node);
        if args.is_none() {
            return Ok(());
        }
        let count = self.world.def_params[trait_def as usize] as usize;
        let raw: Vec<Ty> = self.world.tys.args_of(args).to_vec();
        if count == 0 || raw.len() < count || (count == 1 && self.is_ext(trait_def)) {
            return Ok(());
        }
        let resolved: Vec<Ty> = raw[..count].iter().map(|&arg| self.resolve_vars(arg)).collect();
        if resolved.iter().any(|&arg| self.has_unresolved(arg)) {
            self.unify_unique_trait_impl(trait_def, &resolved)?;
        }
        Ok(())
    }

    fn unify_unique_trait_impl(&mut self, trait_def: u32, args: &[Ty]) -> R<()> {
        self.unify_trait_args(trait_def, args, false)
    }

    fn infer_forwarded_args(&mut self, imp: u32, external: Option<(u16, u32)>, trait_def: u32, generic: &[Ty], resolved: &[Ty]) -> R<()> {
        let receiver = resolved[0];
        if self.world.tys.has_infer(receiver)
            || resolved.len() < 2
            || (!self.world.tys.kind(receiver).is_ref() && !self.world.tys.has_param(receiver))
        {
            return Ok(());
        }
        self.world.load_ext_bounds_meta(imp);
        let predicate = if let Some(bounds) = self.world.bounds.get(&imp) {
            let mut matching = bounds
                .iter()
                .filter(|(_, tr, args)| *tr == trait_def && args.len() + 1 == resolved.len());
            let Some((subject, _, args)) = matching.next() else { return Ok(()) };
            if matching.next().is_some() {
                return Ok(());
            }
            let mut predicate = vec![*subject];
            predicate.extend_from_slice(args);
            predicate
        } else if let Some((rec, row)) = external
            && let Some(preds) = self.world.impl_trait_preds(rec, row)
            && let Some(&hash) = self.world.def_hash.get(&trait_def)
        {
            let mut matching = preds.iter().filter(|(tr, args)| *tr == hash && args.len() == resolved.len());
            let Some((_, args)) = matching.next() else { return Ok(()) };
            if matching.next().is_some() {
                return Ok(());
            }
            args.clone()
        } else {
            return Ok(());
        };
        if self.world.tys.kind(predicate[0]) != K::Param {
            return Ok(());
        }
        let predicate = predicate.iter().map(|&arg| self.world.tys.subst(arg, generic)).collect::<Vec<_>>();
        let inner = self.resolve_vars(predicate[0]);
        let component =
            if self.world.tys.kind(receiver).is_ref() || matches!(self.world.tys.kind(receiver), K::Slice | K::Array | K::ArrayConst) {
                self.world.tys.inner(receiver) == inner
            } else {
                self.world.tys.kind(receiver) == K::Adt && self.world.tys.args_of(receiver).contains(&inner)
            };
        if component {
            self.unify_unique_trait_impl(trait_def, &predicate)?;
        }
        Ok(())
    }

    fn unify_trait_args(&mut self, trait_def: u32, args: &[Ty], strict: bool) -> R<()> {
        if args.is_empty() {
            return Ok(());
        }
        let resolved: Vec<Ty> = args.iter().map(|&t| self.resolve_vars(t)).collect();
        if !resolved.iter().any(|&t| self.has_unresolved(t)) {
            return Ok(());
        }
        let self_ty = resolved[0];
        if self.world.tys.kind(self_ty).is_infer() {
            let [_, source] = resolved.as_slice() else { return Ok(()) };
            let local_conversion = matches!(self.world.tys.kind(self_ty), K::IntVar | K::FloatVar)
                && self.world.tys.kind(*source) == K::Adt
                && !self.is_ext(self.world.tys.a(*source))
                && !self.has_unresolved(*source)
                && self.world.path_eq(trait_def, "core::convert::From");
            if !local_conversion {
                return Ok(());
            }
        }
        if self.world.tys.kind(self_ty) == K::Dyn
            && let Some((principal, mut prefix)) = self.world.dyn_principal_trait(self.world.tys.a(self_ty))
            && principal == trait_def
            && prefix.len() + 1 == resolved.len()
        {
            prefix.insert(0, self_ty);
            self.bound_args_match(trait_def, &prefix, &resolved);
            return Ok(());
        }
        if matches!(self.world.tys.kind(self_ty), K::Param | K::Alias) && resolved.len() > 1 {
            let mut unique = None;
            for (bound, mut prefix) in self.param_bounds(self_ty) {
                if bound != trait_def {
                    continue;
                }
                if prefix.len() == 1 && resolved.len() == 2 && self.world.trait_defaults_rhs_to_self(bound) {
                    prefix.push(self_ty);
                }
                let snapshot = self.snapshot();
                let fits = self.bound_args_match(trait_def, &prefix, &resolved);
                self.rollback(snapshot);
                if fits {
                    if unique.as_ref().is_some_and(|prior| prior != &prefix) {
                        return Ok(());
                    }
                    unique = Some(prefix);
                }
            }
            if let Some(prefix) = unique {
                self.bound_args_match(trait_def, &prefix, &resolved);
                return Ok(());
            }
        }
        let mut local_matches: Vec<u32> = Vec::new();
        for &imp in &*self.world.trait_impls_for_owned(trait_def, self_ty) {
            let Some(impl_self) = self.world.impl_self.get(&imp).copied() else {
                continue;
            };
            let snapshot = self.snapshot();
            let generic = self.fresh_args(imp)?;
            let pat = self.world.tys.subst(impl_self, &generic);
            let mut fits = self.unify(pat, self_ty);
            if fits && let Some((_, impl_args)) = self.world.impl_trait.get(&imp).cloned() {
                for (a, b) in impl_args.iter().zip(&resolved[1..]) {
                    if self.world.tys.kind(*a) == K::Param
                        && matches!(self.world.tys.kind(*b), K::Str | K::Slice | K::Dyn)
                        && !self.world.relaxed_sized.contains(&(imp, self.world.tys.a(*a)))
                    {
                        fits = false;
                        break;
                    }
                    let sub = self.world.tys.subst(*a, &generic);
                    if !self.unify(sub, *b) {
                        fits = false;
                        break;
                    }
                }
            }
            self.rollback(snapshot);
            if fits {
                local_matches.push(imp);
                if local_matches.len() > 1 {
                    if !strict && !self.is_ext(trait_def) && self.world.tys.has_param(self_ty) && !self.world.tys.has_infer(self_ty) {
                        let snap = self.snapshot();
                        if !self.infer_local_predicate(trait_def, &resolved, 0)? {
                            self.rollback(snap);
                        }
                    }
                    return Ok(());
                }
            }
        }
        let mut ext_matches: Vec<(u16, u32, bool)> = Vec::new();
        if let Some(&trait_hash) = self.world.def_hash.get(&trait_def) {
            let rows = self.world.impl_rows_for(trait_hash, self_ty);
            for &(rec_id, row, blanket) in rows.iter() {
                let Some(self_args) = self.world.impl_self_and_args(rec_id, row) else {
                    continue;
                };
                let (imp_def, impl_self, ref impl_args) = *self_args;
                let snapshot = self.snapshot();
                let generic = self.fresh_args(imp_def)?;
                let pat = self.world.tys.subst(impl_self, &generic);
                let mut fits = self.unify(pat, self_ty);
                if fits {
                    for (a, b) in impl_args.iter().skip(1).zip(&resolved[1..]) {
                        let sub = self.world.tys.subst(*a, &generic);
                        if !self.unify(sub, *b) {
                            fits = false;
                            break;
                        }
                    }
                }
                self.rollback(snapshot);
                if fits {
                    ext_matches.push((rec_id, row, blanket));
                }
            }
        }
        if !strict
            && (local_matches
                .iter()
                .any(|imp| self.world.impl_self.get(imp).is_some_and(|&ty| self.world.tys.kind(ty) != K::Param))
                || ext_matches.iter().any(|&(_, _, blanket)| !blanket))
        {
            ext_matches.retain(|&(_, _, blanket)| !blanket);
        }
        if local_matches.len() == 1 && ext_matches.is_empty() {
            let imp = local_matches[0];
            let snapshot = self.snapshot();
            let impl_self = (*self.world.impl_self)[&imp];
            if !strict
                && imp == self.world.def_parent[self.t.def as usize]
                && impl_self == self_ty
                && let Some((_, params)) = self.world.impl_trait.get(&imp)
                && params.len() + 1 == resolved.len()
            {
                let mut prefix = vec![self_ty];
                prefix.extend_from_slice(params);
                self.bound_args_match(trait_def, &prefix, &resolved);
                return Ok(());
            }
            let generic = self.fresh_args(imp)?;
            let pat = self.world.tys.subst(impl_self, &generic);
            let _ = self.unify(pat, self_ty);
            if let Some((_, impl_args)) = self.world.impl_trait.get(&imp).cloned() {
                for (a, b) in impl_args.iter().zip(&resolved[1..]) {
                    let sub = self.world.tys.subst(*a, &generic);
                    let _ = self.unify(sub, *b);
                }
            }
            if strict
                && self.world.tys.has_param(self_ty)
                && let Some(predicates) = self.world.bounds.get(&imp).cloned()
            {
                for (raw, bound, params) in predicates {
                    if bound != trait_def || params.len() + 1 != resolved.len() {
                        continue;
                    }
                    let subject = self.world.tys.subst(raw, &generic);
                    let subject = self.resolve_vars(subject);
                    if self.world.tys.kind(subject) != K::Param {
                        continue;
                    }
                    let mut predicate = vec![subject];
                    predicate.extend(params.iter().map(|&param| self.world.tys.subst(param, &generic)));
                    self.unify_unique_trait_impl(bound, &predicate)?;
                }
            }
            if strict && !self.call_bounds_hold(imp, &generic)? {
                self.rollback(snapshot);
            } else if !strict {
                self.infer_forwarded_args(imp, None, trait_def, &generic, &resolved)?;
            }
        } else if local_matches.is_empty() && ext_matches.len() == 1 {
            let (rec_id, row, _) = ext_matches[0];
            if let Some(self_args) = self.world.impl_self_and_args(rec_id, row) {
                let (imp_def, impl_self, ref impl_args) = *self_args;
                if strict {
                    let kind = self.world.tys.kind(impl_self);
                    let identity = kind == K::Param
                        && impl_args.as_slice() == [impl_self, impl_self]
                        && (self.world.path_eq(trait_def, "core::convert::From")
                            || self.world.path_eq(trait_def, "core::borrow::Borrow")
                            || self.world.path_eq(trait_def, "core::borrow::BorrowMut"));
                    let forwarding = kind.is_ref()
                        && self.world.tys.kind(self.world.tys.inner(impl_self)) == K::Param
                        && impl_args.as_slice() == [impl_self, self.world.tys.inner(impl_self)]
                        && (self.world.path_eq(trait_def, "core::borrow::Borrow")
                            || self.world.path_eq(trait_def, "core::borrow::BorrowMut"));
                    let concrete = self.world.def_params[imp_def as usize] == 0
                        && !self.world.tys.has_param(impl_self)
                        && !self.world.tys.has_infer_or_error(impl_self)
                        && impl_args.len() == resolved.len();
                    let structural = self.world.tys.has_infer(self_ty)
                        && !kind.is_infer()
                        && kind != K::Param
                        && impl_args.len() == resolved.len()
                        && self.world.def_node[imp_def as usize] != NONE;
                    if !identity && !forwarding && !concrete && !structural {
                        return Ok(());
                    }
                }
                let generic = self.fresh_args(imp_def)?;
                let pat = self.world.tys.subst(impl_self, &generic);
                let _ = self.unify(pat, self_ty);
                for (a, b) in impl_args.iter().skip(1).zip(&resolved[1..]) {
                    let sub = self.world.tys.subst(*a, &generic);
                    let _ = self.unify(sub, *b);
                }
                if !strict {
                    self.infer_forwarded_args(imp_def, Some((rec_id, row)), trait_def, &generic, &resolved)?;
                    if self.world.path_eq(trait_def, "core::convert::From")
                        && generic.iter().any(|&ty| self.has_unresolved(ty))
                        && let Some(predicates) = self.world.impl_trait_preds(rec_id, row)
                    {
                        for &(bound, ref params) in predicates.iter() {
                            if let &[subject, target] = params.as_slice()
                                && let Some(bound) = self.world.def_for_hash(bound)
                                && self.world.path_eq(bound, "core::convert::Into")
                            {
                                let subject = self.world.tys.subst(subject, &generic);
                                let target = self.world.tys.subst(target, &generic);
                                self.infer_bound_argument(bound, subject, target)?;
                            }
                        }
                    }
                }
            }
        }
        Ok(())
    }

    fn field_visible(&mut self, adt: u32, index: usize) -> bool {
        let Some(&file) = self.items.def_file.get(&adt) else {
            return true;
        };
        let owner = crate::collect::module_of(self.world, adt);
        let caller = self.tycx.module;
        if caller == owner {
            return true;
        }
        let node = self.world.def_node[adt as usize];
        if node == NONE || self.world.ext.def_src.contains_key(&adt) {
            return true;
        }
        let src = self.items.files[file as usize].src();
        let field = src
            .children(node)
            .into_iter()
            .filter(|&child| {
                matches!(src.kind(child), N::NamedField | N::TupleField) && !crate::collect::cfg_off(&src, self.items.cfg_for(file), child)
            })
            .nth(index)
            .expect("lowered field has a declaration");
        self.declaration_visible(owner, src, field)
    }

    fn declaration_visible(&mut self, owner: u32, src: Src<'_>, node: u32) -> bool {
        let mut caller = self.tycx.module;
        let mut scope = owner;
        if let Some(vis) = src.first_child_of_kind(node, N::Vis) {
            let lo = src.lo(vis);
            if src.hi(vis) == lo + 1 {
                return true;
            }
            scope = match src.tok(lo + 2) {
                T::KwCrate => self.world.crate_root_of(owner),
                T::KwSuper => crate::collect::module_of(self.world, self.world.def_parent[owner as usize]),
                T::KwSelfValue => owner,
                T::KwIn => {
                    let Some(path) = src.first_child_of_kind(vis, N::Path) else {
                        return false;
                    };
                    let segs = segments(&src, path);
                    let Some(PathRes::Def(module)) = crate::collect::resolve_module_path(self.world, self.items, owner, &src, &segs, 0)
                    else {
                        return false;
                    };
                    module
                }
                _ => return false,
            };
        }
        while caller != NONE {
            if caller == scope {
                return true;
            }
            caller = self.world.def_parent[caller as usize];
        }
        false
    }

    fn check_field(&mut self, expr: u32) -> R<Ty> {
        let base = self.src.children(expr)[0];
        let name_token = self.src.hi(expr) - 1;
        let name_text = self.src.ident(name_token).to_string();
        let base_ty = self.check_expr(base, Expect::None)?;
        let mut current = base_ty;
        let mut derefs = 0u8;
        loop {
            let s = self.normalize(current);
            let k = self.world.tys.kind(s);
            match k {
                K::Tuple => {
                    let Ok(index) = name_text.parse::<usize>() else {
                        return type_error("no such field on a tuple", expr);
                    };
                    let elems = self.world.tys.args_of(s);
                    if index >= elems.len() {
                        return type_error("tuple index out of range", expr);
                    }
                    let ty = elems[index];
                    self.adj_mut(base).derefs = derefs;
                    self.set_res(expr, Res::Field(index as u32));
                    return Ok(ty);
                }
                K::Adt => {
                    let adt = self.world.tys.a(s);
                    if self.is_ext(adt) && !self.world.load_adt(adt) {
                        return unsupported("field of an extern type that did not import", expr);
                    }
                    if self.world.def_ty[adt as usize] == Tys::ERROR {
                        return unsupported("field of a type whose fields did not lower", expr);
                    }
                    if !matches!(self.world.kind(adt), DefKind::Struct | DefKind::Union) && self.world.deref_target(s).is_none() {
                        return unsupported("field of a non-struct", expr);
                    }
                    let sym = self.sym(&name_text);
                    let opaque_fields = self.is_ext(adt)
                        && (self.world.lang_def("owned_box") == Some(adt)
                            || self.world.path_small(adt) == "core::mem::manually_drop::ManuallyDrop");
                    let fields = &self.world.def_fields[adt as usize];
                    let field_pos = if opaque_fields {
                        None
                    } else {
                        fields.iter().position(|field| field.name == sym)
                    };
                    let Some(index) = field_pos.filter(|&index| self.field_visible(adt, index)) else {
                        let zonked = self.zonk(s);
                        if let Some((target, overloaded)) = self.world.deref_target(zonked)
                            && derefs < 7
                        {
                            if overloaded {
                                self.adj_mut(base).overloaded |= 1 << derefs;
                            }
                            derefs += 1;
                            current = target;
                            continue;
                        }
                        return unsupported("field not found on the type or through Deref", expr);
                    };
                    let field_ty = self.world.def_fields[adt as usize][index].ty;
                    let args = self.world.tys.args_of(s).to_vec();
                    let ty = self.world.subst_ty(field_ty, &args);
                    self.adj_mut(base).derefs = derefs;
                    self.set_res(expr, Res::Field(index as u32));
                    return Ok(ty);
                }
                K::Ref | K::RefMut => {
                    derefs += 1;
                    current = self.world.tys.inner(s);
                }
                K::Param
                    if derefs < 7
                        && let Some((target, _)) = self.autoderef_step(s) =>
                {
                    self.adj_mut(base).overloaded |= 1 << derefs;
                    derefs += 1;
                    current = target;
                }
                K::Var | K::IntVar | K::FloatVar => return unsupported("field access on an uninferred type", expr),
                _ => return unsupported("field access through Deref", expr),
            }
        }
    }

    fn check_struct_expr(&mut self, expr: u32, expect: Expect) -> R<Ty> {
        let children = self.src.children(expr);
        let path = children[0];
        let var = self.fresh(K::Var);
        let def = self.resolve_ctor_path(path, var, expr)?;
        self.set_res(expr, Res::Def(def));
        if let Expect::Has(exp_ty) = expect {
            let exp_s = self.shallow(exp_ty);
            let var_s = self.shallow(var);
            if self.world.tys.kind(exp_s) == K::Adt && self.world.tys.kind(var_s) == K::Adt {
                let snap = self.snapshot();
                if !self.unify(var, exp_ty) {
                    self.rollback(snap);
                }
            }
        }
        let fields = self.world.def_fields[def as usize].clone();
        let args = self.adt_args_of(var);
        let mut seen = DenseBitSet::new_empty(fields.len());
        let mut has_base = false;
        for init in &children[1..] {
            match self.src.kind(*init) {
                N::FieldInit => {
                    if crate::collect::cfg_off(&self.src, self.items.cfg_for(self.t.file), *init) {
                        continue;
                    }
                    let token = self
                        .src
                        .children(*init)
                        .into_iter()
                        .filter(|&c| self.src.kind(c) == N::Attr)
                        .map(|c| self.src.hi(c))
                        .max()
                        .unwrap_or_else(|| self.src.lo(*init));
                    let name = self.sym(self.src.ident(token));
                    let Some(index) = fields.iter().position(|field| field.name == name) else {
                        return type_error("no such field in struct literal", *init);
                    };
                    if !seen.insert(index) {
                        return type_error("duplicate field in struct literal", *init);
                    }
                    let ty = self.world.subst_ty(fields[index].ty, &args);
                    self.set_res(*init, Res::Field(index as u32));
                    let parts = self.src.children(*init);
                    let value = *parts.last().expect("field value");
                    if self.src.kind(value) == N::ExprClosure && self.world.tys.kind(fields[index].ty) == K::Param {
                        self.check_args_for_def(def, &args, &[fields[index].ty], &[value], &[ty], *init)?;
                    } else {
                        let actual = self.check_expr(value, Expect::Has(ty))?;
                        self.coerce(value, actual, ty)?;
                    }
                }
                N::StructBase => {
                    let base = self.src.children(*init)[0];
                    let actual = self.check_expr(base, Expect::Has(var))?;
                    self.coerce(base, actual, var)?;
                    has_base = true;
                }
                _ => return unsupported("struct literal member", *init),
            }
        }
        if self.world.kind(def) == DefKind::Union {
            if has_base || seen.count() != 1 {
                return type_error("union literal requires one field", expr);
            }
        } else if !has_base && seen.count() != seen.domain_size() {
            return type_error("missing fields in struct literal", expr);
        }
        if has_base {
            seen.insert_all();
        }
        if self.world.kind(def) != DefKind::Variant && seen.iter().any(|index| !self.field_visible(def, index)) {
            return type_error("private field in struct literal", expr);
        }
        Ok(var)
    }

    fn check_cond(&mut self, cond: u32) -> R<()> {
        if self.src.kind(cond) == N::ExprLet {
            let children = self.src.children(cond);
            let (pat, init) = (children[0], children[1]);
            let ty = self.check_expr(init, Expect::None)?;
            self.check_pat(pat, ty, 0)?;
            self.set_ty(cond, Tys::BOOL);
            return Ok(());
        }
        if self.src.kind(cond) == N::ExprBinary && self.binary_op(cond) == "&&" && self.contains_let(cond) {
            let children = self.src.children(cond);
            self.check_cond(children[0])?;
            self.check_cond(children[1])?;
            self.set_res(cond, Res::Builtin);
            self.set_ty(cond, Tys::BOOL);
            return Ok(());
        }
        let ty = self.check_expr(cond, Expect::Has(Tys::BOOL))?;
        self.coerce(cond, ty, Tys::BOOL)
    }

    pub fn contains_let(&self, cond: u32) -> bool {
        match self.src.kind(cond) {
            N::ExprLet => true,
            N::ExprBinary if self.binary_op(cond) == "&&" => self.src.children(cond).iter().any(|child| self.contains_let(*child)),
            _ => false,
        }
    }

    fn check_if(&mut self, expr: u32, expect: Expect) -> R<Ty> {
        let children: Vec<u32> = self
            .src
            .children(expr)
            .into_iter()
            .filter(|c| self.src.kind(*c) != N::Attr)
            .collect();
        let cond = children[0];
        let then = children[1];
        let els = children.get(2).copied();
        let scope = self.scopes.len();
        self.check_cond(cond)?;
        let cond_diverges = self.diverges;
        let Some(els) = els else {
            self.diverges = false;
            let then_ty = self.check_block(then, Expect::Has(Tys::UNIT))?;
            self.scopes.truncate(scope);
            self.coerce_branch(then, then_ty, Tys::UNIT)?;
            self.diverges = cond_diverges;
            return Ok(Tys::UNIT);
        };
        self.diverges = false;
        let then_expect = if matches!(expect, Expect::Has(_)) { expect } else { Expect::None };
        let then_ty = self.check_block(then, then_expect)?;
        let then_diverges = self.diverges;
        self.scopes.truncate(scope);
        if let Expect::Has(target) = expect
            && !(self.kind_of(target) == K::Var && self.kind_of(then_ty) == K::FnDef)
        {
            self.coerce_branch(then, then_ty, target)?;
            self.diverges = false;
            let else_ty = self.check_expr(els, Expect::Has(target))?;
            let else_diverges = self.diverges;
            self.coerce_branch(els, else_ty, target)?;
            self.diverges = cond_diverges || (then_diverges && else_diverges);
            let then_never = self.kind_of(then_ty) == K::Never;
            let else_never = self.kind_of(else_ty) == K::Never;
            return if then_never && else_never { Ok(Tys::NEVER) } else { Ok(target) };
        }
        let then_never = self.kind_of(then_ty) == K::Never;
        let else_expect = if then_never || self.is_coercible_ref(then_ty) {
            Expect::None
        } else {
            Expect::Has(then_ty)
        };
        self.diverges = false;
        let else_ty = self.check_expr(els, else_expect)?;
        let else_diverges = self.diverges;
        self.diverges = cond_diverges || (then_diverges && else_diverges);
        let else_never = self.kind_of(else_ty) == K::Never;
        if then_never && else_never {
            return Ok(Tys::NEVER);
        }
        if then_never {
            self.coerce_branch(then, then_ty, else_ty)?;
            return Ok(else_ty);
        }
        if else_never {
            self.coerce_branch(els, else_ty, then_ty)?;
            return Ok(then_ty);
        }
        let snap = self.snapshot();
        if self.coerce_branch(els, else_ty, then_ty).is_ok() {
            return Ok(then_ty);
        }
        self.rollback(snap);
        let snap = self.snapshot();
        if self.coerce_branch(then, then_ty, else_ty).is_ok() {
            return Ok(else_ty);
        }
        self.rollback(snap);
        if let Some(lub) = self.lub_ref(then_ty, else_ty) {
            self.coerce_branch(then, then_ty, lub)?;
            self.coerce_branch(els, else_ty, lub)?;
            return Ok(lub);
        }
        self.coerce_branch(els, else_ty, then_ty)?;
        Ok(then_ty)
    }

    fn is_coercible_ref(&mut self, ty: Ty) -> bool {
        let s = self.shallow(ty);
        let k = self.world.tys.kind(s);
        if k == K::FnDef {
            return true;
        }
        if !k.is_ref() {
            return false;
        }
        let inner = self.shallow(self.world.tys.inner(s));
        let ik = self.world.tys.kind(inner);
        k == K::RefMut || ik == K::Array || ik == K::Adt
    }

    fn fn_def_to_ptr(&mut self, ty: Ty) -> Option<Ty> {
        let def = self.world.tys.a(ty);
        let args = self.world.tys.args_of(ty).to_vec();
        let sig = self.world.ext_def_ty(def);
        if sig.is_none() || self.world.tys.kind(sig) != K::FnPtr {
            return None;
        }
        Some(self.world.tys.subst(sig, &args))
    }

    fn lub_ref(&mut self, a: Ty, b: Ty) -> Option<Ty> {
        let sa = self.shallow(a);
        let sb = self.shallow(b);
        let ka = self.world.tys.kind(sa);
        let kb = self.world.tys.kind(sb);
        if ka == K::FnDef && kb == K::FnDef {
            let pa = self.fn_def_to_ptr(sa)?;
            let pb = self.fn_def_to_ptr(sb)?;
            let snap = self.snapshot();
            if self.unify(pa, pb) {
                return Some(pa);
            }
            self.rollback(snap);
            return None;
        }
        if (ka == K::FnDef && kb == K::FnPtr) || (ka == K::FnPtr && kb == K::FnDef) {
            let (fd, fp) = if ka == K::FnDef { (sa, sb) } else { (sb, sa) };
            let p = self.fn_def_to_ptr(fd)?;
            let snap = self.snapshot();
            if self.unify(p, fp) {
                return Some(fp);
            }
            self.rollback(snap);
            return None;
        }
        if !ka.is_ref() || !kb.is_ref() {
            return None;
        }
        let mutable = ka == K::RefMut && kb == K::RefMut;
        let ia = self.shallow(self.world.tys.inner(sa));
        let ib = self.shallow(self.world.tys.inner(sb));
        let ika = self.world.tys.kind(ia);
        let ikb = self.world.tys.kind(ib);
        if matches!(ika, K::Array | K::Slice) || matches!(ikb, K::Array | K::Slice) {
            let elem = if matches!(ika, K::Array | K::Slice) {
                self.world.tys.inner(ia)
            } else {
                self.world.tys.inner(ib)
            };
            let slice = self.world.tys.slice(elem);
            return Some(self.world.tys.reference(slice, mutable));
        }
        if ika == K::Str || ikb == K::Str {
            return Some(self.world.tys.reference(Tys::STR, mutable));
        }
        if !mutable && (ka == K::RefMut || kb == K::RefMut) {
            return Some(self.world.tys.reference(ia, false));
        }
        None
    }

    fn coerce_branch(&mut self, node: u32, actual: Ty, target: Ty) -> R<()> {
        self.coerce(node, actual, target)
    }

    fn check_match(&mut self, expr: u32, expect: Expect) -> R<Ty> {
        let children = self.src.children(expr);
        let scrutinee = children[0];
        let arms: Vec<u32> = children[1..]
            .iter()
            .copied()
            .filter(|&arm| !crate::collect::cfg_off(&self.src, self.items.cfg_for(self.t.file), arm))
            .collect();
        let mut scrut_expect = Expect::None;
        if let Expect::Has(target) = expect
            && arms.len() == 2
            && let Some(res_def) = self.world.prelude_def("Result", true)
        {
            let mut has_ok_pass = false;
            let mut has_err_arm = false;
            for &arm in &arms {
                let parts: Vec<u32> = self
                    .src
                    .children(arm)
                    .into_iter()
                    .filter(|&c| self.src.kind(c) != N::Attr)
                    .collect();
                if parts.len() == 2 && self.src.kind(parts[0]) == N::PatTupleStruct {
                    let pc = self.src.children(parts[0]);
                    if let Some(&p_path) = pc.first()
                        && self.src.kind(p_path) == N::Path
                    {
                        let segs = segments(&self.src, p_path);
                        let last_name = segs.last().map(|&s| seg_name(&self.src, s)).unwrap_or("");
                        if last_name == "Ok"
                            && pc.len() == 2
                            && self.src.kind(pc[1]) == N::PatIdent
                            && self.src.kind(parts[1]) == N::ExprPath
                        {
                            let bind_name = self.src.ident(self.src.hi(pc[1]) - 1);
                            let body_c = self.src.children(parts[1]);
                            if let Some(&bp) = body_c.first()
                                && self.src.kind(bp) == N::Path
                            {
                                let bsegs = segments(&self.src, bp);
                                if bsegs.len() == 1 && seg_name(&self.src, bsegs[0]) == bind_name {
                                    has_ok_pass = true;
                                }
                            }
                        } else if last_name == "Err" {
                            has_err_arm = true;
                        }
                    }
                }
            }
            if has_ok_pass && has_err_arm {
                let err_var = self.fresh(K::Var);
                scrut_expect = Expect::Has(self.world.tys.adt(res_def, &[target, err_var]));
            }
        }
        let scrut_ty = self.check_expr(scrutinee, scrut_expect)?;
        let scrut_diverges = self.diverges;
        let mut all_diverge = true;
        let mut all_never = true;
        if let Expect::Has(target) = expect {
            for &arm in &arms {
                let parts: Vec<u32> = self
                    .src
                    .children(arm)
                    .into_iter()
                    .filter(|&c| self.src.kind(c) != N::Attr)
                    .collect();
                let scope = self.scopes.len();
                self.check_pat(parts[0], scrut_ty, 0)?;
                let mut body = parts[1];
                if self.src.kind(body) == N::Guard {
                    let guard = self.src.children(body)[0];
                    self.check_cond(guard)?;
                    body = parts[2];
                }
                self.diverges = false;
                let ty = self.check_expr(body, Expect::Has(target))?;
                all_diverge &= self.diverges;
                if self.kind_of(ty) != K::Never {
                    all_never = false;
                }
                self.coerce(body, ty, target)?;
                self.scopes.truncate(scope);
            }
            self.diverges = scrut_diverges || (all_diverge && !arms.is_empty());
            if arms.is_empty() || all_never {
                return Ok(Tys::NEVER);
            }
            return Ok(target);
        }
        let mut arm_bodies: Vec<(u32, Ty)> = Vec::with_capacity(arms.len());
        let mut target: Option<Ty> = None;
        for &arm in &arms {
            let parts: Vec<u32> = self
                .src
                .children(arm)
                .into_iter()
                .filter(|&c| self.src.kind(c) != N::Attr)
                .collect();
            let scope = self.scopes.len();
            self.check_pat(parts[0], scrut_ty, 0)?;
            let mut body = parts[1];
            if self.src.kind(body) == N::Guard {
                let guard = self.src.children(body)[0];
                self.check_cond(guard)?;
                body = parts[2];
            }
            self.diverges = false;
            let arm_expect = match target {
                Some(t) if !self.is_coercible_ref(t) => Expect::Has(t),
                _ => Expect::None,
            };
            let ty = self.check_expr(body, arm_expect)?;
            all_diverge &= self.diverges;
            if self.kind_of(ty) != K::Never {
                all_never = false;
                if target.is_none() {
                    target = Some(ty);
                }
            }
            arm_bodies.push((body, ty));
            self.scopes.truncate(scope);
        }
        self.diverges = scrut_diverges || (all_diverge && !arms.is_empty());
        if arms.is_empty() || all_never {
            return Ok(Tys::NEVER);
        }
        let mut final_target = target.unwrap_or(Tys::UNIT);
        for &(body, ty) in &arm_bodies {
            if self.kind_of(ty) == K::Never {
                continue;
            }
            let snap = self.snapshot();
            if self.coerce(body, ty, final_target).is_ok() {
                continue;
            }
            self.rollback(snap);
            if let Some(lub) = self.lub_ref(final_target, ty) {
                final_target = lub;
            } else {
                let snap2 = self.snapshot();
                if self.coerce(arm_bodies[0].0, final_target, ty).is_ok() {
                    final_target = ty;
                } else {
                    self.rollback(snap2);
                }
            }
        }
        for &(body, ty) in &arm_bodies {
            self.coerce(body, ty, final_target)?;
        }
        Ok(final_target)
    }

    fn pinned_future_output(&mut self, from: Ty, to: Ty) -> Option<(Ty, Ty)> {
        if !self.world.path_eq(self.world.tys.a(from), "core::pin::Pin") {
            return None;
        }
        let owned_box = self.world.lang_def("owned_box")?;
        let mut pointees = [from, to];
        for pin in &mut pointees {
            let boxed = self.normalize(*self.world.tys.args_of(*pin).first()?);
            if self.world.tys.kind(boxed) != K::Adt || self.world.tys.a(boxed) != owned_box {
                return None;
            }
            *pin = self.normalize(*self.world.tys.args_of(boxed).first()?);
        }
        let [future, object] = pointees;
        if self.world.tys.kind(object) != K::Dyn {
            return None;
        }
        let dyn_id = self.world.tys.a(object);
        if !self
            .world
            .dyn_preds_of(dyn_id)?
            .iter()
            .any(|(k, _, _, term)| *k == 1 && term.is_some())
        {
            return None;
        }
        let (principal, _) = self.world.dyn_principal_trait(dyn_id)?;
        if self.world.lang_def("future_trait") != Some(principal) {
            return None;
        }
        Some((self.future_output_of(future)?, self.future_output_of(object)?))
    }

    fn check_cast(&mut self, expr: u32, inner: u32, from: Ty, to: Ty) -> R<()> {
        let fs_s = self.shallow(from);
        let fs = self.normalize(fs_s);
        let ts_s = self.shallow(to);
        let ts = self.normalize(ts_s);
        let fk = self.world.tys.kind(fs);
        let tk = self.world.tys.kind(ts);
        let numeric = |k: K| k.is_numeric() || k == K::IntVar || k == K::FloatVar;
        let ok = match (fk, tk) {
            (f, t) if numeric(f) && numeric(t) => true,
            (K::Bool | K::Char, t) if t.is_int() => true,
            (K::Adt, t) if t.is_int() => {
                let def = self.world.tys.a(fs);
                let _ = self.world.load_adt(def);
                self.world.kind(def) == DefKind::Enum
                    && !self.world.def_variants[def as usize].is_empty()
                    && self.world.def_variants[def as usize]
                        .iter()
                        .all(|v| self.world.def_fields[*v as usize].is_empty())
            }
            (K::U8, K::Char) => true,
            (K::IntVar, K::Char) => {
                self.unify(fs, Tys::U8);
                true
            }
            (f, t) if (f.is_ptr() || f.is_ref()) && t.is_ptr() => {
                if f.is_ref() {
                    let fi = self.world.tys.inner(fs);
                    let ti = self.world.tys.inner(ts);
                    let snap = self.snapshot();
                    if self.unify(fi, ti) {
                        self.adj_mut(inner).coerce = Coerce::RefToPtr;
                    } else {
                        self.rollback(snap);
                        if self.kind_of(ti) == K::Dyn {
                            return self.coerce(inner, fs, ts);
                        }
                        let fi_s = self.shallow(fi);
                        if self.world.tys.kind(fi_s) == K::Array && self.unify(self.world.tys.inner(fi_s), ti) {
                            self.adj_mut(inner).coerce = Coerce::RefToPtr;
                        } else {
                            return unsupported("reference to pointer cast with a different pointee", expr);
                        }
                    }
                }
                true
            }
            (f, t) if f.is_ptr() && t.is_int() => true,
            (K::Adt, K::Adt) if self.world.tys.a(fs) == self.world.tys.a(ts) => {
                if self.world.path_eq(self.world.tys.a(fs), "core::pin::Pin") {
                    return self.coerce(inner, fs, ts);
                }
                let first = self.world.tys.args_of(ts).first().copied();
                let is_dyn = first.is_some_and(|a| {
                    let s = self.shallow(a);
                    self.world.tys.kind(s) == K::Dyn
                });
                if is_dyn {
                    self.adj_mut(inner).coerce = Coerce::UnsizeDyn(ts);
                    true
                } else {
                    false
                }
            }
            (f, t) if f.is_ref() && t.is_ref() => {
                let compat_mut = f == K::RefMut || t == K::Ref;
                let fi0 = self.shallow(self.world.tys.inner(fs));
                let from_inner = self.normalize(fi0);
                let ti0 = self.shallow(self.world.tys.inner(ts));
                let target_inner = self.normalize(ti0);
                if compat_mut && self.world.tys.kind(target_inner) == K::Dyn {
                    self.adj_mut(inner).coerce = Coerce::UnsizeDyn(ts);
                    true
                } else if compat_mut
                    && matches!(self.world.tys.kind(from_inner), K::Array | K::ArrayConst)
                    && self.world.tys.kind(target_inner) == K::Slice
                {
                    let fe = self.world.tys.inner(from_inner);
                    let te = self.world.tys.inner(target_inner);
                    if self.unify(fe, te) {
                        self.adj_mut(inner).coerce = Coerce::Unsize;
                        true
                    } else {
                        false
                    }
                } else if f == K::RefMut && t == K::Ref && self.unify(from_inner, target_inner) {
                    self.adj_mut(inner).coerce = Coerce::MutToConst;
                    true
                } else {
                    false
                }
            }
            (_, K::Var) => true,
            (K::FnPtr, t) if t.is_ptr() || t.is_int() => true,
            (K::FnDef, t) if t == K::FnPtr || t.is_ptr() || t.is_int() => {
                self.adj_mut(inner).coerce = Coerce::FnItemToFnPtr;
                true
            }
            (f, t) if (f.is_int() || f == K::IntVar) && t.is_ptr() => {
                let ti = self.world.tys.inner(ts);
                !matches!(self.kind_of(ti), K::Slice | K::Str | K::Dyn)
            }
            (f, t) if f == t => self.unify(fs, ts),
            _ => false,
        };
        if !ok {
            return unsupported("cast kind", expr);
        }
        if fk.is_ptr() && tk.is_ptr() {
            let fi = self.world.tys.inner(fs);
            let ti = self.world.tys.inner(ts);
            if self.kind_of(ti) == K::Var && (fk == tk || tk == K::Ptr) && !self.unify(fi, ti) {
                return self.mismatch(expr, ti, fi);
            }
            let (fik, tik) = (self.kind_of(fi), self.kind_of(ti));
            if tik == K::Dyn || (fik == K::Dyn && matches!(tik, K::Slice | K::Str)) {
                return unsupported("fat pointer cast", expr);
            }
        }
        Ok(())
    }
}

fn expect_int(expect: Expect) -> Expect {
    match expect {
        Expect::Cast(_) => Expect::None,
        other => other,
    }
}

fn contains_infer(src: &Src, node: u32) -> bool {
    let first = src.first(node);
    (first..=node).any(|child| matches!(src.kind(child), N::TyInfer | N::ExprUnderscore))
}

pub enum ValueRes {
    Local(u32),
    ConstParam(u32),
    Def(u32, u32),
    TypeDef(u32),
    SelfCtor(Ty),
    Assoc(u32, Ty, Ty),
    NonZeroConst(Ty, crate::world::ConstVal),
    PrimConst(K, u32),
    PrimBytes(K, u8),
}

pub type MethodCand = (u32, Ty, Option<Vec<Ty>>);
