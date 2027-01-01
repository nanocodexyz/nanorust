use crate::check::{Coerce, IterStage, Res, Typeck};
use crate::collect::SourceFile;
use crate::syn::Src;
use crate::ty::{K, Ty};
use crate::world::{CaptureMode, ClosureKind, DefKind, NONE, World};
use nanorust_sim_core::{Canary, armed};
use nanorust_syntax::{Category, N, T};

const MAX_PROJ: usize = 8;
const MAX_DATAFLOW_ITERS: usize = 32;
const MAX_COPY_DEPTH: u8 = 16;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum BorrowErrorKind {
    UseAfterMove,
    ConflictingBorrow,
    MutateImmutable,
    DanglingLocalRef,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BorrowError {
    pub kind: BorrowErrorKind,
    pub def: u32,
    pub span: u32,
    pub message: String,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Proj {
    Deref,
    Field(u32),
    Index,
    SliceElem(u32),
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct Place {
    local: u32,
    proj: [Proj; MAX_PROJ],
    proj_len: u8,
}

impl Place {
    #[inline]
    fn local(local: u32) -> Self {
        Self {
            local,
            proj: [Proj::Deref; MAX_PROJ],
            proj_len: 0,
        }
    }

    #[inline]
    fn push(&mut self, p: Proj) {
        if (self.proj_len as usize) < MAX_PROJ {
            self.proj[self.proj_len as usize] = p;
            self.proj_len += 1;
        }
    }

    #[inline]
    fn slice(&self) -> &[Proj] {
        &self.proj[..self.proj_len as usize]
    }
}

fn places_conflict(a: &Place, b: &Place) -> bool {
    if a.local != b.local {
        return false;
    }
    let sa = a.slice();
    let sb = b.slice();
    let n = sa.len().min(sb.len());
    for i in 0..n {
        if let (Proj::Field(fa), Proj::Field(fb)) = (sa[i], sb[i])
            && fa != fb
            && !armed(Canary::BorrowckBreaksDisjointFields)
        {
            return false;
        }
        if let (Proj::SliceElem(fa), Proj::SliceElem(fb)) = (sa[i], sb[i])
            && fa != fb
        {
            return false;
        }
    }
    true
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Mutability {
    Mutable,
    ImmutableLocal,
    ImmutableRef,
}

#[derive(Clone, Copy, Debug)]
struct PlaceInfo {
    place: Place,
    mutability: Mutability,
    from_local_stack: bool,
    outer_ref_local: u32,
    derefs_shared_ref: bool,
}

#[derive(Clone, Copy, Debug)]
struct Loan {
    place: Place,
    mutability: Mutability,
    mutable: bool,
    two_phase: bool,
    from_local_stack: bool,
}

#[derive(Clone, Copy, Debug)]
enum Op {
    DeclareUninit(u32),
    Init(u32),
    Read {
        place: Place,
        node: u32,
    },
    Move {
        place: Place,
        node: u32,
    },
    Assign {
        place: Place,
        mutability: Mutability,
        rhs_slot: u32,
        node: u32,
    },
    Mutate {
        place: Place,
        mutability: Mutability,
        node: u32,
    },
    MutateTemp {
        mutability: Mutability,
        node: u32,
    },
    Borrow {
        dst: u32,
        loan: u32,
        node: u32,
    },
    Reborrow {
        dst: u32,
        src: u32,
        loan: u32,
        node: u32,
    },
    ActivateTwoPhase {
        slot: u32,
        loan: u32,
        active: u32,
        node: u32,
    },
    SetOrigin {
        dst: u32,
        src: u32,
    },
    MergeOrigin {
        dst: u32,
        src: u32,
    },
    MergeNonLocalOrigin {
        dst: u32,
        src: u32,
    },
    ClearOrigin {
        dst: u32,
    },
    UseSlot(u32),
    StorageDead {
        local: u32,
        node: u32,
    },
    ReturnVal {
        slot: u32,
        node: u32,
    },
}

#[derive(Clone, Debug, Default)]
enum Term {
    #[default]
    None,
    Goto(u32),
    Branch(u32, u32),
    Switch(Vec<u32>),
    Return,
    Diverge,
}

#[derive(Default)]
struct BasicBlock {
    ops: Vec<Op>,
    term: Term,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum InitState {
    Unset,
    Uninit,
    MaybeInit,
    Init,
    PartialMoved(u64),
    Moved,
}

impl InitState {
    #[inline]
    fn join(self, other: InitState) -> InitState {
        if self == other {
            return self;
        }
        match (self, other) {
            (InitState::Unset, x) | (x, InitState::Unset) => x,
            (InitState::Moved, _) | (_, InitState::Moved) => InitState::Moved,
            (InitState::Init, InitState::Uninit)
            | (InitState::Uninit, InitState::Init)
            | (InitState::Init, InitState::MaybeInit)
            | (InitState::MaybeInit, InitState::Init)
            | (InitState::Uninit, InitState::MaybeInit)
            | (InitState::MaybeInit, InitState::Uninit) => InitState::MaybeInit,
            (InitState::Init, InitState::PartialMoved(m)) | (InitState::PartialMoved(m), InitState::Init) => InitState::PartialMoved(m),
            (InitState::PartialMoved(a), InitState::PartialMoved(b)) => InitState::PartialMoved(a | b),
            (InitState::Uninit | InitState::MaybeInit, InitState::PartialMoved(_))
            | (InitState::PartialMoved(_), InitState::Uninit | InitState::MaybeInit) => InitState::Moved,
            _ => InitState::Moved,
        }
    }

    #[inline]
    fn is_place_moved(self, place: &Place, moved_places: &[Place]) -> bool {
        match self {
            InitState::Moved => true,
            InitState::PartialMoved(mut mask) => {
                if place.proj_len == 0 {
                    return mask != 0;
                }
                while mask != 0 {
                    let bit = mask.trailing_zeros() as usize;
                    if let Some(mp) = moved_places.get(bit) {
                        if places_conflict(mp, place) {
                            return true;
                        }
                    } else {
                        return true;
                    }
                    mask &= mask - 1;
                }
                false
            }
            _ => false,
        }
    }
}

fn place_is_prefix_of(prefix: &Place, target: &Place) -> bool {
    if prefix.local != target.local || prefix.proj_len > target.proj_len {
        return false;
    }
    prefix.slice() == &target.slice()[..prefix.proj_len as usize]
}

pub(crate) fn is_copy_type(world: &World, src: Src<'_>, ty: Ty, fn_def: u32) -> bool {
    CopyCache::new(world).is_copy(world, src, ty, fn_def, 0)
}

struct CopyCache {
    copy_traits: Vec<u32>,
    copy_hash: Option<u128>,
}

impl CopyCache {
    fn new(world: &World) -> Self {
        let copy_hash = world.ext.lang.get("copy").copied();
        let mut copy_traits = Vec::new();
        if let Some(h) = copy_hash
            && let Some(&td) = world.ext.def_of_hash.get(&h)
        {
            copy_traits.push(td);
        }
        for &trait_def in world.trait_impls.keys() {
            if world.name(trait_def) == "Copy" && !copy_traits.contains(&trait_def) {
                let p = world.path_small(trait_def);
                if p == "core::marker::Copy" || p == "std::marker::Copy" || p.ends_with("::Copy") {
                    copy_traits.push(trait_def);
                }
            }
        }
        copy_traits.sort_unstable();
        Self { copy_traits, copy_hash }
    }

    #[inline]
    fn is_copy_trait(&self, world: &World, trait_def: u32) -> bool {
        self.trait_implies_copy(world, trait_def, 0)
    }

    fn trait_implies_copy(&self, world: &World, trait_def: u32, depth: u8) -> bool {
        if self.copy_traits.binary_search(&trait_def).is_ok() {
            return true;
        }
        if let Some(ch) = self.copy_hash
            && world.def_hash.get(&trait_def).copied() == Some(ch)
        {
            return true;
        }
        if world.name(trait_def) == "Copy"
            && (world.path_eq(trait_def, "core::marker::Copy") || world.path_eq(trait_def, "std::marker::Copy"))
        {
            return true;
        }
        if depth >= 4 {
            return false;
        }
        if let Some(bounds) = world.bounds.get(&trait_def) {
            for &(bty, super_td, _) in bounds {
                if world.tys.kind(bty) == K::Param
                    && world.tys.a(bty) == 0
                    && super_td != trait_def
                    && self.trait_implies_copy(world, super_td, depth + 1)
                {
                    return true;
                }
            }
        }
        false
    }

    fn is_copy(&self, world: &World, src: Src<'_>, ty: Ty, fn_def: u32, depth: u8) -> bool {
        if ty.is_none() || depth > MAX_COPY_DEPTH {
            return true;
        }
        let kind = world.tys.kind(ty);
        match kind {
            K::Bool
            | K::Char
            | K::I8
            | K::I16
            | K::I32
            | K::I64
            | K::I128
            | K::Isize
            | K::U8
            | K::U16
            | K::U32
            | K::U64
            | K::U128
            | K::Usize
            | K::F32
            | K::F64 => true,
            K::Never
            | K::Ref
            | K::Ptr
            | K::PtrMut
            | K::FnDef
            | K::FnPtr
            | K::Region
            | K::ConstInt
            | K::ConstExpr
            | K::IntVar
            | K::FloatVar
            | K::Error
            | K::Var => true,
            K::RefMut | K::Str | K::Slice | K::Dyn | K::Foreign => false,
            K::Array | K::ArrayConst => self.is_copy(world, src, world.tys.inner(ty), fn_def, depth + 1),
            K::Tuple => world
                .tys
                .args_of(ty)
                .iter()
                .all(|&a| self.is_copy(world, src, a, fn_def, depth + 1)),
            K::Param => {
                let mut cursor = fn_def;
                while cursor != NONE {
                    if let Some(bounds) = world.bounds.get(&cursor) {
                        for &(bty, trait_def, _) in bounds {
                            if bty == ty && self.is_copy_trait(world, trait_def) {
                                return true;
                            }
                        }
                    }
                    cursor = world.def_parent[cursor as usize];
                }
                false
            }
            K::Alias => {
                let mut cursor = fn_def;
                while cursor != NONE {
                    if let Some(bounds) = world.bounds.get(&cursor) {
                        for &(bty, trait_def, _) in bounds {
                            if bty == ty && self.is_copy_trait(world, trait_def) {
                                return true;
                            }
                        }
                    }
                    cursor = world.def_parent[cursor as usize];
                }
                true
            }
            K::Closure => {
                let id = world.tys.a(ty) as usize;
                let Some(info) = world.closures.get(id) else {
                    return false;
                };
                info.captures.iter().all(|cap| match cap.mode {
                    CaptureMode::ByRef => true,
                    CaptureMode::ByMutRef => false,
                    CaptureMode::ByValue => self.is_copy(world, src, cap.ty, fn_def, depth + 1),
                })
            }
            K::Adt => {
                let def = world.tys.a(ty);
                if world.kind(def) == DefKind::Opaque {
                    if let Some(&concrete) = world.opaque_concrete.get(&def) {
                        return self.is_copy(world, src, concrete, fn_def, depth + 1);
                    }
                    if let Some(obounds) = world.opaque_bounds.get(&def) {
                        return obounds.iter().any(|&(td, _)| self.is_copy_trait(world, td));
                    }
                    return false;
                }
                if world.has_drop_impl(def) {
                    return false;
                }
                let mut has_copy_impl = false;
                let mut local_impl_defs: Option<&[u32]> = None;
                for &td in &self.copy_traits {
                    if let Some(impls) = world.trait_impls_by_adt.get(&(td, def))
                        && !impls.is_empty()
                    {
                        has_copy_impl = true;
                        local_impl_defs = Some(impls.as_slice());
                        break;
                    }
                }
                if !has_copy_impl
                    && let Some(ch) = self.copy_hash
                    && let Some(&dh) = world.def_hash.get(&def)
                    && world.has_trait_impl(ch, dh)
                {
                    has_copy_impl = true;
                }
                if !has_copy_impl && has_local_derive_copy(world, src, def) {
                    has_copy_impl = true;
                }
                if !has_copy_impl {
                    return false;
                }
                let name = world.name(def);
                if matches!(
                    name,
                    "PhantomData" | "NonNull" | "Discriminant" | "TypeId" | "Ordering" | "Infallible"
                ) {
                    return true;
                }
                let args = world.tys.args_of(ty);
                if let Some(impls) = local_impl_defs {
                    for &impl_def in impls {
                        let bounds = world.bounds.get(&impl_def).map(Vec::as_slice).unwrap_or(&[]);
                        let mut ok = true;
                        for (idx, &arg) in args.iter().enumerate() {
                            let ak = world.tys.kind(arg);
                            if matches!(ak, K::Region | K::ConstInt | K::ConstExpr) {
                                continue;
                            }
                            let needs_copy = bounds.iter().any(|&(bty, btd, _)| {
                                world.tys.kind(bty) == K::Param && world.tys.a(bty) as usize == idx && self.is_copy_trait(world, btd)
                            });
                            if needs_copy && !self.is_copy(world, src, arg, fn_def, depth + 1) {
                                ok = false;
                                break;
                            }
                        }
                        if ok {
                            return true;
                        }
                    }
                    return false;
                }
                let kinds = world.def_param_kinds.get(&def).map(Vec::as_slice);
                for (idx, &arg) in args.iter().enumerate() {
                    let ak = world.tys.kind(arg);
                    if matches!(ak, K::Region | K::ConstInt | K::ConstExpr) {
                        continue;
                    }
                    // Const and lifetime generic arguments are not owned values that need `Copy`.
                    if ak == K::Param
                        && kinds.is_some_and(|ks| {
                            matches!(
                                ks.get(idx),
                                Some(&nanorust_export::schema::PARAM_CONST) | Some(&nanorust_export::schema::PARAM_LIFETIME)
                            )
                        })
                    {
                        continue;
                    }
                    if !self.is_copy(world, src, arg, fn_def, depth + 1) {
                        return false;
                    }
                }
                true
            }
        }
    }
}

fn has_local_derive_copy(world: &World, src: Src<'_>, def: u32) -> bool {
    let node = world.def_node[def as usize];
    if node == NONE || (node as usize) >= src.ast.kind.len() {
        return false;
    }
    let kw = match (world.kind(def), src.kind(node)) {
        (DefKind::Struct, N::ItemStruct) => T::KwStruct,
        (DefKind::Enum, N::ItemEnum) => T::KwEnum,
        (DefKind::Union, N::ItemUnion) => T::Ident,
        _ => return false,
    };
    let name_ok = if kw == T::Ident {
        (src.lo(node)..src.hi(node))
            .find(|&tok| src.tok(tok) == T::Ident && src.text(tok) == "union")
            .is_some_and(|tok| tok + 1 < src.hi(node) && src.ident(tok + 1) == world.name(def))
    } else {
        src.keyword_ident(node, kw).is_some_and(|tok| src.ident(tok) == world.name(def))
    };
    if !name_ok {
        return false;
    }
    for child in src.children(node) {
        if src.kind(child) == N::Attr {
            let mut saw_derive = false;
            for tok in src.lo(child)..src.hi(child) {
                if src.tok(tok) == T::Ident {
                    let txt = src.text(tok);
                    if txt == "derive" {
                        saw_derive = true;
                    } else if saw_derive && txt == "Copy" {
                        return true;
                    }
                }
            }
        }
    }
    false
}

pub(crate) fn ty_may_contain_borrow(world: &World, ty: Ty, depth: u8) -> bool {
    if ty.is_none() || depth > MAX_COPY_DEPTH {
        return false;
    }
    match world.tys.kind(ty) {
        K::Ref | K::RefMut => true,
        K::Array | K::ArrayConst | K::Slice => ty_may_contain_borrow(world, world.tys.inner(ty), depth + 1),
        K::Tuple => world.tys.args_of(ty).iter().any(|&a| ty_may_contain_borrow(world, a, depth + 1)),
        K::Closure => {
            let id = world.tys.a(ty) as usize;
            world.closures.get(id).is_some_and(|info| {
                info.captures
                    .iter()
                    .any(|c| c.mode != CaptureMode::ByValue || ty_may_contain_borrow(world, c.ty, depth + 1))
            })
        }
        K::Adt => world
            .tys
            .args_of(ty)
            .iter()
            .any(|&arg| world.tys.kind(arg) == K::Region || ty_may_contain_borrow(world, arg, depth + 1)),
        _ => false,
    }
}

fn ty_is_str_ref_or_opt_str_ref(world: &World, ty: Ty) -> bool {
    if ty.is_none() {
        return false;
    }
    match world.tys.kind(ty) {
        K::Ref => world.tys.kind(world.tys.inner(ty)) == K::Str,
        K::Adt => {
            let name = world.name(world.tys.a(ty));
            if matches!(name, "Option" | "Result") {
                world
                    .tys
                    .args_of(ty)
                    .first()
                    .is_some_and(|&a| !a.is_none() && world.tys.kind(a) == K::Ref && world.tys.kind(world.tys.inner(a)) == K::Str)
            } else {
                false
            }
        }
        _ => false,
    }
}

fn is_known_borrowing_method(name: &str) -> bool {
    matches!(
        name,
        "as_slice"
            | "as_mut_slice"
            | "as_str"
            | "as_mut_str"
            | "as_bytes"
            | "as_bytes_mut"
            | "as_ref"
            | "as_mut"
            | "get"
            | "get_mut"
            | "get_unchecked"
            | "get_unchecked_mut"
            | "first"
            | "first_mut"
            | "last"
            | "last_mut"
            | "split_at"
            | "split_at_mut"
            | "split_at_mut_checked"
            | "split_first"
            | "split_first_mut"
            | "split_last"
            | "split_last_mut"
            | "iter"
            | "iter_mut"
            | "keys"
            | "values"
            | "values_mut"
            | "deref"
            | "deref_mut"
            | "borrow"
            | "borrow_mut"
            | "entry"
            | "strip_prefix"
            | "strip_suffix"
            | "trim"
            | "trim_start"
            | "trim_end"
            | "chunks"
            | "chunks_mut"
            | "rchunks"
            | "rchunks_mut"
            | "chunks_exact"
            | "chunks_exact_mut"
            | "windows"
            | "as_chunks"
            | "as_chunks_mut"
    )
}

#[derive(Clone, Copy)]
struct LoopTarget {
    label: u32,
    continue_bb: u32,
    break_bb: u32,
    result_slot: u32,
    is_block: bool,
    scope_depth: usize,
}

struct CrateFiles<'a> {
    files: &'a [SourceFile],
    def_file: std::collections::BTreeMap<u32, u32>,
}

struct Builder<'a> {
    world: &'a World,
    src: Src<'a>,
    crate_files: Option<&'a CrateFiles<'a>>,
    t: &'a Typeck,
    copy_cache: &'a CopyCache,
    fn_def: u32,
    captured_locals: Vec<u32>,
    scope_locals: Vec<Vec<u32>>,
    blocks: Vec<BasicBlock>,
    cur_bb: u32,
    loans: Vec<Loan>,
    next_slot: u32,
    loops: Vec<LoopTarget>,
    nested_closures: Vec<(u32, u32)>,
}

impl<'a> Builder<'a> {
    fn new(
        world: &'a World,
        src: Src<'a>,
        crate_files: Option<&'a CrateFiles<'a>>,
        t: &'a Typeck,
        copy_cache: &'a CopyCache,
        fn_def: u32,
        captured_locals: Vec<u32>,
    ) -> Self {
        Self {
            world,
            src,
            crate_files,
            t,
            copy_cache,
            fn_def,
            captured_locals,
            scope_locals: Vec::new(),
            blocks: vec![BasicBlock::default()],
            cur_bb: 0,
            loans: Vec::new(),
            next_slot: t.locals.len() as u32,
            loops: Vec::new(),
            nested_closures: Vec::new(),
        }
    }

    #[inline]
    fn is_captured_local(&self, local: u32) -> bool {
        self.captured_locals.contains(&local)
    }

    #[inline]
    fn push_scope(&mut self) {
        self.scope_locals.push(Vec::new());
    }

    #[inline]
    fn record_local(&mut self, local: u32) {
        if self.is_captured_local(local) {
            return;
        }
        if let Some(top) = self.scope_locals.last_mut()
            && !top.contains(&local)
        {
            top.push(local);
        }
    }

    fn emit_storage_dead_slice(&mut self, locals: &[u32], node: u32) {
        for &local in locals.iter().rev() {
            self.push_op(Op::StorageDead { local, node });
        }
    }

    fn pop_scope(&mut self, node: u32) {
        if let Some(locals) = self.scope_locals.pop()
            && !self.is_terminated()
        {
            self.emit_storage_dead_slice(&locals, node);
        }
    }

    fn emit_storage_dead_from(&mut self, depth: usize, node: u32) {
        if self.is_terminated() || depth >= self.scope_locals.len() {
            return;
        }
        let mut to_dead = Vec::new();
        for scope in self.scope_locals[depth..].iter().rev() {
            for &local in scope.iter().rev() {
                to_dead.push(local);
            }
        }
        for local in to_dead {
            self.push_op(Op::StorageDead { local, node });
        }
    }

    fn emit_mut_param_returns(&mut self, _node: u32) {}

    #[inline]
    fn in_typeck(&self, node: u32) -> bool {
        node >= self.t.base && ((node - self.t.base) as usize) < self.t.ty.len()
    }

    #[inline]
    fn ty_of(&self, node: u32) -> Ty {
        if self.in_typeck(node) { self.t.ty(node) } else { Ty::NONE }
    }

    #[inline]
    fn res_of(&self, node: u32) -> Res {
        if self.in_typeck(node) { self.t.res(node) } else { Res::None }
    }

    #[inline]
    fn adj_of(&self, node: u32) -> crate::check::Adj {
        if self.in_typeck(node) {
            self.t.adj(node)
        } else {
            crate::check::Adj::default()
        }
    }

    #[inline]
    fn is_copy(&self, ty: Ty) -> bool {
        self.copy_cache.is_copy(self.world, self.src, ty, self.fn_def, 0)
    }

    #[inline]
    fn new_block(&mut self) -> u32 {
        let id = self.blocks.len() as u32;
        self.blocks.push(BasicBlock::default());
        id
    }

    #[inline]
    fn new_slot(&mut self) -> u32 {
        let id = self.next_slot;
        self.next_slot += 1;
        id
    }

    #[inline]
    fn push_op(&mut self, op: Op) {
        self.blocks[self.cur_bb as usize].ops.push(op);
    }

    #[inline]
    fn terminate(&mut self, term: Term) {
        if matches!(self.blocks[self.cur_bb as usize].term, Term::None) {
            self.blocks[self.cur_bb as usize].term = term;
        }
    }

    #[inline]
    fn is_terminated(&self) -> bool {
        !matches!(self.blocks[self.cur_bb as usize].term, Term::None)
    }

    fn alloc_loan(&mut self, place: Place, mutability: Mutability, mutable: bool, two_phase: bool, from_local_stack: bool) -> u32 {
        let id = self.loans.len() as u32;
        self.loans.push(Loan {
            place,
            mutability,
            mutable,
            two_phase,
            from_local_stack,
        });
        id
    }

    fn activate_loan(&mut self, slot: u32, loan: u32, node: u32) {
        let reservation = self.loans[loan as usize];
        assert!(reservation.two_phase && reservation.mutable && slot != NONE);
        let active = self.loans.len() as u32;
        self.loans.push(Loan {
            two_phase: false,
            ..reservation
        });
        self.push_op(Op::ActivateTwoPhase { slot, loan, active, node });
    }

    fn extract_place(&self, mut expr: u32, extra_derefs: u8) -> Option<PlaceInfo> {
        let mut steps: Vec<(Proj, Ty)> = Vec::new();
        if extra_derefs > 0 {
            let mut ty = self.ty_of(expr);
            for _ in 0..extra_derefs {
                steps.push((Proj::Deref, ty));
                if !ty.is_none() {
                    let k = self.world.tys.kind(ty);
                    if k.is_ref() || k.is_ptr() {
                        ty = self.world.tys.inner(ty);
                    } else {
                        ty = Ty::NONE;
                    }
                }
            }
        }
        let mut deref_tys: Vec<Ty> = Vec::new();
        for &(p, ty) in steps.iter().rev() {
            if matches!(p, Proj::Deref) {
                deref_tys.push(ty);
            }
        }
        let mut projs_rev: Vec<Proj> = steps.iter().rev().map(|&(p, _)| p).collect();
        let root_local = loop {
            match self.src.kind(expr) {
                N::ExprParen => {
                    let ch = self.src.children(expr);
                    if ch.is_empty() {
                        return None;
                    }
                    expr = ch[0];
                }
                N::ExprUnary if self.src.tok(self.src.lo(expr)) == T::Star => {
                    let ch = self.src.children(expr);
                    if ch.is_empty() {
                        return None;
                    }
                    let inner = ch[0];
                    let inner_ty = self.ty_of(inner);
                    projs_rev.push(Proj::Deref);
                    deref_tys.push(inner_ty);
                    expr = inner;
                }
                N::ExprField => {
                    let ch = self.src.children(expr);
                    if ch.is_empty() {
                        return None;
                    }
                    let base = ch[0];
                    if let Res::Field(idx) = self.res_of(expr) {
                        projs_rev.push(Proj::Field(idx));
                    }
                    let d = self.adj_of(base).derefs;
                    if d > 0 {
                        let mut ty = self.ty_of(base);
                        let mut auto_tys = Vec::new();
                        for _ in 0..d {
                            auto_tys.push(ty);
                            if !ty.is_none() {
                                let k = self.world.tys.kind(ty);
                                if k.is_ref() || k.is_ptr() {
                                    ty = self.world.tys.inner(ty);
                                } else {
                                    ty = Ty::NONE;
                                }
                            }
                        }
                        for &aty in auto_tys.iter().rev() {
                            projs_rev.push(Proj::Deref);
                            deref_tys.push(aty);
                        }
                    }
                    expr = base;
                }
                N::ExprIndex => {
                    let ch = self.src.children(expr);
                    if ch.is_empty() {
                        return None;
                    }
                    let base = ch[0];
                    projs_rev.push(Proj::Index);
                    let d = self.adj_of(base).derefs;
                    if d > 0 {
                        let mut ty = self.ty_of(base);
                        let mut auto_tys = Vec::new();
                        for _ in 0..d {
                            auto_tys.push(ty);
                            if !ty.is_none() {
                                let k = self.world.tys.kind(ty);
                                if k.is_ref() || k.is_ptr() {
                                    ty = self.world.tys.inner(ty);
                                } else {
                                    ty = Ty::NONE;
                                }
                            }
                        }
                        for &aty in auto_tys.iter().rev() {
                            projs_rev.push(Proj::Deref);
                            deref_tys.push(aty);
                        }
                    }
                    expr = base;
                }
                N::ExprPath => {
                    if let Res::Local(id) = self.res_of(expr) {
                        break id;
                    }
                    return None;
                }
                _ => return None,
            }
        };

        let mut place = Place::local(root_local);
        for &p in projs_rev.iter().rev() {
            place.push(p);
        }

        let mut saw_ref_mut = false;
        let mut saw_ptr_mut = false;
        let mut mutability = Mutability::Mutable;
        for &dty in &deref_tys {
            if dty.is_none() {
                continue;
            }
            match self.world.tys.kind(dty) {
                K::PtrMut => {
                    saw_ptr_mut = true;
                    break;
                }
                K::Ptr | K::Ref => {
                    mutability = Mutability::ImmutableRef;
                    break;
                }
                K::RefMut => {
                    saw_ref_mut = true;
                }
                _ => {}
            }
        }
        if mutability == Mutability::Mutable && !saw_ref_mut && !saw_ptr_mut {
            let local = &self.t.locals[root_local as usize];
            if !local.mutable {
                mutability = Mutability::ImmutableLocal;
            }
        }

        let mut has_ref_or_ptr_deref = false;
        let mut has_ptr_deref = false;
        let mut first_deref_is_shared_ref = false;
        for &dty in &deref_tys {
            if dty.is_none() {
                continue;
            }
            let k = self.world.tys.kind(dty);
            if k.is_ptr() {
                has_ptr_deref = true;
                has_ref_or_ptr_deref = true;
                break;
            }
            if k.is_ref() {
                has_ref_or_ptr_deref = true;
                if k == K::Ref {
                    first_deref_is_shared_ref = true;
                }
            }
        }
        let from_local_stack = !has_ref_or_ptr_deref && !self.is_captured_local(root_local);
        let outer_ref_local = if has_ref_or_ptr_deref && !has_ptr_deref { root_local } else { NONE };

        Some(PlaceInfo {
            place,
            mutability,
            from_local_stack,
            outer_ref_local,
            derefs_shared_ref: first_deref_is_shared_ref,
        })
    }

    fn temp_deref_mutability(&self, mut expr: u32, extra_derefs: u8) -> Mutability {
        let mut deref_tys: Vec<Ty> = Vec::new();
        if extra_derefs > 0 {
            let mut ty = self.ty_of(expr);
            let mut auto_tys = Vec::new();
            for _ in 0..extra_derefs {
                auto_tys.push(ty);
                if !ty.is_none() {
                    let k = self.world.tys.kind(ty);
                    if k.is_ref() || k.is_ptr() {
                        ty = self.world.tys.inner(ty);
                    } else {
                        ty = Ty::NONE;
                    }
                }
            }
            for &aty in auto_tys.iter().rev() {
                deref_tys.push(aty);
            }
        }
        loop {
            match self.src.kind(expr) {
                N::ExprParen => {
                    let ch = self.src.children(expr);
                    if ch.is_empty() {
                        break;
                    }
                    expr = ch[0];
                }
                N::ExprUnary if self.src.tok(self.src.lo(expr)) == T::Star => {
                    let ch = self.src.children(expr);
                    if ch.is_empty() {
                        break;
                    }
                    deref_tys.push(self.ty_of(ch[0]));
                    expr = ch[0];
                }
                N::ExprField | N::ExprIndex => {
                    let ch = self.src.children(expr);
                    if ch.is_empty() {
                        break;
                    }
                    let base = ch[0];
                    let d = self.adj_of(base).derefs;
                    if d > 0 {
                        let mut ty = self.ty_of(base);
                        let mut auto_tys = Vec::new();
                        for _ in 0..d {
                            auto_tys.push(ty);
                            if !ty.is_none() {
                                let k = self.world.tys.kind(ty);
                                if k.is_ref() || k.is_ptr() {
                                    ty = self.world.tys.inner(ty);
                                } else {
                                    ty = Ty::NONE;
                                }
                            }
                        }
                        for &aty in auto_tys.iter().rev() {
                            deref_tys.push(aty);
                        }
                    }
                    expr = base;
                }
                _ => break,
            }
        }
        for &dty in &deref_tys {
            if dty.is_none() {
                continue;
            }
            match self.world.tys.kind(dty) {
                K::PtrMut => return Mutability::Mutable,
                K::Ptr | K::Ref => return Mutability::ImmutableRef,
                K::RefMut => {}
                _ => {}
            }
        }
        Mutability::Mutable
    }

    fn eval_place_subexprs(&mut self, expr: u32) {
        match self.src.kind(expr) {
            N::ExprParen => {
                if let Some(&inner) = self.src.children(expr).first() {
                    self.eval_place_subexprs(inner);
                }
            }
            N::ExprUnary if self.src.tok(self.src.lo(expr)) == T::Star => {
                if let Some(&inner) = self.src.children(expr).first() {
                    let inner_ty = self.ty_of(inner);
                    if let Some(info) = self.extract_place(inner, 0) {
                        self.eval_place_subexprs(inner);
                        self.push_op(Op::UseSlot(info.place.local));
                        if !inner_ty.is_none() && self.world.tys.kind(inner_ty) == K::RefMut {
                            self.push_op(Op::Read {
                                place: info.place,
                                node: inner,
                            });
                        }
                    } else {
                        let slot = self.lower_expr_value(inner, None);
                        if slot != NONE {
                            self.push_op(Op::UseSlot(slot));
                        }
                    }
                }
            }
            N::ExprField => {
                if let Some(&base) = self.src.children(expr).first() {
                    self.eval_place_subexprs(base);
                    if self.adj_of(base).derefs > 0
                        && let Some(info) = self.extract_place(base, 0)
                    {
                        self.push_op(Op::UseSlot(info.place.local));
                    }
                }
            }
            N::ExprIndex => {
                let ch = self.src.children(expr);
                if let Some(&base) = ch.first() {
                    self.eval_place_subexprs(base);
                    if self.adj_of(base).derefs > 0
                        && let Some(info) = self.extract_place(base, 0)
                    {
                        self.push_op(Op::UseSlot(info.place.local));
                    }
                }
                if let Some(&idx) = ch.get(1) {
                    let s = self.lower_expr_value(idx, None);
                    if s != NONE {
                        self.push_op(Op::UseSlot(s));
                    }
                }
            }
            N::ExprPath => {}
            _ => {
                let s = self.lower_expr_value(expr, None);
                if s != NONE {
                    self.push_op(Op::UseSlot(s));
                }
            }
        }
    }

    fn lower_borrow_place(&mut self, inner: u32, mutable: bool, two_phase: bool, extra_derefs: u8, node: u32) -> u32 {
        if let Some(info) = self.extract_place(inner, extra_derefs) {
            self.eval_place_subexprs(inner);
            if !mutable && info.derefs_shared_ref && info.outer_ref_local != NONE {
                let mut ref_place = Place::local(info.place.local);
                for &p in info.place.slice() {
                    if matches!(p, Proj::Deref) {
                        break;
                    }
                    ref_place.push(p);
                }
                self.push_op(Op::Read { place: ref_place, node });
                let dst = self.new_slot();
                self.push_op(Op::SetOrigin {
                    dst,
                    src: info.outer_ref_local,
                });
                return dst;
            }
            let loan = self.alloc_loan(info.place, info.mutability, mutable, two_phase, info.from_local_stack);
            let dst = self.new_slot();
            if info.outer_ref_local != NONE {
                self.push_op(Op::Reborrow {
                    dst,
                    src: info.outer_ref_local,
                    loan,
                    node,
                });
            } else {
                self.push_op(Op::Borrow { dst, loan, node });
            }
            dst
        } else {
            if mutable {
                let m = self.temp_deref_mutability(inner, extra_derefs);
                if m != Mutability::Mutable {
                    self.push_op(Op::MutateTemp { mutability: m, node });
                }
            }
            let inner_ty = self.ty_of(inner);
            let src_slot = if inner_ty.is_none() {
                NONE
            } else {
                self.lower_expr_inner(inner, inner_ty)
            };
            if src_slot != NONE {
                let dst = self.new_slot();
                self.push_op(Op::SetOrigin { dst, src: src_slot });
                dst
            } else {
                NONE
            }
        }
    }

    fn lower_block(&mut self, block: u32, want_value: bool) -> u32 {
        self.push_scope();
        let stmts = self.src.children(block);
        let mut last_expr_idx = None;
        for (i, &stmt) in stmts.iter().enumerate().rev() {
            let k = self.src.kind(stmt);
            if matches!(k, N::StmtExpr | N::StmtSemi | N::StmtLet) {
                if k == N::StmtExpr {
                    if let Some(expr) = self.first_expr_child(stmt)
                        && self.in_typeck(expr)
                        && !self.ty_of(expr).is_none()
                    {
                        last_expr_idx = Some(i);
                        break;
                    }
                } else {
                    break;
                }
            }
        }
        let mut tail_slot = NONE;
        for (i, &stmt) in stmts.iter().enumerate() {
            match self.src.kind(stmt) {
                N::StmtLet => {
                    if !self.in_typeck(stmt) || self.ty_of(stmt).is_none() {
                        continue;
                    }
                    self.lower_stmt_let(stmt);
                }
                N::StmtSemi => {
                    if let Some(expr) = self.first_expr_child(stmt) {
                        if !self.in_typeck(expr) || self.ty_of(expr).is_none() {
                            continue;
                        }
                        let _ = self.lower_expr_value(expr, None);
                    }
                }
                N::StmtExpr => {
                    if let Some(expr) = self.first_expr_child(stmt) {
                        if !self.in_typeck(expr) || self.ty_of(expr).is_none() {
                            continue;
                        }
                        let is_tail = want_value && Some(i) == last_expr_idx;
                        let slot = self.lower_expr_value(expr, None);
                        if is_tail {
                            tail_slot = slot;
                        }
                    }
                }
                N::StmtEmpty | N::StmtItem | N::StmtMac => {}
                _ => {}
            }
        }
        self.pop_scope(block);
        tail_slot
    }

    fn first_expr_child(&self, node: u32) -> Option<u32> {
        self.src
            .children(node)
            .into_iter()
            .find(|&c| self.src.kind(c).category() == Category::Expr)
    }

    fn lower_stmt_let(&mut self, stmt: u32) {
        let children: Vec<u32> = self
            .src
            .children(stmt)
            .into_iter()
            .filter(|&c| self.src.kind(c) != N::Attr)
            .collect();
        if children.is_empty() {
            return;
        }
        let pat = children[0];
        let mut ref_annotation: Option<bool> = None;
        let mut init = None;
        let mut else_block = None;
        for &child in &children[1..] {
            match self.src.kind(child).category() {
                Category::Ty => {
                    ref_annotation = self.ty_node_ref_mut(child);
                }
                Category::Expr => init = Some(child),
                _ => {
                    if self.src.kind(child) == N::LetElse {
                        else_block = self.src.children(child).into_iter().find(|&c| self.src.kind(c) == N::Block);
                    }
                }
            }
        }
        let Some(init_expr) = init else {
            self.declare_pat_uninit(pat);
            return;
        };
        if let Some(eb) = else_block {
            let scrut = self.lower_scrutinee_for_pat(init_expr, pat);
            let ok_bb = self.new_block();
            let else_bb = self.new_block();
            self.terminate(Term::Branch(ok_bb, else_bb));

            self.cur_bb = else_bb;
            let _ = self.lower_block(eb, false);
            self.terminate(Term::Diverge);

            self.cur_bb = ok_bb;
            self.bind_pat(pat, scrut, init_expr);
        } else if self.src.kind(pat) == N::PatIdent && matches!(self.res_of(pat), Res::Local(_)) {
            let Res::Local(local) = self.res_of(pat) else {
                unreachable!();
            };
            self.record_local(local);
            let loc_info = self.t.locals[local as usize];
            if loc_info.by_ref != 0 {
                let mutable = loc_info.by_ref == 2;
                let slot = self.lower_borrow_place(init_expr, mutable, false, 0, pat);
                if slot != NONE {
                    self.push_op(Op::SetOrigin { dst: local, src: slot });
                } else {
                    self.push_op(Op::ClearOrigin { dst: local });
                }
                self.push_op(Op::Init(local));
            } else {
                let reborrow = if self.expr_is_mut_ref_place(init_expr) {
                    ref_annotation
                } else {
                    None
                };
                let slot = self.lower_expr_value(init_expr, reborrow);
                if slot != NONE {
                    self.push_op(Op::SetOrigin { dst: local, src: slot });
                } else {
                    self.push_op(Op::ClearOrigin { dst: local });
                }
                self.push_op(Op::Init(local));
            }
            for sub in self.src.children(pat) {
                if self.src.kind(sub).category() == Category::Pat {
                    self.init_pat_locals_only(sub, local);
                }
            }
        } else {
            let scrut = self.lower_scrutinee_for_pat(init_expr, pat);
            self.bind_pat(pat, scrut, init_expr);
        }
    }

    fn ty_node_ref_mut(&self, mut node: u32) -> Option<bool> {
        loop {
            match self.src.kind(node) {
                N::TyRef => {
                    let is_mut = (self.src.lo(node)..self.src.hi(node)).any(|tok| self.src.tok(tok) == T::KwMut);
                    return Some(is_mut);
                }
                N::TyParen => {
                    let ch = self.src.children(node);
                    if ch.is_empty() {
                        return None;
                    }
                    node = ch[0];
                }
                _ => return None,
            }
        }
    }

    fn expr_is_mut_ref_place(&self, expr: u32) -> bool {
        let ty = self.ty_of(expr);
        !ty.is_none() && self.world.tys.kind(ty) == K::RefMut && self.extract_place(expr, 0).is_some()
    }

    fn declare_pat_uninit(&mut self, pat: u32) {
        match self.src.kind(pat) {
            N::PatIdent => {
                if let Res::Local(id) = self.res_of(pat) {
                    self.record_local(id);
                    self.push_op(Op::DeclareUninit(id));
                }
                for c in self.src.children(pat) {
                    if self.src.kind(c).category() == Category::Pat {
                        self.declare_pat_uninit(c);
                    }
                }
            }
            N::PatOr => {
                if let Some(&first) = self.src.children(pat).first() {
                    self.declare_pat_uninit(first);
                }
            }
            _ => {
                for c in self.src.children(pat) {
                    let k = self.src.kind(c);
                    if k.category() == Category::Pat || k == N::FieldPat {
                        self.declare_pat_uninit(c);
                    }
                }
            }
        }
    }

    fn init_pat_locals_only(&mut self, pat: u32, origin_slot: u32) {
        match self.src.kind(pat) {
            N::PatIdent => {
                if let Res::Local(id) = self.res_of(pat) {
                    self.record_local(id);
                    if origin_slot != NONE {
                        self.push_op(Op::SetOrigin { dst: id, src: origin_slot });
                    } else {
                        self.push_op(Op::ClearOrigin { dst: id });
                    }
                    self.push_op(Op::Init(id));
                }
                for c in self.src.children(pat) {
                    if self.src.kind(c).category() == Category::Pat {
                        self.init_pat_locals_only(c, origin_slot);
                    }
                }
            }
            N::PatOr => {
                if let Some(&first) = self.src.children(pat).first() {
                    self.init_pat_locals_only(first, origin_slot);
                }
            }
            _ => {
                for c in self.src.children(pat) {
                    let k = self.src.kind(c);
                    if k.category() == Category::Pat || k == N::FieldPat {
                        self.init_pat_locals_only(c, origin_slot);
                    }
                }
            }
        }
    }

    fn lower_scrutinee_for_pat(&mut self, expr: u32, _pat: u32) -> (Option<PlaceInfo>, u32) {
        if let Some(info) = self.extract_place(expr, 0) {
            self.eval_place_subexprs(expr);
            self.push_op(Op::Read {
                place: info.place,
                node: expr,
            });
            let origin = if self.ty_of(expr).is_none() || ty_may_contain_borrow(self.world, self.ty_of(expr), 0) {
                info.place.local
            } else {
                NONE
            };
            (Some(info), origin)
        } else {
            let slot = self.lower_expr_value(expr, None);
            (None, slot)
        }
    }

    fn bind_pat(&mut self, pat: u32, scrut: (Option<PlaceInfo>, u32), node: u32) {
        let (place_opt, origin_slot) = scrut;
        self.bind_pat_rec(pat, place_opt, origin_slot, node);
    }

    fn bind_pat_rec(&mut self, pat: u32, place_opt: Option<PlaceInfo>, origin_slot: u32, node: u32) {
        let kind = self.src.kind(pat);
        let pat_derefs = self.adj_of(pat).derefs;
        let place_opt = if pat_derefs > 0 {
            place_opt.map(|mut info| {
                let mut cur_ty = self.t.locals[info.place.local as usize].ty;
                let mut saw_ref_mut = false;
                let mut saw_ref = false;
                for _ in 0..pat_derefs {
                    info.place.push(Proj::Deref);
                    if !cur_ty.is_none() {
                        match self.world.tys.kind(cur_ty) {
                            K::RefMut => {
                                saw_ref_mut = true;
                                cur_ty = self.world.tys.inner(cur_ty);
                            }
                            K::Ref => {
                                saw_ref = true;
                                cur_ty = self.world.tys.inner(cur_ty);
                            }
                            _ => cur_ty = Ty::NONE,
                        }
                    }
                }
                if saw_ref {
                    info.mutability = Mutability::ImmutableRef;
                    info.derefs_shared_ref = true;
                } else if saw_ref_mut {
                    info.mutability = Mutability::Mutable;
                }
                info.from_local_stack = false;
                if info.outer_ref_local == NONE {
                    info.outer_ref_local = info.place.local;
                }
                info
            })
        } else {
            place_opt
        };
        match kind {
            N::PatIdent => {
                if let Res::Local(id) = self.res_of(pat) {
                    self.record_local(id);
                    let loc = self.t.locals[id as usize];
                    let by_ref = self.t.adj(pat).autoref;
                    if by_ref != 0 {
                        let mutable = by_ref == 2;
                        if let Some(info) = place_opt {
                            if !mutable && info.derefs_shared_ref && info.outer_ref_local != NONE {
                                self.push_op(Op::SetOrigin {
                                    dst: id,
                                    src: info.outer_ref_local,
                                });
                            } else {
                                let loan = self.alloc_loan(info.place, info.mutability, mutable, false, info.from_local_stack);
                                if info.outer_ref_local != NONE {
                                    self.push_op(Op::Reborrow {
                                        dst: id,
                                        src: info.outer_ref_local,
                                        loan,
                                        node: pat,
                                    });
                                } else {
                                    self.push_op(Op::Borrow { dst: id, loan, node: pat });
                                }
                            }
                        } else if origin_slot != NONE {
                            self.push_op(Op::SetOrigin { dst: id, src: origin_slot });
                        } else {
                            self.push_op(Op::ClearOrigin { dst: id });
                        }
                    } else {
                        if let Some(info) = place_opt {
                            if !self.is_copy(loc.ty) {
                                self.push_op(Op::Move { place: info.place, node });
                            } else {
                                self.push_op(Op::Read { place: info.place, node });
                            }
                        }
                        if origin_slot != NONE && ty_may_contain_borrow(self.world, loc.ty, 0) {
                            self.push_op(Op::SetOrigin { dst: id, src: origin_slot });
                        } else {
                            self.push_op(Op::ClearOrigin { dst: id });
                        }
                    }
                    self.push_op(Op::Init(id));
                }
                for sub in self.src.children(pat) {
                    if self.src.kind(sub).category() == Category::Pat {
                        self.bind_pat_rec(sub, place_opt, origin_slot, node);
                    }
                }
            }
            N::PatParen => {
                if let Some(&inner) = self.src.children(pat).first() {
                    self.bind_pat_rec(inner, place_opt, origin_slot, node);
                }
            }
            N::PatRef => {
                if let Some(&inner) = self.src.children(pat).first() {
                    let next_place = place_opt.map(|mut info| {
                        info.place.push(Proj::Deref);
                        info.from_local_stack = false;
                        if info.outer_ref_local == NONE {
                            info.outer_ref_local = info.place.local;
                        }
                        info
                    });
                    self.bind_pat_rec(inner, next_place, origin_slot, node);
                }
            }
            N::PatTuple => {
                let elems = self.src.children(pat);
                let rest = elems.iter().position(|&e| self.src.kind(e) == N::PatRest);
                for (idx, &elem) in elems.iter().enumerate() {
                    if Some(idx) == rest {
                        continue;
                    }
                    let field_place = if rest.is_none() || idx < rest.unwrap() {
                        place_opt.map(|mut info| {
                            info.place.push(Proj::Field(idx as u32));
                            info
                        })
                    } else {
                        place_opt
                    };
                    self.bind_pat_rec(elem, field_place, origin_slot, node);
                }
            }
            N::PatStruct => {
                let children = self.src.children(pat);
                for &child in children.iter().skip(1) {
                    if self.src.kind(child) == N::FieldPat {
                        let fplace = if let Res::Field(fidx) = self.res_of(child) {
                            place_opt.map(|mut info| {
                                info.place.push(Proj::Field(fidx));
                                info
                            })
                        } else {
                            place_opt
                        };
                        if let Some(&inner) = self.src.children(child).first() {
                            self.bind_pat_rec(inner, fplace, origin_slot, node);
                        }
                    }
                }
            }
            N::PatTupleStruct => {
                let children = self.src.children(pat);
                let elems = if children.len() > 1 { &children[1..] } else { &[] };
                let rest = elems.iter().position(|&e| self.src.kind(e) == N::PatRest);
                for (idx, &elem) in elems.iter().enumerate() {
                    if Some(idx) == rest {
                        continue;
                    }
                    let fplace = if rest.is_none() || idx < rest.unwrap() {
                        place_opt.map(|mut info| {
                            info.place.push(Proj::Field(idx as u32));
                            info
                        })
                    } else {
                        place_opt
                    };
                    self.bind_pat_rec(elem, fplace, origin_slot, node);
                }
            }
            N::PatSlice => {
                let elems = self.src.children(pat);
                let has_rest = elems.iter().any(|&e| self.src.kind(e) == N::PatRest);
                for (index, elem) in elems.into_iter().enumerate() {
                    if self.src.kind(elem) == N::PatRest {
                        continue;
                    }
                    let elem_place = place_opt.map(|mut info| {
                        if has_rest {
                            info.place.push(Proj::Index);
                        } else {
                            info.place.push(Proj::SliceElem(index as u32));
                        }
                        info
                    });
                    self.bind_pat_rec(elem, elem_place, origin_slot, node);
                }
            }
            N::PatOr => {
                if let Some(&first) = self.src.children(pat).first() {
                    self.bind_pat_rec(first, place_opt, origin_slot, node);
                }
            }
            N::PatWild | N::PatLit | N::PatRange | N::PatPath | N::PatRest | N::PatMissing => {}
            _ => {}
        }
    }

    fn ref_reborrow_mode(&self, ty: Ty) -> Option<bool> {
        if ty.is_none() {
            return None;
        }
        match self.world.tys.kind(ty) {
            K::Ref => Some(false),
            K::RefMut => Some(true),
            _ => None,
        }
    }

    fn lower_expr_value(&mut self, expr: u32, allow_reborrow: Option<bool>) -> u32 {
        if !self.in_typeck(expr) {
            return NONE;
        }
        let expr_ty = self.ty_of(expr);
        if expr_ty.is_none() {
            return NONE;
        }
        let adj = self.adj_of(expr);
        if adj.autoref != 0 {
            let mutable = adj.autoref == 2;
            return self.lower_borrow_place(expr, mutable, false, adj.derefs, expr);
        }
        if self.world.tys.kind(expr_ty) == K::RefMut
            && (allow_reborrow.is_some() || matches!(adj.coerce, Coerce::MutToConst | Coerce::Unsize | Coerce::UnsizeDyn(_)))
            && let Some(info) = self.extract_place(expr, 0)
        {
            self.eval_place_subexprs(expr);
            let mut reborrow_place = info.place;
            reborrow_place.push(Proj::Deref);
            let mutable = if adj.coerce == Coerce::MutToConst {
                false
            } else {
                allow_reborrow.unwrap_or(true)
            };
            let loan = self.alloc_loan(reborrow_place, Mutability::Mutable, mutable, false, false);
            let dst = self.new_slot();
            self.push_op(Op::Reborrow {
                dst,
                src: info.place.local,
                loan,
                node: expr,
            });
            return dst;
        }

        let slot = self.lower_expr_inner(expr, expr_ty);
        if !expr_ty.is_none() && self.world.tys.kind(expr_ty) == K::Never && !self.is_terminated() {
            self.terminate(Term::Diverge);
            self.cur_bb = self.new_block();
        }
        slot
    }

    fn lower_expr_inner(&mut self, expr: u32, expr_ty: Ty) -> u32 {
        match self.src.kind(expr) {
            N::ExprLit | N::ExprUnderscore => NONE,
            N::ExprParen => {
                let ch = self.src.children(expr);
                if let Some(&inner) = ch.first() {
                    self.lower_expr_value(inner, None)
                } else {
                    NONE
                }
            }
            N::ExprPath => {
                if let Res::Local(id) = self.res_of(expr) {
                    let place = Place::local(id);
                    let adj = self.adj_of(expr);
                    if adj.derefs > 0 || self.is_copy(expr_ty) {
                        self.push_op(Op::Read { place, node: expr });
                    } else {
                        self.push_op(Op::Move { place, node: expr });
                    }
                    self.push_op(Op::UseSlot(id));
                    if adj.derefs == 0 && ty_may_contain_borrow(self.world, expr_ty, 0) {
                        let tmp = self.new_slot();
                        self.push_op(Op::SetOrigin { dst: tmp, src: id });
                        tmp
                    } else {
                        NONE
                    }
                } else {
                    NONE
                }
            }
            N::ExprRef => {
                let ch = self.src.children(expr);
                let Some(&inner) = ch.first() else {
                    return NONE;
                };
                let lo = self.src.lo(expr);
                let raw = self.src.tok(lo + 1) == T::Ident
                    && self.src.text(lo + 1) == "raw"
                    && matches!(self.src.tok(lo + 2), T::KwConst | T::KwMut);
                if raw {
                    let mutable = self.src.tok(lo + 2) == T::KwMut;
                    if let Some(info) = self.extract_place(inner, 0) {
                        self.eval_place_subexprs(inner);
                        if mutable && info.mutability != Mutability::Mutable {
                            self.push_op(Op::MutateTemp {
                                mutability: info.mutability,
                                node: expr,
                            });
                        }
                        self.push_op(Op::Read {
                            place: info.place,
                            node: expr,
                        });
                    } else {
                        let _ = self.lower_expr_value(inner, None);
                    }
                    return NONE;
                }
                let mutable = self.src.tok(lo + 1) == T::KwMut;
                self.lower_borrow_place(inner, mutable, false, 0, expr)
            }
            N::ExprUnary => {
                let ch = self.src.children(expr);
                let Some(&inner) = ch.first() else {
                    return NONE;
                };
                let op = self.src.tok(self.src.lo(expr));
                if op == T::Star {
                    if let Some(info) = self.extract_place(expr, 0) {
                        self.eval_place_subexprs(expr);
                        if self.is_copy(expr_ty) {
                            self.push_op(Op::Read {
                                place: info.place,
                                node: expr,
                            });
                        } else {
                            self.push_op(Op::Move {
                                place: info.place,
                                node: expr,
                            });
                        }
                        if info.outer_ref_local != NONE && ty_may_contain_borrow(self.world, expr_ty, 0) {
                            let tmp = self.new_slot();
                            self.push_op(Op::SetOrigin {
                                dst: tmp,
                                src: info.outer_ref_local,
                            });
                            tmp
                        } else {
                            NONE
                        }
                    } else {
                        let s = self.lower_expr_value(inner, None);
                        if s != NONE {
                            self.push_op(Op::UseSlot(s));
                        }
                        NONE
                    }
                } else {
                    let s = self.lower_expr_value(inner, None);
                    if s != NONE {
                        self.push_op(Op::UseSlot(s));
                    }
                    NONE
                }
            }
            N::ExprField => {
                if let Some(info) = self.extract_place(expr, 0) {
                    self.eval_place_subexprs(expr);
                    if self.is_copy(expr_ty) {
                        self.push_op(Op::Read {
                            place: info.place,
                            node: expr,
                        });
                    } else {
                        self.push_op(Op::Move {
                            place: info.place,
                            node: expr,
                        });
                    }
                    if ty_may_contain_borrow(self.world, expr_ty, 0) {
                        let tmp = self.new_slot();
                        self.push_op(Op::SetOrigin {
                            dst: tmp,
                            src: info.place.local,
                        });
                        tmp
                    } else {
                        NONE
                    }
                } else {
                    let ch = self.src.children(expr);
                    if let Some(&base) = ch.first() {
                        let s = self.lower_expr_value(base, None);
                        if ty_may_contain_borrow(self.world, expr_ty, 0) {
                            return s;
                        }
                    }
                    NONE
                }
            }
            N::ExprIndex => {
                if let Some(info) = self.extract_place(expr, 0) {
                    self.eval_place_subexprs(expr);
                    self.push_op(Op::Read {
                        place: info.place,
                        node: expr,
                    });
                    if ty_may_contain_borrow(self.world, expr_ty, 0) {
                        let tmp = self.new_slot();
                        self.push_op(Op::SetOrigin {
                            dst: tmp,
                            src: info.place.local,
                        });
                        tmp
                    } else {
                        NONE
                    }
                } else {
                    let ch = self.src.children(expr);
                    let mut out = NONE;
                    if let Some(&base) = ch.first() {
                        out = self.lower_expr_value(base, None);
                    }
                    if let Some(&idx) = ch.get(1) {
                        let _ = self.lower_expr_value(idx, None);
                    }
                    if ty_may_contain_borrow(self.world, expr_ty, 0) { out } else { NONE }
                }
            }
            N::ExprBinary => {
                let ch = self.src.children(expr);
                if ch.len() < 2 {
                    return NONE;
                }
                let op = self.binary_op(expr);
                match op.as_str() {
                    "&&" | "||" => {
                        let _ = self.lower_expr_value(ch[0], None);
                        let rhs_bb = self.new_block();
                        let join_bb = self.new_block();
                        self.terminate(Term::Branch(rhs_bb, join_bb));
                        self.cur_bb = rhs_bb;
                        let _ = self.lower_expr_value(ch[1], None);
                        self.terminate(Term::Goto(join_bb));
                        self.cur_bb = join_bb;
                        NONE
                    }
                    "==" | "!=" | "<" | "<=" | ">" | ">=" => {
                        let s0 = self.lower_read_or_borrow(ch[0]);
                        let s1 = self.lower_read_or_borrow(ch[1]);
                        if s0 != NONE {
                            self.push_op(Op::UseSlot(s0));
                        }
                        if s1 != NONE {
                            self.push_op(Op::UseSlot(s1));
                        }
                        NONE
                    }
                    _ => {
                        let s0 = self.lower_expr_value(ch[0], None);
                        let s1 = self.lower_expr_value(ch[1], None);
                        if s0 != NONE {
                            self.push_op(Op::UseSlot(s0));
                        }
                        if s1 != NONE {
                            self.push_op(Op::UseSlot(s1));
                        }
                        NONE
                    }
                }
            }
            N::ExprAssign => {
                let ch = self.src.children(expr);
                if ch.len() < 2 {
                    return NONE;
                }
                let lhs = ch[0];
                let rhs = ch[1];
                let lhs_ty = self.ty_of(lhs);
                let allow_reborrow = self.ref_reborrow_mode(lhs_ty);
                let rhs_slot = self.lower_expr_value(rhs, allow_reborrow);
                self.lower_assign_lhs(lhs, rhs_slot, expr);
                NONE
            }
            N::ExprAssignOp => {
                let ch = self.src.children(expr);
                if ch.len() < 2 {
                    return NONE;
                }
                let lhs = ch[0];
                let rhs = ch[1];
                let rhs_slot = self.lower_expr_value(rhs, None);
                if rhs_slot != NONE {
                    self.push_op(Op::UseSlot(rhs_slot));
                }
                if let Some(info) = self.extract_place(lhs, 0) {
                    self.eval_place_subexprs(lhs);
                    self.push_op(Op::Mutate {
                        place: info.place,
                        mutability: info.mutability,
                        node: expr,
                    });
                } else {
                    let m = self.temp_deref_mutability(lhs, 0);
                    self.eval_place_subexprs(lhs);
                    if m != Mutability::Mutable {
                        self.push_op(Op::MutateTemp { mutability: m, node: expr });
                    }
                }
                NONE
            }
            N::ExprCast => {
                let ch = self.src.children(expr);
                if let Some(&inner) = ch.first() {
                    let s = self.lower_expr_value(inner, None);
                    if s != NONE {
                        self.push_op(Op::UseSlot(s));
                    }
                }
                NONE
            }
            N::ExprTuple => {
                let elems = self.src.children(expr);
                let mut out_slot = NONE;
                for &el in &elems {
                    let s = self.lower_expr_value(el, None);
                    if s != NONE {
                        if out_slot == NONE {
                            out_slot = self.new_slot();
                            self.push_op(Op::SetOrigin { dst: out_slot, src: s });
                        } else {
                            self.push_op(Op::MergeOrigin { dst: out_slot, src: s });
                        }
                    }
                }
                out_slot
            }
            N::ExprArray => {
                if self.t.batch_arrays.contains_key(&expr) {
                    return NONE;
                }
                let elems = self.src.children(expr);
                let mut out_slot = NONE;
                for &el in &elems {
                    let s = self.lower_expr_value(el, None);
                    if s != NONE {
                        if out_slot == NONE {
                            out_slot = self.new_slot();
                            self.push_op(Op::SetOrigin { dst: out_slot, src: s });
                        } else {
                            self.push_op(Op::MergeOrigin { dst: out_slot, src: s });
                        }
                    }
                }
                out_slot
            }
            N::ExprRepeat => {
                let ch = self.src.children(expr);
                if let Some(&elem) = ch.first() {
                    self.lower_expr_value(elem, None)
                } else {
                    NONE
                }
            }
            N::ExprStruct => {
                let ch = self.src.children(expr);
                let ctor_def = match self.res_of(expr) {
                    Res::Def(d) => Some(d),
                    _ => None,
                };
                let mut seen_fields: u64 = 0;
                let mut out_slot = NONE;
                for &child in ch.iter().skip(1) {
                    match self.src.kind(child) {
                        N::FieldInit => {
                            let fidx = match self.res_of(child) {
                                Res::Field(i) => {
                                    if i < 64 {
                                        seen_fields |= 1u64 << i;
                                    }
                                    Some(i)
                                }
                                _ => None,
                            };
                            let allow_reborrow = ctor_def
                                .zip(fidx)
                                .and_then(|(d, i)| self.world.def_fields[d as usize].get(i as usize))
                                .and_then(|f| self.ref_reborrow_mode(f.ty));
                            let parts = self.src.children(child);
                            if let Some(&val) = parts.last() {
                                let s = self.lower_expr_value(val, allow_reborrow);
                                if s != NONE {
                                    if out_slot == NONE {
                                        out_slot = self.new_slot();
                                        self.push_op(Op::SetOrigin { dst: out_slot, src: s });
                                    } else {
                                        self.push_op(Op::MergeOrigin { dst: out_slot, src: s });
                                    }
                                }
                            }
                        }
                        N::StructBase => {
                            if let Some(&base) = self.src.children(child).first() {
                                if let Some(info) = self.extract_place(base, 0)
                                    && let Some(d) = ctor_def
                                    && !self.world.def_fields[d as usize].is_empty()
                                {
                                    self.eval_place_subexprs(base);
                                    let fields = &self.world.def_fields[d as usize];
                                    let base_ty = self.ty_of(base);
                                    let ty_args = if !base_ty.is_none() && self.world.tys.kind(base_ty) == K::Adt {
                                        self.world.tys.args_of(base_ty)
                                    } else {
                                        &[]
                                    };
                                    for (i, f) in fields.iter().enumerate() {
                                        if i < 64 && (seen_fields & (1u64 << i)) != 0 {
                                            continue;
                                        }
                                        let mut fplace = info.place;
                                        fplace.push(Proj::Field(i as u32));
                                        let fty = if self.world.tys.kind(f.ty) == K::Param {
                                            let idx = self.world.tys.a(f.ty) as usize;
                                            ty_args.get(idx).copied().unwrap_or(f.ty)
                                        } else {
                                            f.ty
                                        };
                                        if self.is_copy(fty) {
                                            self.push_op(Op::Read { place: fplace, node: base });
                                        } else {
                                            self.push_op(Op::Move { place: fplace, node: base });
                                        }
                                    }
                                    if ty_may_contain_borrow(self.world, expr_ty, 0) {
                                        if out_slot == NONE {
                                            out_slot = self.new_slot();
                                            self.push_op(Op::SetOrigin {
                                                dst: out_slot,
                                                src: info.place.local,
                                            });
                                        } else {
                                            self.push_op(Op::MergeOrigin {
                                                dst: out_slot,
                                                src: info.place.local,
                                            });
                                        }
                                    }
                                } else {
                                    let s = self.lower_expr_value(base, None);
                                    if s != NONE {
                                        if out_slot == NONE {
                                            out_slot = self.new_slot();
                                            self.push_op(Op::SetOrigin { dst: out_slot, src: s });
                                        } else {
                                            self.push_op(Op::MergeOrigin { dst: out_slot, src: s });
                                        }
                                    }
                                }
                            }
                        }
                        _ => {}
                    }
                }
                out_slot
            }
            N::ExprRange => {
                for child in self.src.children(expr) {
                    let s = self.lower_expr_value(child, None);
                    if s != NONE {
                        self.push_op(Op::UseSlot(s));
                    }
                }
                NONE
            }
            N::ExprAwait => {
                let ch = self.src.children(expr);
                if let Some(&inner) = ch.first() {
                    let s = self.lower_expr_value(inner, None);
                    if s != NONE {
                        self.push_op(Op::UseSlot(s));
                    }
                }
                NONE
            }
            N::ExprTry => {
                let ch = self.src.children(expr);
                let Some(&inner) = ch.first() else {
                    return NONE;
                };
                let inner_ty = self.ty_of(inner);
                let s = self.lower_expr_value(inner, None);
                let ok_bb = self.new_block();
                let err_bb = self.new_block();
                self.terminate(Term::Branch(ok_bb, err_bb));

                let err_carries_borrow = if !inner_ty.is_none() && self.world.tys.kind(inner_ty) == K::Adt {
                    let name = self.world.name(self.world.tys.a(inner_ty));
                    let args = self.world.tys.args_of(inner_ty);
                    if name == "Option" {
                        false
                    } else if name == "Result" && args.len() >= 2 {
                        ty_may_contain_borrow(self.world, args[1], 0)
                    } else {
                        ty_may_contain_borrow(self.world, self.t.ret, 0)
                    }
                } else {
                    ty_may_contain_borrow(self.world, self.t.ret, 0)
                };

                self.cur_bb = err_bb;
                if s != NONE && err_carries_borrow && ty_may_contain_borrow(self.world, self.t.ret, 0) {
                    self.push_op(Op::ReturnVal { slot: s, node: expr });
                }
                self.emit_mut_param_returns(expr);
                self.terminate(Term::Return);

                self.cur_bb = ok_bb;
                if ty_may_contain_borrow(self.world, expr_ty, 0) { s } else { NONE }
            }
            N::ExprBlock | N::ExprConstBlock => {
                let ch = self.src.children(expr);
                let (label, rest) = self.split_label(&ch);
                let Some(&last) = rest.last() else {
                    return NONE;
                };
                let block = if self.src.kind(last) == N::ExprBlock {
                    *self.src.children(last).last().unwrap_or(&last)
                } else {
                    last
                };
                if label != NONE {
                    let break_bb = self.new_block();
                    let result_slot = if ty_may_contain_borrow(self.world, expr_ty, 0) {
                        let s = self.new_slot();
                        self.push_op(Op::ClearOrigin { dst: s });
                        s
                    } else {
                        NONE
                    };
                    self.loops.push(LoopTarget {
                        label,
                        continue_bb: NONE,
                        break_bb,
                        result_slot,
                        is_block: true,
                        scope_depth: self.scope_locals.len(),
                    });
                    let tail = self.lower_block(block, true);
                    self.loops.pop();
                    if result_slot != NONE && tail != NONE {
                        self.push_op(Op::MergeOrigin {
                            dst: result_slot,
                            src: tail,
                        });
                    }
                    self.terminate(Term::Goto(break_bb));
                    self.cur_bb = break_bb;
                    result_slot
                } else {
                    self.lower_block(block, true)
                }
            }
            N::ExprIf => self.lower_if(expr, expr_ty),
            N::ExprMatch => self.lower_match(expr, expr_ty),
            N::ExprWhile => self.lower_while(expr),
            N::ExprLoop => self.lower_loop(expr, expr_ty),
            N::ExprFor => self.lower_for(expr),
            N::ExprBreak => {
                let ch = self.src.children(expr);
                let (label, rest) = self.split_label(&ch);
                let val_slot = if let Some(&val) = rest.first() {
                    self.lower_expr_value(val, None)
                } else {
                    NONE
                };
                if let Some(target) = self.find_loop(label) {
                    if target.result_slot != NONE && val_slot != NONE {
                        self.push_op(Op::MergeOrigin {
                            dst: target.result_slot,
                            src: val_slot,
                        });
                    }
                    self.emit_storage_dead_from(target.scope_depth, expr);
                    self.terminate(Term::Goto(target.break_bb));
                } else {
                    self.terminate(Term::Diverge);
                }
                self.cur_bb = self.new_block();
                NONE
            }
            N::ExprContinue => {
                let ch = self.src.children(expr);
                let (label, _) = self.split_label(&ch);
                if let Some(target) = self.find_loop(label)
                    && target.continue_bb != NONE
                {
                    self.emit_storage_dead_from(target.scope_depth, expr);
                    self.terminate(Term::Goto(target.continue_bb));
                } else {
                    self.terminate(Term::Diverge);
                }
                self.cur_bb = self.new_block();
                NONE
            }
            N::ExprReturn => {
                let ch = self.src.children(expr);
                if let Some(&val) = ch.first() {
                    let s = self.lower_expr_value(val, self.ref_reborrow_mode(self.t.ret));
                    if s != NONE {
                        self.push_op(Op::ReturnVal { slot: s, node: expr });
                    }
                }
                self.emit_mut_param_returns(expr);
                self.terminate(Term::Return);
                self.cur_bb = self.new_block();
                NONE
            }
            N::ExprCall => self.lower_call(expr, expr_ty),
            N::ExprMethod => self.lower_method(expr, expr_ty),
            N::ExprClosure | N::ExprAsync => self.lower_closure(expr, expr_ty),
            _ => NONE,
        }
    }

    fn lower_read_or_borrow(&mut self, expr: u32) -> u32 {
        if let Some(info) = self.extract_place(expr, 0) {
            self.eval_place_subexprs(expr);
            self.push_op(Op::Read {
                place: info.place,
                node: expr,
            });
            NONE
        } else {
            self.lower_expr_value(expr, None)
        }
    }

    fn lower_assign_lhs(&mut self, lhs: u32, rhs_slot: u32, node: u32) {
        match self.src.kind(lhs) {
            N::ExprUnderscore => {
                if rhs_slot != NONE {
                    self.push_op(Op::UseSlot(rhs_slot));
                }
            }
            N::ExprTuple => {
                for el in self.src.children(lhs) {
                    self.lower_assign_lhs(el, rhs_slot, node);
                }
            }
            _ => {
                if let Some(info) = self.extract_place(lhs, 0) {
                    self.eval_place_subexprs(lhs);
                    self.push_op(Op::Assign {
                        place: info.place,
                        mutability: info.mutability,
                        rhs_slot,
                        node,
                    });
                } else {
                    let m = self.temp_deref_mutability(lhs, 0);
                    self.eval_place_subexprs(lhs);
                    if m != Mutability::Mutable {
                        self.push_op(Op::MutateTemp { mutability: m, node });
                    }
                    if rhs_slot != NONE {
                        self.push_op(Op::UseSlot(rhs_slot));
                    }
                }
            }
        }
    }

    fn lower_cond(&mut self, cond: u32, then_bb: u32, else_bb: u32) {
        if self.src.kind(cond) == N::ExprLet {
            let ch = self.src.children(cond);
            if ch.len() >= 2 {
                let (pat, init) = (ch[0], ch[1]);
                let scrut = self.lower_scrutinee_for_pat(init, pat);
                let match_bb = self.new_block();
                self.terminate(Term::Branch(match_bb, else_bb));
                self.cur_bb = match_bb;
                self.bind_pat(pat, scrut, init);
                self.terminate(Term::Goto(then_bb));
                return;
            }
        }
        if self.src.kind(cond) == N::ExprBinary && self.binary_op(cond) == "&&" && self.contains_let(cond) {
            let ch = self.src.children(cond);
            if ch.len() >= 2 {
                let mid_bb = self.new_block();
                self.lower_cond(ch[0], mid_bb, else_bb);
                self.cur_bb = mid_bb;
                self.lower_cond(ch[1], then_bb, else_bb);
                return;
            }
        }
        let s = self.lower_expr_value(cond, None);
        if s != NONE {
            self.push_op(Op::UseSlot(s));
        }
        self.terminate(Term::Branch(then_bb, else_bb));
    }

    fn contains_let(&self, cond: u32) -> bool {
        match self.src.kind(cond) {
            N::ExprLet => true,
            N::ExprBinary if self.binary_op(cond) == "&&" => self.src.children(cond).iter().any(|&c| self.contains_let(c)),
            _ => false,
        }
    }

    fn lower_if(&mut self, expr: u32, expr_ty: Ty) -> u32 {
        let ch: Vec<u32> = self
            .src
            .children(expr)
            .into_iter()
            .filter(|&c| self.src.kind(c) != N::Attr)
            .collect();
        if ch.len() < 2 {
            return NONE;
        }
        let cond = ch[0];
        let then_node = ch[1];
        let else_node = ch.get(2).copied();

        let then_bb = self.new_block();
        let else_bb = self.new_block();
        let join_bb = self.new_block();
        let out_slot = if ty_may_contain_borrow(self.world, expr_ty, 0) {
            let s = self.new_slot();
            self.push_op(Op::ClearOrigin { dst: s });
            s
        } else {
            NONE
        };

        self.push_scope();
        self.lower_cond(cond, then_bb, else_bb);

        self.cur_bb = then_bb;
        let then_slot = self.lower_block(then_node, out_slot != NONE);
        if out_slot != NONE && then_slot != NONE {
            self.push_op(Op::MergeOrigin {
                dst: out_slot,
                src: then_slot,
            });
        }
        self.pop_scope(then_node);
        self.terminate(Term::Goto(join_bb));

        self.cur_bb = else_bb;
        if let Some(en) = else_node {
            let else_slot = if self.src.kind(en) == N::Block {
                self.lower_block(en, out_slot != NONE)
            } else {
                self.lower_expr_value(en, None)
            };
            if out_slot != NONE && else_slot != NONE {
                self.push_op(Op::MergeOrigin {
                    dst: out_slot,
                    src: else_slot,
                });
            }
        }
        self.terminate(Term::Goto(join_bb));

        self.cur_bb = join_bb;
        out_slot
    }

    fn lower_match(&mut self, expr: u32, expr_ty: Ty) -> u32 {
        let ch = self.src.children(expr);
        if ch.is_empty() {
            return NONE;
        }
        let scrut_expr = ch[0];
        let scrut = self.lower_scrutinee_for_pat(scrut_expr, expr);
        let arms: Vec<u32> = ch[1..].iter().copied().filter(|&arm| self.src.kind(arm) == N::Arm).collect();
        if arms.is_empty() {
            self.terminate(Term::Diverge);
            self.cur_bb = self.new_block();
            return NONE;
        }
        let out_slot = if ty_may_contain_borrow(self.world, expr_ty, 0) {
            let s = self.new_slot();
            self.push_op(Op::ClearOrigin { dst: s });
            s
        } else {
            NONE
        };
        let join_bb = self.new_block();
        let mut arm_bbs = Vec::with_capacity(arms.len());
        for _ in &arms {
            arm_bbs.push(self.new_block());
        }
        self.terminate(Term::Switch(arm_bbs.clone()));

        for (i, &arm) in arms.iter().enumerate() {
            self.cur_bb = arm_bbs[i];
            let parts: Vec<u32> = self
                .src
                .children(arm)
                .into_iter()
                .filter(|&c| self.src.kind(c) != N::Attr)
                .collect();
            if parts.len() < 2 {
                self.terminate(Term::Goto(join_bb));
                continue;
            }
            let pat = parts[0];
            let mut body = parts[1];
            let mut guard_expr = None;
            if self.src.kind(body) == N::Guard {
                guard_expr = self.src.children(body).first().copied();
                if let Some(&b) = parts.get(2) {
                    body = b;
                }
            }
            if !self.in_typeck(body) || self.ty_of(body).is_none() {
                self.terminate(Term::Diverge);
                continue;
            }
            self.push_scope();
            self.bind_pat(pat, scrut, scrut_expr);
            if let Some(g) = guard_expr {
                let gs = self.lower_expr_value(g, None);
                if gs != NONE {
                    self.push_op(Op::UseSlot(gs));
                }
            }
            let body_slot = self.lower_expr_value(body, None);
            if out_slot != NONE && body_slot != NONE {
                self.push_op(Op::MergeOrigin {
                    dst: out_slot,
                    src: body_slot,
                });
            }
            self.pop_scope(arm);
            self.terminate(Term::Goto(join_bb));
        }

        self.cur_bb = join_bb;
        out_slot
    }

    fn lower_while(&mut self, expr: u32) -> u32 {
        let ch = self.src.children(expr);
        let (label, rest) = self.split_label(&ch);
        if rest.len() < 2 {
            return NONE;
        }
        let cond = rest[0];
        let body = rest[1];
        let header_bb = self.new_block();
        let body_bb = self.new_block();
        let exit_bb = self.new_block();

        self.terminate(Term::Goto(header_bb));
        self.cur_bb = header_bb;
        self.push_scope();
        let loop_scope_depth = self.scope_locals.len() - 1;
        self.lower_cond(cond, body_bb, exit_bb);

        self.loops.push(LoopTarget {
            label,
            continue_bb: header_bb,
            break_bb: exit_bb,
            result_slot: NONE,
            is_block: false,
            scope_depth: loop_scope_depth,
        });
        self.cur_bb = body_bb;
        let _ = self.lower_block(body, false);
        self.pop_scope(body);
        self.loops.pop();
        self.terminate(Term::Goto(header_bb));

        self.cur_bb = exit_bb;
        NONE
    }

    fn lower_loop(&mut self, expr: u32, expr_ty: Ty) -> u32 {
        let ch = self.src.children(expr);
        let (label, rest) = self.split_label(&ch);
        let Some(&body) = rest.first() else {
            return NONE;
        };
        let body_bb = self.new_block();
        let exit_bb = self.new_block();
        let result_slot = if ty_may_contain_borrow(self.world, expr_ty, 0) {
            let s = self.new_slot();
            self.push_op(Op::ClearOrigin { dst: s });
            s
        } else {
            NONE
        };

        self.terminate(Term::Goto(body_bb));
        self.loops.push(LoopTarget {
            label,
            continue_bb: body_bb,
            break_bb: exit_bb,
            result_slot,
            is_block: false,
            scope_depth: self.scope_locals.len(),
        });
        self.cur_bb = body_bb;
        let _ = self.lower_block(body, false);
        self.loops.pop();
        self.terminate(Term::Goto(body_bb));

        self.cur_bb = exit_bb;
        result_slot
    }

    fn lower_for(&mut self, expr: u32) -> u32 {
        let ch = self.src.children(expr);
        let (label, rest) = self.split_label(&ch);
        if rest.len() < 3 {
            return NONE;
        }
        let (pat, iter_expr, body) = (rest[0], rest[1], rest[2]);
        let iter_slot = if let Some(chain) = self.t.iter_chains.get(&expr) {
            self.lower_iter_chain(chain)
        } else {
            self.lower_expr_value(iter_expr, None)
        };

        let header_bb = self.new_block();
        let body_bb = self.new_block();
        let exit_bb = self.new_block();

        self.terminate(Term::Goto(header_bb));
        self.cur_bb = header_bb;
        if iter_slot != NONE {
            self.push_op(Op::UseSlot(iter_slot));
        }
        self.terminate(Term::Branch(body_bb, exit_bb));

        let loop_scope_depth = self.scope_locals.len();
        self.loops.push(LoopTarget {
            label,
            continue_bb: header_bb,
            break_bb: exit_bb,
            result_slot: NONE,
            is_block: false,
            scope_depth: loop_scope_depth,
        });
        self.cur_bb = body_bb;
        self.push_scope();
        self.init_pat_locals_only(pat, iter_slot);
        let _ = self.lower_block(body, false);
        self.pop_scope(body);
        self.loops.pop();
        self.terminate(Term::Goto(header_bb));

        self.cur_bb = exit_bb;
        NONE
    }

    fn lower_iter_chain(&mut self, chain: &crate::check::IterChain) -> u32 {
        let mut out_slot = self.lower_expr_value(chain.base, None);
        for stage in &chain.stages {
            let s = match *stage {
                IterStage::Filter(c)
                | IterStage::Map(c, _)
                | IterStage::FilterMap(c, _, _)
                | IterStage::TakeWhile(c)
                | IterStage::SkipWhile(c)
                | IterStage::Inspect(c)
                | IterStage::Take(c)
                | IterStage::Skip(c) => self.lower_expr_value(c, None),
                IterStage::Enumerate | IterStage::Copied(_) | IterStage::Cloned(_, _) => NONE,
            };
            if s != NONE {
                if out_slot == NONE {
                    out_slot = self.new_slot();
                    self.push_op(Op::SetOrigin { dst: out_slot, src: s });
                } else {
                    self.push_op(Op::MergeOrigin { dst: out_slot, src: s });
                }
            }
        }
        out_slot
    }

    fn lower_call(&mut self, expr: u32, expr_ty: Ty) -> u32 {
        let ch = self.src.children(expr);
        if ch.is_empty() {
            return NONE;
        }
        let callee = ch[0];
        let args = &ch[1..];
        let res = self.res_of(expr);
        match res {
            Res::Mac(tag) => {
                return self.lower_mac_call(tag, args);
            }
            Res::Closure(cid) => {
                let ckind = self.world.closures.get(cid as usize).map(|c| c.kind).unwrap_or(ClosureKind::Fn);
                if let Some(info) = self.extract_place(callee, 0) {
                    self.eval_place_subexprs(callee);
                    match ckind {
                        ClosureKind::FnOnce | ClosureKind::Async => self.push_op(Op::Move {
                            place: info.place,
                            node: callee,
                        }),
                        ClosureKind::FnMut => {
                            let loan = self.alloc_loan(info.place, info.mutability, true, false, false);
                            let tmp = self.new_slot();
                            self.push_op(Op::Borrow {
                                dst: tmp,
                                loan,
                                node: callee,
                            });
                            self.push_op(Op::UseSlot(tmp));
                        }
                        ClosureKind::Fn => {
                            self.push_op(Op::Read {
                                place: info.place,
                                node: callee,
                            });
                            self.push_op(Op::UseSlot(info.place.local));
                        }
                    }
                } else {
                    let s = self.lower_expr_value(callee, None);
                    if s != NONE {
                        self.push_op(Op::UseSlot(s));
                    }
                }
            }
            Res::FnTraitCall => {
                if let Some(info) = self.extract_place(callee, 0) {
                    self.eval_place_subexprs(callee);
                    let callee_ty = self.ty_of(callee);
                    let fn_once_only = self.is_fn_once_only_param(callee_ty);
                    if fn_once_only && !self.is_copy(callee_ty) {
                        self.push_op(Op::Move {
                            place: info.place,
                            node: callee,
                        });
                    } else {
                        self.push_op(Op::Read {
                            place: info.place,
                            node: callee,
                        });
                        self.push_op(Op::UseSlot(info.place.local));
                    }
                } else {
                    let s = self.lower_expr_value(callee, None);
                    if s != NONE {
                        self.push_op(Op::UseSlot(s));
                    }
                }
            }
            Res::FnPtr => {
                let s = self.lower_expr_value(callee, None);
                if s != NONE {
                    self.push_op(Op::UseSlot(s));
                }
            }
            _ => {
                if self.src.kind(callee) != N::ExprPath {
                    let s = self.lower_expr_value(callee, None);
                    if s != NONE {
                        self.push_op(Op::UseSlot(s));
                    }
                }
            }
        }

        let raw_params: &[Ty] = match res {
            Res::Def(d) => {
                let sig = self.world.def_ty[d as usize];
                if !sig.is_none() && self.world.tys.kind(sig) == K::FnPtr {
                    let all = self.world.tys.args_of(sig);
                    if all.len() > 1 { &all[..all.len() - 1] } else { &[] }
                } else {
                    &[]
                }
            }
            Res::FnPtr => {
                let mut cty = self.ty_of(callee);
                while !cty.is_none() && self.world.tys.kind(cty).is_ref() {
                    cty = self.world.tys.inner(cty);
                }
                if !cty.is_none() && self.world.tys.kind(cty) == K::FnPtr {
                    let all = self.world.tys.args_of(cty);
                    if all.len() > 1 { &all[..all.len() - 1] } else { &[] }
                } else {
                    &[]
                }
            }
            Res::Closure(cid) => self.world.closures.get(cid as usize).map(|c| c.params.as_slice()).unwrap_or(&[]),
            _ => &[],
        };

        let mut arg_slots: Vec<(usize, u32)> = Vec::with_capacity(args.len());
        let mut two_phase_loans = Vec::new();
        for (i, &arg) in args.iter().enumerate() {
            let allow_reborrow = if matches!(res, Res::FnTraitCall) {
                let arg_ty = self.ty_of(arg);
                if !arg_ty.is_none() && self.world.tys.kind(arg_ty) == K::RefMut {
                    Some(self.adj_of(arg).coerce != Coerce::MutToConst)
                } else {
                    None
                }
            } else {
                raw_params.get(i).and_then(|&pty| self.ref_reborrow_mode(pty))
            };
            let s = if allow_reborrow == Some(true)
                && self.in_typeck(arg)
                && self.adj_of(arg).autoref == 0
                && self.adj_of(arg).coerce != Coerce::MutToConst
                && !self.ty_of(arg).is_none()
                && self.world.tys.kind(self.ty_of(arg)) == K::RefMut
                && let Some(info) = self.extract_place(arg, 0)
            {
                self.eval_place_subexprs(arg);
                let mut reborrow_place = info.place;
                reborrow_place.push(Proj::Deref);
                let loan = self.alloc_loan(reborrow_place, Mutability::Mutable, true, true, false);
                let dst = self.new_slot();
                two_phase_loans.push((dst, loan));
                self.push_op(Op::Reborrow {
                    dst,
                    src: info.place.local,
                    loan,
                    node: arg,
                });
                dst
            } else {
                self.lower_expr_value(arg, allow_reborrow)
            };
            if s != NONE {
                arg_slots.push((i, s));
            }
        }
        for (slot, loan) in two_phase_loans {
            self.activate_loan(slot, loan, expr);
        }
        for &(_, s) in &arg_slots {
            self.push_op(Op::UseSlot(s));
        }

        let is_mem_swap = matches!(res, Res::Def(d) if matches!(self.world.name(d), "replace" | "take"));
        if !is_mem_swap && ty_may_contain_borrow(self.world, expr_ty, 0) && !arg_slots.is_empty() {
            let is_ctor = matches!(res, Res::Def(d) if matches!(self.world.kind(d), DefKind::Struct | DefKind::Variant));
            let is_static_str = ty_is_str_ref_or_opt_str_ref(self.world, expr_ty);
            let def_opt = match res {
                Res::Def(d) => Some(d),
                _ => None,
            };
            let ret_lifetimes = def_opt.and_then(|d| self.fn_def_ret_lifetimes(d));
            let out = self.new_slot();
            self.push_op(Op::ClearOrigin { dst: out });
            for &(arg_idx, s) in &arg_slots {
                if is_ctor {
                    self.push_op(Op::MergeOrigin { dst: out, src: s });
                } else if !is_static_str {
                    let arg_ty = self.ty_of(args[arg_idx]);
                    let arg_is_closure = !arg_ty.is_none() && self.world.tys.kind(arg_ty) == K::Closure;
                    if arg_is_closure && self.world.tys.kind(expr_ty) != K::Closure {
                        continue;
                    }
                    if let Some((ref rls, ref param_ls)) = ret_lifetimes
                        && !rls.is_empty()
                    {
                        if rls.iter().all(|l| l == "'static") {
                            continue;
                        }
                        if let Some(pls) = param_ls.get(arg_idx)
                            && !pls.iter().any(|pl| rls.iter().any(|rl| rl == pl))
                        {
                            continue;
                        }
                    }
                    self.push_op(Op::MergeNonLocalOrigin { dst: out, src: s });
                }
            }
            out
        } else {
            NONE
        }
    }

    fn lower_mac_call(&mut self, tag: u8, args: &[u32]) -> u32 {
        match tag {
            0 | 1 | 2 | 3 | 4 | 10 => {
                let mut slots = Vec::new();
                for &arg in args {
                    let s = self.lower_read_or_borrow(arg);
                    if s != NONE {
                        slots.push(s);
                    }
                }
                for s in slots {
                    self.push_op(Op::UseSlot(s));
                }
                if tag == 0 || tag == 1 {
                    self.terminate(Term::Diverge);
                    self.cur_bb = self.new_block();
                }
                NONE
            }
            5 | 11 => {
                let mut slots = Vec::new();
                if let Some(&dst) = args.first() {
                    let dst_ty = self.ty_of(dst);
                    let s = if !dst_ty.is_none() && self.world.tys.kind(dst_ty) == K::RefMut {
                        self.lower_expr_value(dst, Some(true))
                    } else {
                        self.lower_borrow_place(dst, true, false, 0, dst)
                    };
                    if s != NONE {
                        slots.push(s);
                    }
                }
                for &arg in args.iter().skip(1) {
                    let s = self.lower_read_or_borrow(arg);
                    if s != NONE {
                        slots.push(s);
                    }
                }
                for s in slots {
                    self.push_op(Op::UseSlot(s));
                }
                NONE
            }
            6 => {
                for &arg in args {
                    let s = self.lower_expr_value(arg, None);
                    if s != NONE {
                        self.push_op(Op::UseSlot(s));
                    }
                }
                NONE
            }
            12 => {
                for &arg in args {
                    let _ = self.lower_expr_value(arg, None);
                }
                NONE
            }
            _ => {
                for &arg in args {
                    let _ = self.lower_read_or_borrow(arg);
                }
                NONE
            }
        }
    }

    fn lower_method(&mut self, expr: u32, expr_ty: Ty) -> u32 {
        let ch = self.src.children(expr);
        if ch.is_empty() {
            return NONE;
        }
        let receiver = ch[0];
        let args: Vec<u32> = ch[1..].iter().copied().filter(|&c| self.src.kind(c) != N::GenericArgs).collect();

        if let Some(chain) = self.t.iter_chains.get(&expr) {
            let chain_slot = self.lower_iter_chain(chain);
            let mut arg_slots = Vec::new();
            for &arg in &args {
                let s = self.lower_expr_value(arg, None);
                if s != NONE {
                    arg_slots.push(s);
                }
            }
            if chain_slot != NONE {
                self.push_op(Op::UseSlot(chain_slot));
            }
            for &s in &arg_slots {
                self.push_op(Op::UseSlot(s));
            }
            if ty_may_contain_borrow(self.world, expr_ty, 0) && chain_slot != NONE {
                let out = self.new_slot();
                self.push_op(Op::ClearOrigin { dst: out });
                self.push_op(Op::MergeNonLocalOrigin { dst: out, src: chain_slot });
                return out;
            }
            return NONE;
        }

        let res = self.res_of(expr);
        let method_name = self.method_name(expr, receiver);
        let recv_adj = self.adj_of(receiver);
        let recv_ty = self.ty_of(receiver);

        let raw_params: &[Ty] = match res {
            Res::Def(d) => {
                let sig = self.world.def_ty[d as usize];
                if !sig.is_none() && self.world.tys.kind(sig) == K::FnPtr {
                    let all = self.world.tys.args_of(sig);
                    if all.len() > 1 { &all[..all.len() - 1] } else { &[] }
                } else {
                    &[]
                }
            }
            _ => &[],
        };

        let mut two_phase_loan: Option<u32> = None;
        let recv_slot = if recv_adj.autoref == 2 {
            if let Some(info) = self.extract_place(receiver, recv_adj.derefs) {
                self.eval_place_subexprs(receiver);
                let loan = self.alloc_loan(info.place, info.mutability, true, true, info.from_local_stack);
                two_phase_loan = Some(loan);
                let dst = self.new_slot();
                if info.outer_ref_local != NONE {
                    self.push_op(Op::Reborrow {
                        dst,
                        src: info.outer_ref_local,
                        loan,
                        node: expr,
                    });
                } else {
                    self.push_op(Op::Borrow { dst, loan, node: expr });
                }
                dst
            } else {
                let m = self.temp_deref_mutability(receiver, recv_adj.derefs);
                if m != Mutability::Mutable {
                    self.push_op(Op::MutateTemp { mutability: m, node: expr });
                }
                if recv_ty.is_none() {
                    NONE
                } else {
                    self.lower_expr_inner(receiver, recv_ty)
                }
            }
        } else if recv_adj.autoref == 1 {
            self.lower_borrow_place(receiver, false, false, recv_adj.derefs, expr)
        } else {
            let recv_is_ref_mut = !recv_ty.is_none() && self.world.tys.kind(recv_ty) == K::RefMut;
            let is_borrow_combinator = matches!(
                res,
                Res::Combinator(30 | 35 | 36 | 65 | 70) | Res::SliceEq(_) | Res::SliceTryInto(_) | Res::AsChunks(_, false)
            );
            let is_mut_combinator = matches!(
                res,
                Res::Combinator(20 | 21 | 22 | 23 | 31 | 32 | 33 | 34 | 37) | Res::AsChunks(_, true)
            );
            if is_borrow_combinator {
                self.lower_borrow_place(receiver, false, false, recv_adj.derefs, expr)
            } else if is_mut_combinator {
                self.lower_borrow_place(receiver, true, false, recv_adj.derefs, expr)
            } else if recv_is_ref_mut {
                let self_param_is_ref = raw_params
                    .first()
                    .is_none_or(|&pty| !pty.is_none() && self.world.tys.kind(pty).is_ref());
                if self_param_is_ref || recv_adj.derefs > 0 {
                    let is_mut = raw_params
                        .first()
                        .is_none_or(|&pty| pty.is_none() || self.world.tys.kind(pty) != K::Ref);
                    if let Some(info) = self.extract_place(receiver, 0) {
                        self.eval_place_subexprs(receiver);
                        let mut reborrow_place = info.place;
                        reborrow_place.push(Proj::Deref);
                        let loan = self.alloc_loan(reborrow_place, Mutability::Mutable, is_mut, is_mut, false);
                        if is_mut {
                            two_phase_loan = Some(loan);
                        }
                        let dst = self.new_slot();
                        self.push_op(Op::Reborrow {
                            dst,
                            src: info.place.local,
                            loan,
                            node: expr,
                        });
                        dst
                    } else {
                        self.lower_expr_value(receiver, None)
                    }
                } else {
                    self.lower_expr_value(receiver, None)
                }
            } else {
                self.lower_expr_value(receiver, None)
            }
        };

        let mut arg_slots: Vec<u32> = Vec::with_capacity(args.len());
        for (i, &arg) in args.iter().enumerate() {
            let allow_reborrow = raw_params.get(i + 1).and_then(|&pty| self.ref_reborrow_mode(pty));
            let s = self.lower_expr_value(arg, allow_reborrow);
            if s != NONE {
                arg_slots.push(s);
            }
        }

        if let Some(loan) = two_phase_loan {
            self.activate_loan(recv_slot, loan, expr);
        }
        if recv_slot != NONE {
            self.push_op(Op::UseSlot(recv_slot));
        }
        for &s in &arg_slots {
            self.push_op(Op::UseSlot(s));
        }

        if let [src] = arg_slots.as_slice()
            && self.in_typeck(expr)
            && extends_element_refs(self.world, self.src, self.t, expr)
            && let Some(info) = self.extract_place(receiver, recv_adj.derefs)
        {
            self.push_op(Op::MergeOrigin {
                dst: info.place.local,
                src: *src,
            });
        }

        let is_owned_method = matches!(
            method_name,
            "clone" | "to_owned" | "to_vec" | "to_string" | "cloned" | "copied" | "into_owned"
        );
        if !is_owned_method && ty_may_contain_borrow(self.world, expr_ty, 0) {
            let known_borrow = is_known_borrowing_method(method_name)
                || (matches!(method_name, "unwrap" | "expect")
                    && !recv_ty.is_none()
                    && self.world.tys.kind(recv_ty) == K::Adt
                    && self.world.name(self.world.tys.a(recv_ty)) == "Option");
            let is_str_ref = ty_is_str_ref_or_opt_str_ref(self.world, expr_ty);
            let def_opt = match res {
                Res::Def(d) => Some(d),
                _ => None,
            };
            let ret_lifetimes = def_opt.and_then(|d| self.fn_def_ret_lifetimes(d));
            let recv_inner_has_lifetime = !recv_ty.is_none()
                && self.world.tys.kind(recv_ty) == K::RefMut
                && ty_may_contain_borrow(self.world, self.world.tys.inner(recv_ty), 0);
            let self_param_is_shared = raw_params
                .first()
                .is_some_and(|&pty| !pty.is_none() && self.world.tys.kind(pty) == K::Ref);
            let ret_is_shared_ref = !expr_ty.is_none() && self.world.tys.kind(expr_ty) == K::Ref;
            let skip_recv_for_outer_lifetime = !known_borrow && recv_inner_has_lifetime && self_param_is_shared && ret_is_shared_ref;
            let skip_recv_by_sig = ret_lifetimes.as_ref().is_some_and(|(rls, param_ls)| {
                !rls.is_empty()
                    && (rls.iter().all(|l| l == "'static")
                        || param_ls
                            .first()
                            .is_some_and(|pls| !pls.iter().any(|pl| rls.iter().any(|rl| rl == pl))))
            });
            let mut out = NONE;
            if recv_slot != NONE && !skip_recv_for_outer_lifetime && !skip_recv_by_sig && (known_borrow || !is_str_ref) {
                out = self.new_slot();
                self.push_op(Op::ClearOrigin { dst: out });
                if known_borrow {
                    self.push_op(Op::MergeOrigin { dst: out, src: recv_slot });
                } else {
                    self.push_op(Op::MergeNonLocalOrigin { dst: out, src: recv_slot });
                }
            }
            for &s in &arg_slots {
                if !is_str_ref {
                    if out == NONE {
                        out = self.new_slot();
                        self.push_op(Op::ClearOrigin { dst: out });
                    }
                    self.push_op(Op::MergeNonLocalOrigin { dst: out, src: s });
                }
            }
            out
        } else {
            NONE
        }
    }

    fn collect_ty_lifetimes_in(src: Src<'_>, node: u32, out: &mut Vec<String>) {
        if (node as usize) >= src.ast.kind.len() {
            return;
        }
        for tok in src.lo(node)..src.hi(node) {
            if src.tok(tok) == T::Lifetime {
                let txt = src.text(tok);
                if txt != "'_" && !out.iter().any(|s| s == txt) {
                    out.push(txt.to_string());
                }
            }
        }
    }

    fn fn_def_ret_lifetimes(&self, def: u32) -> Option<(Vec<String>, Vec<Vec<String>>)> {
        let node = *self.world.def_node.get(def as usize)?;
        if node == NONE {
            return None;
        }
        let src = if let Some(cf) = self.crate_files
            && let Some(&fidx) = cf.def_file.get(&def)
            && let Some(sf) = cf.files.get(fidx as usize)
        {
            sf.src()
        } else {
            self.src
        };
        if (node as usize) >= src.ast.kind.len() || src.kind(node) != N::ItemFn {
            return None;
        }
        if !src
            .keyword_ident(node, T::KwFn)
            .is_some_and(|tok| src.ident(tok) == self.world.name(def))
        {
            return None;
        }
        let mut ret_ls = Vec::new();
        let mut param_ls = Vec::new();
        for c in src.children(node) {
            match src.kind(c) {
                N::Param | N::SelfParam => {
                    let mut pls = Vec::new();
                    Self::collect_ty_lifetimes_in(src, c, &mut pls);
                    param_ls.push(pls);
                }
                N::RetTy => {
                    Self::collect_ty_lifetimes_in(src, c, &mut ret_ls);
                }
                _ => {}
            }
        }
        Some((ret_ls, param_ls))
    }

    fn method_name(&self, expr: u32, receiver: u32) -> &'a str {
        let dot = self.src.hi(receiver);
        if dot + 1 < self.src.hi(expr) && self.src.tok(dot) == T::Dot {
            self.src.ident(dot + 1)
        } else {
            ""
        }
    }

    fn collect_closure_field_places(
        &self,
        node: u32,
        target_local: u32,
        whole: &mut bool,
        places: &mut Vec<(Place, bool)>,
        in_mut_ctx: bool,
    ) {
        if *whole || (node as usize) >= self.src.ast.kind.len() {
            return;
        }
        match self.src.kind(node) {
            N::ExprField => {
                if let Some(info) = self.extract_place(node, 0)
                    && info.place.local == target_local
                    && info.place.slice().iter().any(|p| matches!(p, Proj::Field(_)))
                {
                    let is_mut = in_mut_ctx || self.adj_of(node).autoref == 2;
                    if let Some(existing) = places.iter_mut().find(|(p, _)| *p == info.place) {
                        existing.1 |= is_mut;
                    } else {
                        places.push((info.place, is_mut));
                    }
                    self.collect_place_index_exprs(node, target_local, whole, places);
                    return;
                }
                for c in self.src.children(node) {
                    self.collect_closure_field_places(c, target_local, whole, places, false);
                }
            }
            N::ExprPath => {
                if let Res::Local(id) = self.res_of(node)
                    && id == target_local
                {
                    *whole = true;
                }
            }
            N::ExprRef => {
                let lo = self.src.lo(node);
                let is_mut = self.src.tok(lo + 1) == T::KwMut;
                for c in self.src.children(node) {
                    self.collect_closure_field_places(c, target_local, whole, places, is_mut);
                }
            }
            N::ExprAssign | N::ExprAssignOp => {
                let ch = self.src.children(node);
                if let Some(&lhs) = ch.first() {
                    self.collect_closure_field_places(lhs, target_local, whole, places, true);
                }
                for &c in ch.iter().skip(1) {
                    self.collect_closure_field_places(c, target_local, whole, places, false);
                }
            }
            N::ExprIndex => {
                let ch = self.src.children(node);
                if let Some(&base) = ch.first() {
                    self.collect_closure_field_places(base, target_local, whole, places, in_mut_ctx);
                }
                for &c in ch.iter().skip(1) {
                    self.collect_closure_field_places(c, target_local, whole, places, false);
                }
            }
            N::ExprMethod => {
                let ch = self.src.children(node);
                if let Some(&recv) = ch.first() {
                    let recv_mut = self.adj_of(recv).autoref == 2
                        || matches!(
                            self.res_of(node),
                            Res::Combinator(20 | 21 | 22 | 23 | 31 | 32 | 33 | 34 | 37) | Res::AsChunks(_, true)
                        );
                    self.collect_closure_field_places(recv, target_local, whole, places, recv_mut);
                }
                for &c in ch.iter().skip(1) {
                    self.collect_closure_field_places(c, target_local, whole, places, false);
                }
            }
            _ => {
                for c in self.src.children(node) {
                    self.collect_closure_field_places(c, target_local, whole, places, false);
                }
            }
        }
    }

    fn collect_place_index_exprs(&self, node: u32, target_local: u32, whole: &mut bool, places: &mut Vec<(Place, bool)>) {
        match self.src.kind(node) {
            N::ExprField | N::ExprParen | N::ExprUnary => {
                if let Some(&base) = self.src.children(node).first() {
                    self.collect_place_index_exprs(base, target_local, whole, places);
                }
            }
            N::ExprIndex => {
                let ch = self.src.children(node);
                if let Some(&base) = ch.first() {
                    self.collect_place_index_exprs(base, target_local, whole, places);
                }
                for &c in ch.iter().skip(1) {
                    self.collect_closure_field_places(c, target_local, whole, places, false);
                }
            }
            _ => {}
        }
    }

    fn lower_closure(&mut self, expr: u32, expr_ty: Ty) -> u32 {
        if self.world.tys.kind(expr_ty) != K::Closure {
            return NONE;
        }
        let cid = self.world.tys.a(expr_ty);
        let Some(info) = self.world.closures.get(cid as usize) else {
            return NONE;
        };
        let body = info.body;
        let mut out_slot = NONE;
        for cap in &info.captures {
            let loc_info = self.t.locals[cap.local as usize];
            let field = self.t.capture_field(self.src, cap.local);
            let local = field.map_or(cap.local, |(root, _)| root);
            let mut place = Place::local(local);
            if let Some((_, path)) = field {
                for &index in path.as_slice() {
                    place.push(Proj::Field(index));
                }
            }
            match cap.mode {
                CaptureMode::ByValue => {
                    if self.is_copy(loc_info.ty) {
                        self.push_op(Op::Read { place, node: expr });
                    } else if !armed(Canary::BorrowckSkipsClosureMove) {
                        self.push_op(Op::Move { place, node: expr });
                    }
                    if ty_may_contain_borrow(self.world, loc_info.ty, 0) {
                        if out_slot == NONE {
                            out_slot = self.new_slot();
                            self.push_op(Op::ClearOrigin { dst: out_slot });
                        }
                        self.push_op(Op::MergeOrigin { dst: out_slot, src: local });
                    }
                }
                CaptureMode::ByRef | CaptureMode::ByMutRef if field.is_some() => {
                    if armed(Canary::BorrowckSkipsClosureRef) {
                        continue;
                    }
                    let mutable = cap.mode == CaptureMode::ByMutRef;
                    let mutability = if loc_info.mutable {
                        Mutability::Mutable
                    } else {
                        Mutability::ImmutableLocal
                    };
                    let loan = self.alloc_loan(place, mutability, mutable, false, !self.is_captured_local(local));
                    let tmp = self.new_slot();
                    self.push_op(Op::Borrow {
                        dst: tmp,
                        loan,
                        node: expr,
                    });
                    if out_slot == NONE {
                        out_slot = self.new_slot();
                        self.push_op(Op::ClearOrigin { dst: out_slot });
                    }
                    self.push_op(Op::MergeOrigin { dst: out_slot, src: tmp });
                }
                CaptureMode::ByRef => {
                    if armed(Canary::BorrowckSkipsClosureRef) {
                        continue;
                    }
                    let is_ref = !loc_info.ty.is_none() && self.world.tys.kind(loc_info.ty) == K::Ref;
                    let is_ref_mut = !loc_info.ty.is_none() && self.world.tys.kind(loc_info.ty) == K::RefMut;
                    if is_ref {
                        self.push_op(Op::Read {
                            place: Place::local(local),
                            node: expr,
                        });
                        if out_slot == NONE {
                            out_slot = self.new_slot();
                            self.push_op(Op::ClearOrigin { dst: out_slot });
                        }
                        self.push_op(Op::MergeOrigin { dst: out_slot, src: local });
                    } else {
                        let mut whole = false;
                        let mut field_places = Vec::new();
                        self.collect_closure_field_places(body, local, &mut whole, &mut field_places, false);
                        if !whole && !field_places.is_empty() {
                            for (fplace, _) in field_places {
                                let loan = self.alloc_loan(
                                    fplace,
                                    Mutability::Mutable,
                                    false,
                                    false,
                                    !is_ref_mut && !self.is_captured_local(local),
                                );
                                let tmp = self.new_slot();
                                if is_ref_mut {
                                    self.push_op(Op::Reborrow {
                                        dst: tmp,
                                        src: local,
                                        loan,
                                        node: expr,
                                    });
                                } else {
                                    self.push_op(Op::Borrow {
                                        dst: tmp,
                                        loan,
                                        node: expr,
                                    });
                                }
                                if out_slot == NONE {
                                    out_slot = self.new_slot();
                                    self.push_op(Op::ClearOrigin { dst: out_slot });
                                }
                                self.push_op(Op::MergeOrigin { dst: out_slot, src: tmp });
                            }
                        } else {
                            let mut cap_place = Place::local(local);
                            if is_ref_mut {
                                cap_place.push(Proj::Deref);
                            }
                            let loan = self.alloc_loan(
                                cap_place,
                                Mutability::Mutable,
                                false,
                                false,
                                !is_ref_mut && !self.is_captured_local(local),
                            );
                            let tmp = self.new_slot();
                            if is_ref_mut {
                                self.push_op(Op::Reborrow {
                                    dst: tmp,
                                    src: local,
                                    loan,
                                    node: expr,
                                });
                            } else {
                                self.push_op(Op::Borrow {
                                    dst: tmp,
                                    loan,
                                    node: expr,
                                });
                            }
                            if out_slot == NONE {
                                out_slot = self.new_slot();
                                self.push_op(Op::ClearOrigin { dst: out_slot });
                            }
                            self.push_op(Op::MergeOrigin { dst: out_slot, src: tmp });
                        }
                    }
                }
                CaptureMode::ByMutRef => {
                    if armed(Canary::BorrowckSkipsClosureRef) {
                        continue;
                    }
                    let is_ref_mut = !loc_info.ty.is_none() && self.world.tys.kind(loc_info.ty) == K::RefMut;
                    let mutability = if loc_info.mutable || is_ref_mut {
                        Mutability::Mutable
                    } else {
                        Mutability::ImmutableLocal
                    };
                    let mut whole = false;
                    let mut field_places = Vec::new();
                    self.collect_closure_field_places(body, local, &mut whole, &mut field_places, false);
                    if !whole && !field_places.is_empty() {
                        for (fplace, fmut) in field_places {
                            let loan = self.alloc_loan(fplace, mutability, fmut, false, !is_ref_mut && !self.is_captured_local(local));
                            let tmp = self.new_slot();
                            if is_ref_mut {
                                self.push_op(Op::Reborrow {
                                    dst: tmp,
                                    src: local,
                                    loan,
                                    node: expr,
                                });
                            } else {
                                self.push_op(Op::Borrow {
                                    dst: tmp,
                                    loan,
                                    node: expr,
                                });
                            }
                            if out_slot == NONE {
                                out_slot = self.new_slot();
                                self.push_op(Op::ClearOrigin { dst: out_slot });
                            }
                            self.push_op(Op::MergeOrigin { dst: out_slot, src: tmp });
                        }
                    } else {
                        let mut cap_place = Place::local(local);
                        if is_ref_mut {
                            cap_place.push(Proj::Deref);
                        }
                        let loan = self.alloc_loan(cap_place, mutability, true, false, !is_ref_mut && !self.is_captured_local(local));
                        let tmp = self.new_slot();
                        if is_ref_mut {
                            self.push_op(Op::Reborrow {
                                dst: tmp,
                                src: local,
                                loan,
                                node: expr,
                            });
                        } else {
                            self.push_op(Op::Borrow {
                                dst: tmp,
                                loan,
                                node: expr,
                            });
                        }
                        if out_slot == NONE {
                            out_slot = self.new_slot();
                            self.push_op(Op::ClearOrigin { dst: out_slot });
                        }
                        self.push_op(Op::MergeOrigin { dst: out_slot, src: tmp });
                    }
                }
            }
        }
        self.nested_closures.push((cid, body));
        out_slot
    }

    fn binary_op(&self, expr: u32) -> String {
        let ch = self.src.children(expr);
        if ch.len() < 2 {
            return String::new();
        }
        let lhs = ch[0];
        let rhs = ch[1];
        let mut out = String::new();
        for tok in self.src.hi(lhs)..self.src.lo(rhs) {
            out.push_str(self.src.text(tok));
        }
        out
    }

    fn split_label(&self, children: &[u32]) -> (u32, Vec<u32>) {
        if let Some(&first) = children.first()
            && self.src.kind(first) == N::Label
        {
            let text = self.src.text(self.src.lo(first));
            let sym = self.world.syms.get(text).unwrap_or(NONE - 1);
            return (sym, children[1..].to_vec());
        }
        (NONE, children.to_vec())
    }

    fn is_fn_once_only_param(&self, ty: Ty) -> bool {
        if ty.is_none() || self.world.tys.kind(ty) != K::Param {
            return false;
        }
        let fn_h = self.world.ext.lang.get("fn").copied();
        let fn_mut_h = self.world.ext.lang.get("fn_mut").copied();
        let fn_once_h = self.world.ext.lang.get("fn_once").copied();
        let mut has_fn_or_mut = false;
        let mut has_fn_once = false;
        let mut cursor = self.fn_def;
        while cursor != NONE {
            if let Some(bounds) = self.world.bounds.get(&cursor) {
                for &(bty, td, _) in bounds {
                    if bty != ty {
                        continue;
                    }
                    let dh = self.world.def_hash.get(&td).copied();
                    let name = self.world.name(td);
                    if (fn_h.is_some() && dh == fn_h) || (fn_mut_h.is_some() && dh == fn_mut_h) || matches!(name, "Fn" | "FnMut") {
                        has_fn_or_mut = true;
                    } else if (fn_once_h.is_some() && dh == fn_once_h) || name == "FnOnce" {
                        has_fn_once = true;
                    }
                }
            }
            cursor = self.world.def_parent[cursor as usize];
        }
        has_fn_once && !has_fn_or_mut
    }

    fn find_loop(&self, label: u32) -> Option<LoopTarget> {
        if label == NONE {
            self.loops.iter().rev().find(|l| !l.is_block).copied()
        } else {
            self.loops.iter().rev().find(|l| l.label == label).copied()
        }
    }
}

fn for_each_succ(term: &Term, mut f: impl FnMut(u32)) {
    match term {
        Term::Goto(t) => f(*t),
        Term::Branch(a, b) => {
            f(*a);
            f(*b);
        }
        Term::Switch(v) => {
            for &t in v {
                f(t);
            }
        }
        Term::None | Term::Return | Term::Diverge => {}
    }
}

fn compute_rpo(blocks: &[BasicBlock]) -> Vec<u32> {
    let n = blocks.len();
    let mut visited = vec![false; n];
    let mut postorder = Vec::with_capacity(n);
    let mut succs0 = Vec::new();
    for_each_succ(&blocks[0].term, |s| succs0.push(s));
    visited[0] = true;
    let mut stack: Vec<(u32, Vec<u32>, usize)> = vec![(0, succs0, 0)];
    while let Some((bb, succs, idx)) = stack.pop() {
        if idx < succs.len() {
            let s = succs[idx];
            stack.push((bb, succs, idx + 1));
            if !visited[s as usize] {
                visited[s as usize] = true;
                let mut ns = Vec::new();
                for_each_succ(&blocks[s as usize].term, |x| ns.push(x));
                stack.push((s, ns, 0));
            }
        } else {
            postorder.push(bb);
        }
    }
    postorder.reverse();
    postorder
}

fn collect_param_locals(src: Src<'_>, t: &Typeck, node: u32, out: &mut Vec<u32>) {
    if node >= t.base
        && ((node - t.base) as usize) < t.res.len()
        && let Res::Local(id) = t.res(node)
    {
        out.push(id);
    }
    for c in src.children(node) {
        collect_param_locals(src, t, c, out);
    }
}

#[inline]
fn bit_set(words: &mut [u64], idx: usize) {
    words[idx >> 6] |= 1u64 << (idx & 63);
}

#[inline]
fn bit_clear(words: &mut [u64], idx: usize) {
    words[idx >> 6] &= !(1u64 << (idx & 63));
}

#[inline]
fn bit_test(words: &[u64], idx: usize) -> bool {
    (words[idx >> 6] & (1u64 << (idx & 63))) != 0
}

#[inline]
fn bits_or(dst: &mut [u64], src: &[u64]) -> bool {
    let mut changed = false;
    for (d, &s) in dst.iter_mut().zip(src.iter()) {
        let next = *d | s;
        if next != *d {
            *d = next;
            changed = true;
        }
    }
    changed
}

#[inline]
fn bits_or_masked(dst: &mut [u64], src: &[u64], mask: &[u64]) -> bool {
    let mut changed = false;
    for ((d, &s), &m) in dst.iter_mut().zip(src.iter()).zip(mask.iter()) {
        let next = *d | (s & m);
        if next != *d {
            *d = next;
            changed = true;
        }
    }
    changed
}

fn step_live_back(op: &Op, cur: &mut [u64], num_slots: usize) {
    match *op {
        Op::UseSlot(s) | Op::ReturnVal { slot: s, .. } => {
            if s != NONE && (s as usize) < num_slots {
                bit_set(cur, s as usize);
            }
        }
        Op::Borrow { dst, .. } => {
            if dst != NONE && (dst as usize) < num_slots {
                bit_clear(cur, dst as usize);
            }
        }
        Op::Reborrow { dst, src, .. } => {
            if dst != NONE && (dst as usize) < num_slots {
                bit_clear(cur, dst as usize);
            }
            if src != NONE && (src as usize) < num_slots {
                bit_set(cur, src as usize);
            }
        }
        Op::SetOrigin { dst, src } => {
            let dst_live = dst != NONE && (dst as usize) < num_slots && bit_test(cur, dst as usize);
            if dst != NONE && (dst as usize) < num_slots {
                bit_clear(cur, dst as usize);
            }
            if dst_live && src != NONE && (src as usize) < num_slots {
                bit_set(cur, src as usize);
            }
        }
        Op::MergeOrigin { dst, src } | Op::MergeNonLocalOrigin { dst, src } => {
            let dst_live = dst != NONE && (dst as usize) < num_slots && bit_test(cur, dst as usize);
            if dst_live && src != NONE && (src as usize) < num_slots {
                bit_set(cur, src as usize);
            }
        }
        Op::ClearOrigin { dst } => {
            if dst != NONE && (dst as usize) < num_slots {
                bit_clear(cur, dst as usize);
            }
        }
        Op::Assign { place, rhs_slot, .. } => {
            if place.proj_len == 0 && (place.local as usize) < num_slots {
                let dst_live = bit_test(cur, place.local as usize);
                bit_clear(cur, place.local as usize);
                if dst_live && rhs_slot != NONE && (rhs_slot as usize) < num_slots {
                    bit_set(cur, rhs_slot as usize);
                }
            } else if rhs_slot != NONE && (rhs_slot as usize) < num_slots {
                bit_set(cur, rhs_slot as usize);
            }
        }
        Op::DeclareUninit(_)
        | Op::Init(_)
        | Op::Read { .. }
        | Op::Move { .. }
        | Op::Mutate { .. }
        | Op::MutateTemp { .. }
        | Op::ActivateTwoPhase { .. }
        | Op::StorageDead { .. } => {}
    }
}

#[inline]
fn mark_touched(slot: u32, touched: &mut Vec<u32>, mark: &mut [u32], epoch: u32) {
    let idx = slot as usize;
    if idx < mark.len() && mark[idx] != epoch {
        mark[idx] = epoch;
        touched.push(slot);
    }
}

#[allow(clippy::too_many_arguments)]
fn analyze_cfg(
    world: &World,
    t: &Typeck,
    blocks: &[BasicBlock],
    loans: &[Loan],
    num_slots: usize,
    init_params: &[u32],
    mut_ref_params: &[u32],
    errors: &mut Vec<BorrowError>,
) {
    let num_blocks = blocks.len();
    let num_locals = t.locals.len();
    let num_loans = loans.len();
    let rpo = compute_rpo(blocks);

    let slot_words = num_slots.div_ceil(64).max(1);
    let loan_words = num_loans.div_ceil(64).max(1);

    let mut non_local_loan_mask = vec![0u64; loan_words];
    let mut reborrows = vec![Vec::new(); num_locals];
    for (i, loan) in loans.iter().enumerate() {
        if !loan.from_local_stack {
            bit_set(&mut non_local_loan_mask, i);
            let local = loan.place.local as usize;
            if loan.place.proj_len > 0
                && loan.place.proj[0] == Proj::Deref
                && let Some(binding) = t.locals.get(local)
                && !binding.ty.is_none()
                && world.tys.kind(binding.ty) == K::RefMut
            {
                reborrows[local].push(i);
            }
        }
    }

    let mut local_moved_places: Vec<Vec<Place>> = vec![Vec::new(); num_locals];
    if num_locals > 0 {
        for &bb in &rpo {
            for op in &blocks[bb as usize].ops {
                if let Op::Move { place, .. } = *op
                    && place.proj_len > 0
                    && matches!(place.proj[0], Proj::Field(_))
                    && (place.local as usize) < num_locals
                {
                    let list = &mut local_moved_places[place.local as usize];
                    if list.len() < 64 && !list.contains(&place) {
                        list.push(place);
                    }
                }
            }
        }
    }

    let dataflow_iters = if armed(Canary::BorrowckSkipsLoopBackedge) {
        1
    } else {
        MAX_DATAFLOW_ITERS
    };
    let mut live_in = vec![0u64; num_blocks * slot_words];
    let mut live_out = vec![0u64; num_blocks * slot_words];
    if num_slots > 0 && num_loans > 0 {
        let mut cur = vec![0u64; slot_words];
        for _ in 0..dataflow_iters {
            let mut changed = false;
            for &bb in rpo.iter().rev() {
                let bi = bb as usize;
                cur.fill(0);
                for_each_succ(&blocks[bi].term, |s| {
                    let si = s as usize;
                    let src_slice = &live_in[si * slot_words..(si + 1) * slot_words];
                    for (c, &w) in cur.iter_mut().zip(src_slice.iter()) {
                        *c |= w;
                    }
                });
                let out_slice = &mut live_out[bi * slot_words..(bi + 1) * slot_words];
                if bits_or(out_slice, &cur) {
                    changed = true;
                }
                cur.copy_from_slice(&live_out[bi * slot_words..(bi + 1) * slot_words]);
                for op in blocks[bi].ops.iter().rev() {
                    step_live_back(op, &mut cur, num_slots);
                }
                let in_slice = &mut live_in[bi * slot_words..(bi + 1) * slot_words];
                if bits_or(in_slice, &cur) {
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
    }

    let mut cross_slots: Vec<u32> = Vec::new();
    let mut slot_to_cross: Vec<u32> = if num_loans > 0 && num_slots > 0 {
        vec![NONE; num_slots]
    } else {
        Vec::new()
    };
    if num_loans > 0 && num_slots > 0 {
        let mut any_live_in = vec![0u64; slot_words];
        for &bb in &rpo {
            let bi = bb as usize;
            let s = &live_in[bi * slot_words..(bi + 1) * slot_words];
            for (d, &w) in any_live_in.iter_mut().zip(s.iter()) {
                *d |= w;
            }
        }
        for (wi, &word) in any_live_in.iter().enumerate() {
            let mut w = word;
            while w != 0 {
                let tz = w.trailing_zeros() as usize;
                let slot = (wi << 6) + tz;
                if slot < num_slots {
                    slot_to_cross[slot] = cross_slots.len() as u32;
                    cross_slots.push(slot as u32);
                }
                w &= w - 1;
            }
        }
    }
    let cross_count = cross_slots.len();
    let origin_block_words = cross_count * loan_words;
    let mut origin_in = if num_loans > 0 && cross_count > 0 {
        vec![0u64; num_blocks * origin_block_words]
    } else {
        Vec::new()
    };
    let mut cur_orig = if num_loans > 0 && num_slots > 0 {
        vec![0u64; num_slots * loan_words]
    } else {
        Vec::new()
    };
    let mut tmp_words = vec![0u64; loan_words];
    let mut touched: Vec<u32> = Vec::new();
    let mut touched_mark: Vec<u32> = if num_loans > 0 && num_slots > 0 {
        vec![0u32; num_slots]
    } else {
        Vec::new()
    };
    let mut touch_gen: u32 = 0;

    if num_loans > 0 && num_slots > 0 && cross_count > 0 {
        for _ in 0..dataflow_iters {
            let mut changed = false;
            for &bb in &rpo {
                let bi = bb as usize;
                touch_gen = touch_gen.wrapping_add(1);
                if touch_gen == 0 {
                    touched_mark.fill(0);
                    touch_gen = 1;
                }
                touched.clear();
                let in_live = &live_in[bi * slot_words..(bi + 1) * slot_words];
                for (ci, &slot) in cross_slots.iter().enumerate() {
                    if bit_test(in_live, slot as usize) {
                        let src = &origin_in[(bi * cross_count + ci) * loan_words..(bi * cross_count + ci + 1) * loan_words];
                        if src.iter().any(|&w| w != 0) {
                            cur_orig[slot as usize * loan_words..(slot as usize + 1) * loan_words].copy_from_slice(src);
                            mark_touched(slot, &mut touched, &mut touched_mark, touch_gen);
                        }
                    }
                }
                for op in &blocks[bi].ops {
                    step_origin(
                        op,
                        &mut cur_orig,
                        loan_words,
                        num_slots,
                        &non_local_loan_mask,
                        &reborrows,
                        &mut tmp_words,
                        &mut touched,
                        &mut touched_mark,
                        touch_gen,
                    );
                }
                for_each_succ(&blocks[bi].term, |s| {
                    let si = s as usize;
                    let succ_live = &live_in[si * slot_words..(si + 1) * slot_words];
                    for &slot in &touched {
                        let ci = slot_to_cross[slot as usize];
                        if ci != NONE && bit_test(succ_live, slot as usize) {
                            let src = &cur_orig[slot as usize * loan_words..(slot as usize + 1) * loan_words];
                            let dst = &mut origin_in
                                [(si * cross_count + ci as usize) * loan_words..(si * cross_count + ci as usize + 1) * loan_words];
                            if bits_or(dst, src) {
                                changed = true;
                            }
                        }
                    }
                });
                for &slot in &touched {
                    cur_orig[slot as usize * loan_words..(slot as usize + 1) * loan_words].fill(0);
                }
            }
            if !changed {
                break;
            }
        }
    }

    let mut init_in = vec![InitState::Unset; num_blocks * num_locals];
    if num_locals > 0 {
        for &p in init_params {
            if (p as usize) < num_locals {
                init_in[p as usize] = InitState::Init;
            }
        }
        let mut cur_init = vec![InitState::Unset; num_locals];
        for _ in 0..dataflow_iters {
            let mut changed = false;
            for &bb in &rpo {
                let bi = bb as usize;
                cur_init.copy_from_slice(&init_in[bi * num_locals..(bi + 1) * num_locals]);
                for op in &blocks[bi].ops {
                    step_init(op, &mut cur_init, &local_moved_places);
                }
                for_each_succ(&blocks[bi].term, |s| {
                    let si = s as usize;
                    let dst = &mut init_in[si * num_locals..(si + 1) * num_locals];
                    for (d, &c) in dst.iter_mut().zip(cur_init.iter()) {
                        let joined = d.join(c);
                        if joined != *d {
                            *d = joined;
                            changed = true;
                        }
                    }
                });
            }
            if !changed {
                break;
            }
        }
    }

    let mut seen_errors: Vec<(BorrowErrorKind, u32)> = Vec::new();
    let mut cur_init = vec![InitState::Unset; num_locals];
    let mut active_loans = vec![0u64; loan_words];
    let mut live_after_ops: Vec<u64> = Vec::new();
    let mut cur_live = vec![0u64; slot_words];

    for &bb in &rpo {
        let bi = bb as usize;
        let ops = &blocks[bi].ops;
        let op_count = ops.len();

        if num_loans > 0 && num_slots > 0 && op_count > 0 {
            live_after_ops.resize(op_count * slot_words, 0);
            cur_live.copy_from_slice(&live_out[bi * slot_words..(bi + 1) * slot_words]);
            for idx in (0..op_count).rev() {
                live_after_ops[idx * slot_words..(idx + 1) * slot_words].copy_from_slice(&cur_live);
                step_live_back(&ops[idx], &mut cur_live, num_slots);
            }
        }

        if num_locals > 0 {
            cur_init.copy_from_slice(&init_in[bi * num_locals..(bi + 1) * num_locals]);
        }
        if num_loans > 0 && num_slots > 0 {
            touch_gen = touch_gen.wrapping_add(1);
            if touch_gen == 0 {
                touched_mark.fill(0);
                touch_gen = 1;
            }
            touched.clear();
            if cross_count > 0 {
                let in_live = &live_in[bi * slot_words..(bi + 1) * slot_words];
                for (ci, &slot) in cross_slots.iter().enumerate() {
                    if bit_test(in_live, slot as usize) {
                        let src = &origin_in[(bi * cross_count + ci) * loan_words..(bi * cross_count + ci + 1) * loan_words];
                        if src.iter().any(|&w| w != 0) {
                            cur_orig[slot as usize * loan_words..(slot as usize + 1) * loan_words].copy_from_slice(src);
                            mark_touched(slot, &mut touched, &mut touched_mark, touch_gen);
                        }
                    }
                }
            }
        }

        for (idx, op) in ops.iter().enumerate() {
            let skip_overwritten_slot = match *op {
                Op::Assign { place, .. } if place.proj_len == 0 => Some(place.local as usize),
                _ => None,
            };
            if num_loans > 0 && num_slots > 0 {
                active_loans.fill(0);
                let live_slice = &live_after_ops[idx * slot_words..(idx + 1) * slot_words];
                for (wi, &word) in live_slice.iter().enumerate() {
                    let mut w = word;
                    while w != 0 {
                        let tz = w.trailing_zeros() as usize;
                        let slot = (wi << 6) + tz;
                        if slot < num_slots && Some(slot) != skip_overwritten_slot {
                            let oslice = &cur_orig[slot * loan_words..(slot + 1) * loan_words];
                            for (a, &ow) in active_loans.iter_mut().zip(oslice.iter()) {
                                *a |= ow;
                            }
                        }
                        w &= w - 1;
                    }
                }
            }

            match *op {
                Op::Read { place, node } => {
                    if !armed(Canary::BorrowckSkipsUseAfterMove)
                        && (place.local as usize) < num_locals
                        && cur_init[place.local as usize].is_place_moved(&place, &local_moved_places[place.local as usize])
                    {
                        push_err(
                            errors,
                            &mut seen_errors,
                            BorrowErrorKind::UseAfterMove,
                            t.def,
                            node,
                            format!("use of moved value `{}`", local_name(world, t, place.local)),
                        );
                    }
                    if !armed(Canary::BorrowckSkipsReadWhileMut) && has_conflicting_loan(&active_loans, loans, &place, false, None) {
                        push_err(
                            errors,
                            &mut seen_errors,
                            BorrowErrorKind::ConflictingBorrow,
                            t.def,
                            node,
                            format!("cannot use `{}` because it was mutably borrowed", local_name(world, t, place.local)),
                        );
                    }
                }
                Op::Move { place, node } => {
                    if !armed(Canary::BorrowckSkipsUseAfterMove)
                        && (place.local as usize) < num_locals
                        && cur_init[place.local as usize].is_place_moved(&place, &local_moved_places[place.local as usize])
                    {
                        push_err(
                            errors,
                            &mut seen_errors,
                            BorrowErrorKind::UseAfterMove,
                            t.def,
                            node,
                            format!("use of moved value `{}`", local_name(world, t, place.local)),
                        );
                    }
                    if !armed(Canary::BorrowckSkipsMoveWhileBorrowed) && has_conflicting_loan(&active_loans, loans, &place, true, None) {
                        push_err(
                            errors,
                            &mut seen_errors,
                            BorrowErrorKind::ConflictingBorrow,
                            t.def,
                            node,
                            format!("cannot move out of `{}` because it is borrowed", local_name(world, t, place.local)),
                        );
                    }
                }
                Op::Borrow { loan, node, .. } | Op::Reborrow { loan, node, .. } => {
                    let info = loans[loan as usize];
                    if !armed(Canary::BorrowckSkipsMoveBorrowCheck)
                        && (info.place.local as usize) < num_locals
                        && cur_init[info.place.local as usize].is_place_moved(&info.place, &local_moved_places[info.place.local as usize])
                    {
                        push_err(
                            errors,
                            &mut seen_errors,
                            BorrowErrorKind::UseAfterMove,
                            t.def,
                            node,
                            format!("borrow of moved value `{}`", local_name(world, t, info.place.local)),
                        );
                    }
                    if info.mutable
                        && info.mutability != Mutability::Mutable
                        && !((info.mutability == Mutability::ImmutableLocal && armed(Canary::BorrowckSkipsMutateImmutableLocal))
                            || (info.mutability == Mutability::ImmutableRef && armed(Canary::BorrowckSkipsMutateImmutableRef)))
                    {
                        let msg = match info.mutability {
                            Mutability::ImmutableRef => format!(
                                "cannot borrow `{}` as mutable, as it is behind a `&` reference",
                                local_name(world, t, info.place.local)
                            ),
                            _ => format!(
                                "cannot borrow `{}` as mutable, as it is not declared as mutable",
                                local_name(world, t, info.place.local)
                            ),
                        };
                        push_err(errors, &mut seen_errors, BorrowErrorKind::MutateImmutable, t.def, node, msg);
                    }
                    if info.two_phase {
                        if !armed(Canary::BorrowckSkipsConflictingMut)
                            && has_conflicting_mut_loan(&active_loans, loans, &info.place, Some(loan))
                        {
                            push_err(
                                errors,
                                &mut seen_errors,
                                BorrowErrorKind::ConflictingBorrow,
                                t.def,
                                node,
                                format!(
                                    "cannot borrow `{}` as mutable more than once at a time",
                                    local_name(world, t, info.place.local)
                                ),
                            );
                        }
                    } else if !(info.mutable && armed(Canary::BorrowckSkipsConflictingMut))
                        && has_conflicting_loan(&active_loans, loans, &info.place, info.mutable, Some(loan))
                    {
                        let msg = if info.mutable {
                            format!(
                                "cannot borrow `{}` as mutable because it is already borrowed",
                                local_name(world, t, info.place.local)
                            )
                        } else {
                            format!(
                                "cannot borrow `{}` as immutable because it is also borrowed as mutable",
                                local_name(world, t, info.place.local)
                            )
                        };
                        push_err(errors, &mut seen_errors, BorrowErrorKind::ConflictingBorrow, t.def, node, msg);
                    }
                }
                Op::ActivateTwoPhase { loan, node, .. } => {
                    let info = loans[loan as usize];
                    if has_conflicting_loan(&active_loans, loans, &info.place, true, Some(loan)) {
                        push_err(
                            errors,
                            &mut seen_errors,
                            BorrowErrorKind::ConflictingBorrow,
                            t.def,
                            node,
                            format!(
                                "cannot borrow `{}` as mutable because it is also borrowed",
                                local_name(world, t, info.place.local)
                            ),
                        );
                    }
                }
                Op::Assign {
                    place,
                    mutability,
                    rhs_slot,
                    node,
                } => {
                    let first_init_of_immut =
                        place.proj_len == 0 && (place.local as usize) < num_locals && cur_init[place.local as usize] == InitState::Uninit;
                    if mutability != Mutability::Mutable
                        && !first_init_of_immut
                        && !((mutability == Mutability::ImmutableLocal && armed(Canary::BorrowckSkipsMutateImmutableLocal))
                            || (mutability == Mutability::ImmutableRef && armed(Canary::BorrowckSkipsMutateImmutableRef)))
                    {
                        let msg = match mutability {
                            Mutability::ImmutableRef => format!(
                                "cannot assign to `{}` which is behind a `&` reference",
                                local_name(world, t, place.local)
                            ),
                            _ => format!("cannot assign twice to immutable variable `{}`", local_name(world, t, place.local)),
                        };
                        push_err(errors, &mut seen_errors, BorrowErrorKind::MutateImmutable, t.def, node, msg);
                    }
                    if place.proj_len == 0
                        && let Some(derived) = reborrows.get(place.local as usize)
                    {
                        for &loan in derived {
                            bit_clear(&mut active_loans, loan);
                        }
                    }
                    if !armed(Canary::BorrowckSkipsWriteWhileShared) && has_conflicting_loan(&active_loans, loans, &place, true, None) {
                        push_err(
                            errors,
                            &mut seen_errors,
                            BorrowErrorKind::ConflictingBorrow,
                            t.def,
                            node,
                            format!("cannot assign to `{}` because it is borrowed", local_name(world, t, place.local)),
                        );
                    }
                    if !armed(Canary::BorrowckSkipsMutParamEscape)
                        && num_loans > 0
                        && place.proj_len > 0
                        && place.proj[0] == Proj::Deref
                        && rhs_slot != NONE
                        && (rhs_slot as usize) < num_slots
                        && mut_ref_params.contains(&place.local)
                    {
                        let oslice = &cur_orig[rhs_slot as usize * loan_words..(rhs_slot as usize + 1) * loan_words];
                        for (wi, &word) in oslice.iter().enumerate() {
                            let mut w = word;
                            while w != 0 {
                                let tz = w.trailing_zeros() as usize;
                                let lid = (wi << 6) + tz;
                                if lid < num_loans && loans[lid].from_local_stack {
                                    push_err(
                                        errors,
                                        &mut seen_errors,
                                        BorrowErrorKind::DanglingLocalRef,
                                        t.def,
                                        node,
                                        format!(
                                            "cannot store reference to local variable `{}` into parameter `{}`",
                                            local_name(world, t, loans[lid].place.local),
                                            local_name(world, t, place.local)
                                        ),
                                    );
                                    break;
                                }
                                w &= w - 1;
                            }
                        }
                    }
                }
                Op::Mutate { place, mutability, node } => {
                    if (place.local as usize) < num_locals
                        && cur_init[place.local as usize].is_place_moved(&place, &local_moved_places[place.local as usize])
                    {
                        push_err(
                            errors,
                            &mut seen_errors,
                            BorrowErrorKind::UseAfterMove,
                            t.def,
                            node,
                            format!("use of moved value `{}`", local_name(world, t, place.local)),
                        );
                    }
                    if mutability != Mutability::Mutable {
                        let msg = match mutability {
                            Mutability::ImmutableRef => format!(
                                "cannot assign to `{}` which is behind a `&` reference",
                                local_name(world, t, place.local)
                            ),
                            _ => format!("cannot mutate immutable variable `{}`", local_name(world, t, place.local)),
                        };
                        push_err(errors, &mut seen_errors, BorrowErrorKind::MutateImmutable, t.def, node, msg);
                    }
                    if has_conflicting_loan(&active_loans, loans, &place, true, None) {
                        push_err(
                            errors,
                            &mut seen_errors,
                            BorrowErrorKind::ConflictingBorrow,
                            t.def,
                            node,
                            format!("cannot assign to `{}` because it is borrowed", local_name(world, t, place.local)),
                        );
                    }
                }
                Op::MutateTemp { mutability, node } => {
                    if mutability != Mutability::Mutable {
                        push_err(
                            errors,
                            &mut seen_errors,
                            BorrowErrorKind::MutateImmutable,
                            t.def,
                            node,
                            "cannot mutate through an immutable reference".to_string(),
                        );
                    }
                }
                Op::StorageDead { local, node } => {
                    if num_loans > 0 && !armed(Canary::BorrowckSkipsScopeEscape) {
                        for (wi, &word) in active_loans.iter().enumerate() {
                            let mut w = word;
                            while w != 0 {
                                let tz = w.trailing_zeros() as usize;
                                let lid = (wi << 6) + tz;
                                if lid < num_loans && loans[lid].from_local_stack && loans[lid].place.local == local {
                                    push_err(
                                        errors,
                                        &mut seen_errors,
                                        BorrowErrorKind::DanglingLocalRef,
                                        t.def,
                                        node,
                                        format!("borrowed value `{}` does not live long enough", local_name(world, t, local)),
                                    );
                                    break;
                                }
                                w &= w - 1;
                            }
                        }
                    }
                }
                Op::ReturnVal { slot, node } => {
                    if num_loans > 0 && !armed(Canary::BorrowckSkipsDanglingReturn) && slot != NONE && (slot as usize) < num_slots {
                        let oslice = &cur_orig[slot as usize * loan_words..(slot as usize + 1) * loan_words];
                        for (wi, &word) in oslice.iter().enumerate() {
                            let mut w = word;
                            while w != 0 {
                                let tz = w.trailing_zeros() as usize;
                                let lid = (wi << 6) + tz;
                                if lid < num_loans && loans[lid].from_local_stack {
                                    push_err(
                                        errors,
                                        &mut seen_errors,
                                        BorrowErrorKind::DanglingLocalRef,
                                        t.def,
                                        node,
                                        format!(
                                            "cannot return reference to local variable `{}`",
                                            local_name(world, t, loans[lid].place.local)
                                        ),
                                    );
                                    break;
                                }
                                w &= w - 1;
                            }
                        }
                    }
                }
                Op::DeclareUninit(_)
                | Op::Init(_)
                | Op::SetOrigin { .. }
                | Op::MergeOrigin { .. }
                | Op::MergeNonLocalOrigin { .. }
                | Op::ClearOrigin { .. }
                | Op::UseSlot(_) => {}
            }

            if num_locals > 0 {
                step_init(op, &mut cur_init, &local_moved_places);
            }
            if num_loans > 0 && num_slots > 0 {
                step_origin(
                    op,
                    &mut cur_orig,
                    loan_words,
                    num_slots,
                    &non_local_loan_mask,
                    &reborrows,
                    &mut tmp_words,
                    &mut touched,
                    &mut touched_mark,
                    touch_gen,
                );
            }
        }
        if num_loans > 0 && num_slots > 0 {
            for &slot in &touched {
                cur_orig[slot as usize * loan_words..(slot as usize + 1) * loan_words].fill(0);
            }
        }
    }
}

fn step_init(op: &Op, cur: &mut [InitState], local_moved_places: &[Vec<Place>]) {
    match *op {
        Op::DeclareUninit(l) => {
            if (l as usize) < cur.len() {
                cur[l as usize] = InitState::Uninit;
            }
        }
        Op::Init(l) => {
            if (l as usize) < cur.len() {
                cur[l as usize] = InitState::Init;
            }
        }
        Op::Move { place, .. } => {
            if (place.local as usize) < cur.len() {
                if place.proj_len == 0 {
                    cur[place.local as usize] = InitState::Moved;
                } else if matches!(place.proj[0], Proj::Field(_)) {
                    let list = &local_moved_places[place.local as usize];
                    if let Some(pos) = list.iter().position(|p| *p == place)
                        && pos < 64
                    {
                        let bit = 1u64 << pos;
                        cur[place.local as usize] = match cur[place.local as usize] {
                            InitState::Init | InitState::Unset => InitState::PartialMoved(bit),
                            InitState::PartialMoved(m) => InitState::PartialMoved(m | bit),
                            other => other,
                        };
                    } else {
                        cur[place.local as usize] = InitState::Moved;
                    }
                }
            }
        }
        Op::Assign { place, .. } if (place.local as usize) < cur.len() => {
            if place.proj_len == 0 {
                cur[place.local as usize] = InitState::Init;
            } else if matches!(place.proj[0], Proj::Field(_))
                && let InitState::PartialMoved(m) = cur[place.local as usize]
            {
                let list = &local_moved_places[place.local as usize];
                let mut next = m;
                let mut rem = m;
                while rem != 0 {
                    let pos = rem.trailing_zeros() as usize;
                    if let Some(mp) = list.get(pos)
                        && place_is_prefix_of(&place, mp)
                    {
                        next &= !(1u64 << pos);
                    }
                    rem &= rem - 1;
                }
                cur[place.local as usize] = if next == 0 {
                    InitState::Init
                } else {
                    InitState::PartialMoved(next)
                };
            }
        }
        _ => {}
    }
}

#[allow(clippy::too_many_arguments)]
fn step_origin(
    op: &Op,
    cur: &mut [u64],
    loan_words: usize,
    num_slots: usize,
    non_local_mask: &[u64],
    reborrows: &[Vec<usize>],
    tmp: &mut [u64],
    touched: &mut Vec<u32>,
    touched_mark: &mut [u32],
    epoch: u32,
) {
    match *op {
        Op::ActivateTwoPhase { slot, loan, active, .. } => {
            let origins = &mut cur[slot as usize * loan_words..(slot as usize + 1) * loan_words];
            bit_clear(origins, loan as usize);
            bit_set(origins, active as usize);
            mark_touched(slot, touched, touched_mark, epoch);
        }
        Op::Borrow { dst, loan, .. } => {
            if dst != NONE && (dst as usize) < num_slots {
                let d = &mut cur[dst as usize * loan_words..(dst as usize + 1) * loan_words];
                d.fill(0);
                bit_set(d, loan as usize);
                mark_touched(dst, touched, touched_mark, epoch);
            }
        }
        Op::Reborrow { dst, src, loan, .. } => {
            if dst != NONE && (dst as usize) < num_slots {
                if src != NONE && (src as usize) < num_slots && !armed(Canary::BorrowckBreaksReborrowOrigin) {
                    tmp.copy_from_slice(&cur[src as usize * loan_words..(src as usize + 1) * loan_words]);
                } else {
                    tmp.fill(0);
                }
                bit_set(tmp, loan as usize);
                cur[dst as usize * loan_words..(dst as usize + 1) * loan_words].copy_from_slice(tmp);
                mark_touched(dst, touched, touched_mark, epoch);
            }
        }
        Op::SetOrigin { dst, src } => {
            if dst != NONE && (dst as usize) < num_slots {
                if src != NONE && (src as usize) < num_slots {
                    tmp.copy_from_slice(&cur[src as usize * loan_words..(src as usize + 1) * loan_words]);
                    cur[dst as usize * loan_words..(dst as usize + 1) * loan_words].copy_from_slice(tmp);
                    if tmp.iter().any(|&w| w != 0) {
                        mark_touched(dst, touched, touched_mark, epoch);
                    }
                } else {
                    cur[dst as usize * loan_words..(dst as usize + 1) * loan_words].fill(0);
                }
            }
        }
        Op::MergeOrigin { dst, src } => {
            if dst != NONE && src != NONE && (dst as usize) < num_slots && (src as usize) < num_slots {
                tmp.copy_from_slice(&cur[src as usize * loan_words..(src as usize + 1) * loan_words]);
                if tmp.iter().any(|&w| w != 0) {
                    let d = &mut cur[dst as usize * loan_words..(dst as usize + 1) * loan_words];
                    bits_or(d, tmp);
                    mark_touched(dst, touched, touched_mark, epoch);
                }
            }
        }
        Op::MergeNonLocalOrigin { dst, src } => {
            if dst != NONE && src != NONE && (dst as usize) < num_slots && (src as usize) < num_slots {
                tmp.copy_from_slice(&cur[src as usize * loan_words..(src as usize + 1) * loan_words]);
                let d = &mut cur[dst as usize * loan_words..(dst as usize + 1) * loan_words];
                if bits_or_masked(d, tmp, non_local_mask) {
                    mark_touched(dst, touched, touched_mark, epoch);
                }
            }
        }
        Op::ClearOrigin { dst } => {
            if dst != NONE && (dst as usize) < num_slots {
                cur[dst as usize * loan_words..(dst as usize + 1) * loan_words].fill(0);
            }
        }
        Op::Assign { place, rhs_slot, .. } if (place.local as usize) < num_slots => {
            if place.proj_len == 0 {
                if rhs_slot != NONE && (rhs_slot as usize) < num_slots {
                    tmp.copy_from_slice(&cur[rhs_slot as usize * loan_words..(rhs_slot as usize + 1) * loan_words]);
                    cur[place.local as usize * loan_words..(place.local as usize + 1) * loan_words].copy_from_slice(tmp);
                    if tmp.iter().any(|&w| w != 0) {
                        mark_touched(place.local, touched, touched_mark, epoch);
                    }
                } else {
                    cur[place.local as usize * loan_words..(place.local as usize + 1) * loan_words].fill(0);
                }
                if let Some(derived) = reborrows.get(place.local as usize)
                    && !derived.is_empty()
                {
                    for &slot in touched.iter() {
                        let d = &mut cur[slot as usize * loan_words..(slot as usize + 1) * loan_words];
                        for &loan in derived {
                            bit_clear(d, loan);
                        }
                    }
                }
            } else if rhs_slot != NONE && (rhs_slot as usize) < num_slots {
                tmp.copy_from_slice(&cur[rhs_slot as usize * loan_words..(rhs_slot as usize + 1) * loan_words]);
                if tmp.iter().any(|&w| w != 0) {
                    let d = &mut cur[place.local as usize * loan_words..(place.local as usize + 1) * loan_words];
                    bits_or(d, tmp);
                    mark_touched(place.local, touched, touched_mark, epoch);
                }
            }
        }
        Op::StorageDead { local, .. } => {
            if let Some(derived) = reborrows.get(local as usize)
                && !derived.is_empty()
            {
                for &slot in touched.iter() {
                    let d = &mut cur[slot as usize * loan_words..(slot as usize + 1) * loan_words];
                    for &loan in derived {
                        bit_clear(d, loan);
                    }
                }
            }
        }
        _ => {}
    }
}

fn has_conflicting_loan(active: &[u64], loans: &[Loan], place: &Place, is_write: bool, exclude: Option<u32>) -> bool {
    for (wi, &word) in active.iter().enumerate() {
        let mut w = word;
        while w != 0 {
            let tz = w.trailing_zeros() as usize;
            let lid = (wi << 6) + tz;
            if lid < loans.len() && Some(lid as u32) != exclude {
                let loan = &loans[lid];
                if !loan.two_phase && (is_write || loan.mutable) && places_conflict(&loan.place, place) {
                    return true;
                }
            }
            w &= w - 1;
        }
    }
    false
}

fn has_conflicting_mut_loan(active: &[u64], loans: &[Loan], place: &Place, exclude: Option<u32>) -> bool {
    for (wi, &word) in active.iter().enumerate() {
        let mut w = word;
        while w != 0 {
            let tz = w.trailing_zeros() as usize;
            let lid = (wi << 6) + tz;
            if lid < loans.len() && Some(lid as u32) != exclude {
                let loan = &loans[lid];
                if loan.mutable && !loan.two_phase && places_conflict(&loan.place, place) {
                    return true;
                }
            }
            w &= w - 1;
        }
    }
    false
}

fn local_name<'a>(world: &'a World, t: &Typeck, local: u32) -> &'a str {
    t.locals.get(local as usize).map(|l| world.syms.str(l.name)).unwrap_or("<local>")
}

fn push_err(
    errors: &mut Vec<BorrowError>,
    seen: &mut Vec<(BorrowErrorKind, u32)>,
    kind: BorrowErrorKind,
    def: u32,
    span: u32,
    message: String,
) {
    if seen.iter().any(|&(k, s)| k == kind && s == span) {
        return;
    }
    seen.push((kind, span));
    errors.push(BorrowError { kind, def, span, message });
}

fn resolve_body_block(src: Src<'_>, t: &Typeck, body_root: u32) -> u32 {
    if (body_root as usize) < src.ast.kind.len() && src.kind(body_root) == N::ItemFn {
        for c in src.children(body_root) {
            if src.kind(c) == N::Block {
                return c;
            }
        }
    }
    if (body_root as usize) < src.ast.kind.len() {
        body_root
    } else {
        t.body
    }
}

fn collect_mut_ref_borrow_params(world: &World, t: &Typeck, params: &[u32]) -> Vec<u32> {
    let mut out = Vec::new();
    for &p in params {
        if let Some(loc) = t.locals.get(p as usize)
            && !loc.ty.is_none()
            && world.tys.kind(loc.ty) == K::RefMut
            && ty_may_contain_borrow(world, world.tys.inner(loc.ty), 0)
        {
            out.push(p);
        }
    }
    out
}

pub(crate) fn closure_move_from_shared(world: &World, src: Src<'_>, t: &Typeck, body: u32) -> Option<u32> {
    let cache = CopyCache::new(world);
    let mut builder = Builder::new(world, src, None, t, &cache, t.def, Vec::new());
    builder.lower_expr_value(body, None);
    for block in &builder.blocks {
        for op in &block.ops {
            if let Op::Move { node, place } = *op
                && place.slice() == [Proj::Deref]
                && let Some(local) = t.locals.get(place.local as usize)
                && !local.ty.is_none()
                && world.tys.kind(local.ty) == K::Ref
            {
                return Some(node);
            }
        }
    }
    None
}

pub(crate) fn closure_field_moves(world: &World, src: Src<'_>, t: &Typeck, body: u32) -> Vec<(u32, Vec<u32>)> {
    let cache = CopyCache::new(world);
    let mut builder = Builder::new(world, src, None, t, &cache, t.def, Vec::new());
    if src.kind(body) == N::Block {
        builder.lower_block(body, true);
    } else {
        builder.lower_expr_value(body, None);
    }
    let mut moves = Vec::new();
    for block in builder.blocks {
        for op in block.ops {
            if let Op::Move { place, .. } = op
                && !place.slice().is_empty()
                && let Some(path) = place
                    .slice()
                    .iter()
                    .map(|p| match p {
                        Proj::Field(index) => Some(*index),
                        _ => None,
                    })
                    .collect::<Option<Vec<_>>>()
            {
                moves.push((place.local, path));
            }
        }
    }
    moves
}

#[allow(clippy::too_many_arguments)]
fn check_closure_body(
    world: &World,
    src: Src<'_>,
    crate_files: Option<&CrateFiles<'_>>,
    t: &Typeck,
    copy_cache: &CopyCache,
    cid: u32,
    body: u32,
    errors: &mut Vec<BorrowError>,
) {
    let Some(info) = world.closures.get(cid as usize) else {
        return;
    };
    let mut param_locals = Vec::new();
    for &pnode in &info.param_nodes {
        collect_param_locals(src, t, pnode, &mut param_locals);
    }
    let mut_ref_params = collect_mut_ref_borrow_params(world, t, &param_locals);
    let captured_locals: Vec<u32> = info
        .captures
        .iter()
        .map(|c| t.capture_field(src, c.local).map_or(c.local, |(root, _)| root))
        .collect();
    for &cap in &captured_locals {
        param_locals.push(cap);
    }
    let mut builder = Builder::new(world, src, crate_files, t, copy_cache, t.def, captured_locals);
    let tail_slot = if src.kind(body) == N::Block {
        builder.lower_block(body, true)
    } else {
        builder.lower_expr_value(body, None)
    };
    if tail_slot != NONE {
        builder.push_op(Op::ReturnVal {
            slot: tail_slot,
            node: body,
        });
    }
    builder.terminate(Term::Return);
    let nested = std::mem::take(&mut builder.nested_closures);
    analyze_cfg(
        world,
        t,
        &builder.blocks,
        &builder.loans,
        builder.next_slot as usize,
        &param_locals,
        &mut_ref_params,
        errors,
    );
    for (ncid, nbody) in nested {
        check_closure_body(world, src, crate_files, t, copy_cache, ncid, nbody, errors);
    }
}

pub(crate) fn closure_local_moves(world: &World, src: Src<'_>, t: &Typeck, body: u32) -> Vec<u32> {
    let cache = CopyCache::new(world);
    let mut builder = Builder::new(world, src, None, t, &cache, t.def, Vec::new());
    if src.kind(body) == N::Block {
        builder.lower_block(body, true);
    } else {
        builder.lower_expr_value(body, None);
    }
    let mut moves = Vec::new();
    for block in builder.blocks {
        for op in block.ops {
            if let Op::Move { place, .. } = op
                && place.proj_len == 0
            {
                moves.push(place.local);
            }
        }
    }
    moves
}

fn extends_element_refs(world: &World, src: Src<'_>, t: &Typeck, expr: u32) -> bool {
    let Res::Def(def) = t.res(expr) else {
        return false;
    };
    if world.name(def) != "extend" || src.kind(expr) != N::ExprMethod {
        return false;
    }
    let children = src.children(expr);
    let [receiver, .., argument] = &children[..] else {
        return false;
    };
    let recv = t.ty(*receiver);
    let arg = t.ty(*argument);
    if recv.is_none() || arg.is_none() || world.tys.kind(recv) != K::Adt || world.tys.kind(arg) != K::Ref {
        return false;
    }
    let vec = world.tys.a(recv);
    if world.path_small(vec) != "alloc::vec::Vec" {
        return false;
    }
    let source = world.tys.inner(arg);
    let item = match world.tys.kind(source) {
        K::Slice | K::Array => world.tys.inner(source),
        K::Adt if world.tys.a(source) == vec && !world.tys.args_of(source).is_empty() => world.tys.arg(source, 0),
        _ => return false,
    };
    world
        .tys
        .args_of(recv)
        .first()
        .is_some_and(|&elem| world.tys.kind(elem) == K::Ref && world.tys.inner(elem) == item)
}

pub(crate) fn check_slice_borrow_conflicts(world: &World, src: Src<'_>, t: &Typeck) -> crate::R<()> {
    let cached_sort = t.res.iter().any(|&res| {
        let Res::Def(def) = res else { return false };
        world.name(def) == "sort_by_cached_key" && world.inherent_receiver_in(def, "alloc") == Some(nanorust_export::schema::Ty::Slice)
    });
    let splits_slice = t.res.iter().any(|&res| {
        let Res::Def(def) = res else {
            return false;
        };
        matches!(world.name(def), "split_at_mut" | "split_at_mut_checked") && world.path_small(def).starts_with("core::slice::")
    });
    let extends_refs = (0..t.res.len()).any(|i| extends_element_refs(world, src, t, t.base + i as u32));
    if (splits_slice || extends_refs || cached_sort)
        && let Some(err) = check_body(world, src, t, t.body).into_iter().find(|err| {
            err.kind == BorrowErrorKind::ConflictingBorrow
                || (extends_refs && err.kind == BorrowErrorKind::DanglingLocalRef)
                || (cached_sort && err.kind == BorrowErrorKind::UseAfterMove)
        })
    {
        return crate::type_error(err.message, err.span);
    }
    Ok(())
}

pub fn check_body(world: &World, src: Src<'_>, t: &Typeck, body_root: u32) -> Vec<BorrowError> {
    let copy_cache = CopyCache::new(world);
    check_body_with_cache(world, src, None, t, body_root, &copy_cache)
}

fn check_body_with_cache(
    world: &World,
    src: Src<'_>,
    crate_files: Option<&CrateFiles<'_>>,
    t: &Typeck,
    body_root: u32,
    copy_cache: &CopyCache,
) -> Vec<BorrowError> {
    let block = resolve_body_block(src, t, body_root);
    let mut param_locals = Vec::new();
    for &pnode in &t.params {
        collect_param_locals(src, t, pnode, &mut param_locals);
    }
    let mut_ref_params = collect_mut_ref_borrow_params(world, t, &param_locals);
    let mut builder = Builder::new(world, src, crate_files, t, copy_cache, t.def, Vec::new());
    let tail_slot = if (block as usize) < src.ast.kind.len() && src.kind(block) == N::Block {
        builder.lower_block(block, true)
    } else {
        builder.lower_expr_value(block, None)
    };
    if tail_slot != NONE {
        builder.push_op(Op::ReturnVal {
            slot: tail_slot,
            node: block,
        });
    }
    builder.terminate(Term::Return);
    let nested = std::mem::take(&mut builder.nested_closures);
    let mut errors = Vec::new();
    analyze_cfg(
        world,
        t,
        &builder.blocks,
        &builder.loans,
        builder.next_slot as usize,
        &param_locals,
        &mut_ref_params,
        &mut errors,
    );
    for (cid, cbody) in nested {
        check_closure_body(world, src, crate_files, t, copy_cache, cid, cbody, &mut errors);
    }
    errors
}

pub fn check_world_bodies(world: &World, files: &[SourceFile], checked: &[Typeck]) -> Vec<BorrowError> {
    let copy_cache = CopyCache::new(world);
    let mut def_file = std::collections::BTreeMap::new();
    for t in checked {
        def_file.insert(t.def, t.file);
    }
    let crate_files = CrateFiles { files, def_file };
    let mut order: Vec<usize> = (0..checked.len()).collect();
    order.sort_by_key(|&i| checked[i].def);
    let mut all = Vec::new();
    for idx in order {
        let t = &checked[idx];
        let Some(sf) = files.get(t.file as usize) else {
            continue;
        };
        let mut errs = check_body_with_cache(world, sf.src(), Some(&crate_files), t, t.body, &copy_cache);
        all.append(&mut errs);
    }
    all
}

pub fn check_world_body_slots(world: &World, files: &[SourceFile], checked: &[Option<Typeck>]) -> Vec<BorrowError> {
    let copy_cache = CopyCache::new(world);
    let mut def_file = std::collections::BTreeMap::new();
    for t in checked.iter().flatten() {
        def_file.insert(t.def, t.file);
    }
    let crate_files = CrateFiles { files, def_file };
    let mut order: Vec<usize> = checked
        .iter()
        .enumerate()
        .filter_map(|(i, slot)| slot.as_ref().map(|_| i))
        .collect();
    order.sort_by_key(|&i| checked[i].as_ref().unwrap().def);
    let mut all = Vec::new();
    for idx in order {
        let t = checked[idx].as_ref().unwrap();
        let Some(sf) = files.get(t.file as usize) else {
            continue;
        };
        let mut errs = check_body_with_cache(world, sf.src(), Some(&crate_files), t, t.body, &copy_cache);
        all.append(&mut errs);
    }
    all
}
