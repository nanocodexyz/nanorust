use rustc_attr_ir::Linkage;
use rustc_data_structures::fingerprint::Fingerprint;
use rustc_data_structures::fx::{FxHashMap, FxHashSet};
use rustc_data_structures::stable_hash::{StableHash, StableHasher};
use rustc_hir::def::DefKind;
use rustc_hir::def_id::{CrateNum, DefId, DefIndex, DefPathHash, LOCAL_CRATE, LocalDefId};
use rustc_middle::mono::{CodegenUnit, CollectionMode, InstantiationMode, MonoItem, MonoItemData, MonoItemPartitions, Visibility};
use rustc_middle::ty::codec::{TyDecoder, TyEncoder};
use rustc_middle::ty::{self, Ty, TyCtxt};
use rustc_serialize::opaque::MemDecoder;
use rustc_serialize::opaque::mem_encoder::MemEncoder;
use rustc_serialize::{Decodable, Decoder, Encodable, Encoder};
use rustc_span::{AttrId, BlobDecoder, ByteSymbol, ExpnId, Span, SpanDecoder, SpanEncoder, Symbol, SyntaxContext};
use std::hash::{DefaultHasher, Hasher};
use std::path::PathBuf;
use std::sync::atomic::{AtomicBool, Ordering};

pub const MAGIC: &[u8; 16] = b"nanorust-mono-v3";
pub const PERSISTENT_EXTENSION: &str = "nanorust-mono";
pub const FILE_NAME: &str = "nanorust-mono.bin";
pub const FILE_BYTES_MAX: u64 = 1 << 31;
pub const CANARY_SKIPS_USES: &str = "mono-cache-skips-uses";

struct Enc<'tcx> {
    tcx: TyCtxt<'tcx>,
    bytes: MemEncoder,
    types: FxHashMap<Ty<'tcx>, usize>,
    predicates: FxHashMap<ty::PredicateKind<'tcx>, usize>,
    defs: Vec<DefPathHash>,
    slots: FxHashMap<DefId, u32>,
    failed: bool,
}

macro_rules! emit {
    ($($name:ident($ty:ty);)*) => {
        $(fn $name(&mut self, value: $ty) { self.bytes.$name(value) })*
    };
}

impl Encoder for Enc<'_> {
    emit! {
        emit_usize(usize);
        emit_u128(u128);
        emit_u64(u64);
        emit_u32(u32);
        emit_u16(u16);
        emit_u8(u8);
        emit_isize(isize);
        emit_i128(i128);
        emit_i64(i64);
        emit_i32(i32);
        emit_i16(i16);
        emit_raw_bytes(&[u8]);
    }
}

impl Enc<'_> {
    fn slot(&mut self, def_id: DefId) -> u32 {
        if let Some(slot) = self.slots.get(&def_id) {
            return *slot;
        }
        let slot = u32::try_from(self.defs.len()).expect("def table fits u32");
        self.defs.push(self.tcx.def_path_hash(def_id));
        self.slots.insert(def_id, slot);
        slot
    }
}

impl SpanEncoder for Enc<'_> {
    fn encode_span(&mut self, _span: Span) {
        self.failed = true;
    }

    fn encode_symbol(&mut self, symbol: Symbol) {
        self.emit_str(symbol.as_str());
    }

    fn encode_byte_symbol(&mut self, symbol: ByteSymbol) {
        self.emit_byte_str(symbol.as_byte_str());
    }

    fn encode_expn_id(&mut self, _expn_id: ExpnId) {
        self.failed = true;
    }

    fn encode_syntax_context(&mut self, _context: SyntaxContext) {
        self.failed = true;
    }

    fn encode_crate_num(&mut self, krate: CrateNum) {
        let slot = self.slot(krate.as_def_id());
        self.emit_u32(slot);
    }

    fn encode_def_index(&mut self, _index: DefIndex) {
        self.failed = true;
    }

    fn encode_def_id(&mut self, def_id: DefId) {
        let slot = self.slot(def_id);
        self.emit_u32(slot);
    }
}

impl<'tcx> TyEncoder<'tcx> for Enc<'tcx> {
    const CLEAR_CROSS_CRATE: bool = true;

    fn position(&self) -> usize {
        self.bytes.position()
    }

    fn type_shorthands(&mut self) -> &mut FxHashMap<Ty<'tcx>, usize> {
        &mut self.types
    }

    fn predicate_shorthands(&mut self) -> &mut FxHashMap<ty::PredicateKind<'tcx>, usize> {
        &mut self.predicates
    }

    fn encode_alloc_id(&mut self, _alloc_id: &rustc_middle::mir::interpret::AllocId) {
        self.failed = true;
    }
}

struct Dec<'a, 'tcx> {
    tcx: TyCtxt<'tcx>,
    bytes: MemDecoder<'a>,
    defs: &'a [DefId],
    types: FxHashMap<usize, Ty<'tcx>>,
}

macro_rules! read {
    ($($name:ident -> $ty:ty;)*) => {
        $(fn $name(&mut self) -> $ty { self.bytes.$name() })*
    };
}

impl Decoder for Dec<'_, '_> {
    read! {
        read_usize -> usize;
        read_u128 -> u128;
        read_u64 -> u64;
        read_u32 -> u32;
        read_u16 -> u16;
        read_u8 -> u8;
        read_isize -> isize;
        read_i128 -> i128;
        read_i64 -> i64;
        read_i32 -> i32;
        read_i16 -> i16;
    }

    fn read_raw_bytes(&mut self, length: usize) -> &[u8] {
        self.bytes.read_raw_bytes(length)
    }

    fn peek_byte(&self) -> u8 {
        self.bytes.peek_byte()
    }

    fn position(&self) -> usize {
        self.bytes.position()
    }
}

impl BlobDecoder for Dec<'_, '_> {
    fn decode_symbol(&mut self) -> Symbol {
        Symbol::intern(self.read_str())
    }

    fn decode_byte_symbol(&mut self) -> ByteSymbol {
        ByteSymbol::intern(self.read_byte_str())
    }

    fn decode_def_index(&mut self) -> DefIndex {
        unreachable!("the mono cache encodes no bare DefIndex")
    }

    fn decode_local_def_id(&mut self) -> LocalDefId {
        self.decode_def_id().expect_local()
    }
}

impl SpanDecoder for Dec<'_, '_> {
    fn decode_span(&mut self) -> Span {
        unreachable!("the mono cache encodes no spans")
    }

    fn decode_expn_id(&mut self) -> ExpnId {
        unreachable!("the mono cache encodes no expansions")
    }

    fn decode_syntax_context(&mut self) -> SyntaxContext {
        unreachable!("the mono cache encodes no syntax contexts")
    }

    fn decode_crate_num(&mut self) -> CrateNum {
        self.decode_def_id().krate
    }

    fn decode_def_id(&mut self) -> DefId {
        let slot = self.read_u32() as usize;
        self.defs[slot]
    }

    fn decode_attr_id(&mut self) -> AttrId {
        unreachable!("the mono cache encodes no attributes")
    }
}

impl<'tcx> rustc_type_ir::InternerDecoder for Dec<'_, 'tcx> {
    type Interner = TyCtxt<'tcx>;

    fn interner(&self) -> TyCtxt<'tcx> {
        self.tcx
    }
}

impl<'tcx> TyDecoder<'tcx> for Dec<'_, 'tcx> {
    const CLEAR_CROSS_CRATE: bool = true;

    fn cached_ty_for_shorthand<F>(&mut self, shorthand: usize, or_insert_with: F) -> Ty<'tcx>
    where
        F: FnOnce(&mut Self) -> Ty<'tcx>,
    {
        if let Some(ty) = self.types.get(&shorthand) {
            return *ty;
        }
        let ty = or_insert_with(self);
        self.types.insert(shorthand, ty);
        ty
    }

    fn with_position<F, R>(&mut self, position: usize, f: F) -> R
    where
        F: FnOnce(&mut Self) -> R,
    {
        let moved = self.bytes.split_at(position);
        let saved = std::mem::replace(&mut self.bytes, moved);
        let result = f(self);
        self.bytes = saved;
        result
    }

    fn decode_alloc_id(&mut self) -> rustc_middle::mir::interpret::AllocId {
        unreachable!("the mono cache encodes no allocations")
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct OwnerHashes {
    pub full: Fingerprint,
    pub interface: Fingerprint,
    pub body: Fingerprint,
}

pub struct Cache<'tcx> {
    pub session: u64,
    pub upstream: Vec<(u64, u128)>,
    pub owners: FxHashMap<DefPathHash, OwnerHashes>,
    pub items: Vec<MonoItem<'tcx>>,
    pub uses: Vec<Option<Fingerprint>>,
    pub item_owners: Vec<Option<DefPathHash>>,
    pub units: Vec<Unit>,
}

pub struct Unit {
    pub name: String,
    pub primary: bool,
    pub items: Vec<(u32, MonoItemData)>,
}

pub fn enabled() -> bool {
    std::env::var("NANORUST_MONO_CACHE").map_or(true, |value| value != "0")
}

pub fn active(tcx: TyCtxt<'_>) -> bool {
    old_path(tcx).is_some() || new_path(tcx).is_some()
}

pub fn session(tcx: TyCtxt<'_>) -> u64 {
    let mut hasher = DefaultHasher::new();
    hasher.write_u64(tcx.sess.opts.dep_tracking_hash(false).as_u64());
    hasher.write(tcx.sess.cfg_version.as_bytes());
    hasher.write(std::env::var("NANORUST_SPLIT_CGUS").unwrap_or_default().as_bytes());
    hasher.write_u8(u8::from(tcx.incr_comp_session.is_some()));
    let exports = tcx.with_stable_hashing_context(|mut hcx| {
        let mut stable = StableHasher::new();
        tcx.reachable_non_generics(LOCAL_CRATE).stable_hash(&mut hcx, &mut stable);
        stable.finish::<Fingerprint>()
    });
    hasher.write(&exports.to_le_bytes());
    hasher.finish()
}

fn persistent_path(tcx: TyCtxt<'_>) -> Option<PathBuf> {
    let directory = PathBuf::from(std::env::var_os("NANORUST_MONO_DIR")?);
    let stem = tcx.output_filenames(()).with_extension(PERSISTENT_EXTENSION);
    let name = stem.file_name()?.to_str()?;
    Some(directory.join(format!("{:016x}-{name}", tcx.stable_crate_id(LOCAL_CRATE).as_u64())))
}

fn linkage_code(linkage: Linkage) -> u8 {
    match linkage {
        Linkage::AvailableExternally => 0,
        Linkage::ExternalWeak => 1,
        Linkage::External => 2,
        Linkage::Internal => 3,
        Linkage::LinkOnceAny => 4,
        Linkage::LinkOnceODR => 5,
        Linkage::WeakAny => 6,
        Linkage::WeakODR => 7,
    }
}

fn linkage_of(code: u8) -> Option<Linkage> {
    Some(match code {
        0 => Linkage::AvailableExternally,
        1 => Linkage::ExternalWeak,
        2 => Linkage::External,
        3 => Linkage::Internal,
        4 => Linkage::LinkOnceAny,
        5 => Linkage::LinkOnceODR,
        6 => Linkage::WeakAny,
        7 => Linkage::WeakODR,
        _ => return None,
    })
}

fn visibility_code(visibility: Visibility) -> u8 {
    match visibility {
        Visibility::Default => 0,
        Visibility::Hidden => 1,
        Visibility::Protected => 2,
    }
}

fn visibility_of(code: u8) -> Option<Visibility> {
    Some(match code {
        0 => Visibility::Default,
        1 => Visibility::Hidden,
        2 => Visibility::Protected,
        _ => return None,
    })
}

fn emit_fingerprint(bytes: &mut MemEncoder, fingerprint: Fingerprint) {
    let (high, low) = fingerprint.split();
    bytes.emit_u64(high.as_u64());
    bytes.emit_u64(low.as_u64());
}

fn read_fingerprint(bytes: &mut MemDecoder<'_>) -> Fingerprint {
    let high = bytes.read_u64();
    let low = bytes.read_u64();
    Fingerprint::new(high, low)
}

pub fn upstream(tcx: TyCtxt<'_>) -> Vec<(u64, u128)> {
    let mut crates: Vec<(u64, u128)> = tcx
        .crates(())
        .iter()
        .map(|krate| (tcx.stable_crate_id(*krate).as_u64(), tcx.crate_hash(*krate).as_u128()))
        .collect();
    crates.sort_unstable();
    crates
}

fn full_fingerprint(info: &rustc_hir::OwnerInfo<'_>) -> Option<Fingerprint> {
    (info.nodes.opt_hash.is_some() && info.attrs.opt_hash.is_some()).then(|| info.fingerprint())
}

pub fn owner_hashes(tcx: TyCtxt<'_>, owner: LocalDefId) -> Option<OwnerHashes> {
    let info = tcx.lower_to_hir(owner).as_owner()?;
    let full = full_fingerprint(info);
    let function = matches!(tcx.def_kind(owner), DefKind::Fn | DefKind::AssocFn);
    let (interface, body) = tcx.with_stable_hashing_context(|mut hcx| {
        let mut interface = StableHasher::new();
        let mut body = StableHasher::new();
        hcx.while_hashing_spans(false, |hcx| {
            if function {
                let def_id = owner.to_def_id();
                tcx.fn_sig(def_id).stable_hash(hcx, &mut interface);
                tcx.generics_of(def_id).stable_hash(hcx, &mut interface);
                tcx.param_env(def_id).stable_hash(hcx, &mut interface);
                tcx.visibility(def_id).stable_hash(hcx, &mut interface);
                info.attrs.get(rustc_hir::ItemLocalId::ZERO).stable_hash(hcx, &mut interface);
                info.node().stable_hash(hcx, &mut body);
            } else {
                info.node().stable_hash(hcx, &mut interface);
                info.attrs.map.stable_hash(hcx, &mut interface);
            }
            info.nodes.bodies.stable_hash(hcx, &mut body);
        });
        (interface.finish::<Fingerprint>(), body.finish::<Fingerprint>())
    });
    Some(OwnerHashes {
        full: full.unwrap_or_else(|| interface.combine(body)),
        interface,
        body,
    })
}

fn owner_of(tcx: TyCtxt<'_>, item: &MonoItem<'_>) -> Option<LocalDefId> {
    let def_id = match item {
        MonoItem::Fn(instance) => instance.def_id(),
        MonoItem::Static(def_id) => *def_id,
        MonoItem::GlobalAsm(item_id) => item_id.owner_id.to_def_id(),
    };
    let local = def_id.as_local()?;
    Some(tcx.local_def_id_to_hir_id(local).owner.def_id)
}

fn item_fingerprint<'tcx>(tcx: TyCtxt<'tcx>, items: &[rustc_span::Spanned<MonoItem<'tcx>>]) -> Fingerprint {
    tcx.with_stable_hashing_context(|mut hcx| {
        items
            .iter()
            .map(|spanned| {
                let mut hasher = StableHasher::new();
                spanned.node.stable_hash(&mut hcx, &mut hasher);
                hasher.finish::<Fingerprint>()
            })
            .fold(Fingerprint::ZERO, Fingerprint::combine_commutative)
    })
}

pub fn uses<'tcx>(tcx: TyCtxt<'tcx>, item: &MonoItem<'tcx>) -> Option<Fingerprint> {
    let MonoItem::Fn(instance) = item else { return None };
    let skips = std::env::var("NANORUST_CANARY").is_ok_and(|name| name == CANARY_SKIPS_USES);
    let (used, mentioned) = tcx.items_of_instance((*instance, CollectionMode::UsedItems)).ok()?;
    if skips {
        return Some(Fingerprint::ZERO);
    }
    let mode = match item.instantiation_mode(tcx) {
        InstantiationMode::LocalCopy => 0,
        InstantiationMode::GloballyShared { may_conflict: false } => 1,
        InstantiationMode::GloballyShared { may_conflict: true } => 2,
    };
    let references = item_fingerprint(tcx, used).combine(item_fingerprint(tcx, mentioned));
    Some(references.combine(Fingerprint::new(mode, 0)))
}

fn checksum(bytes: &[u8]) -> u64 {
    let mut hasher = DefaultHasher::new();
    hasher.write(bytes);
    hasher.finish()
}

fn old_path(tcx: TyCtxt<'_>) -> Option<PathBuf> {
    match tcx.incr_comp_session {
        Some(session) => session.old_session_directory.as_deref().map(|directory| directory.join(FILE_NAME)),
        None => persistent_path(tcx),
    }
}

fn new_path(tcx: TyCtxt<'_>) -> Option<PathBuf> {
    match tcx.incr_comp_session {
        Some(session) => Some(session.new_session_directory.join(FILE_NAME)),
        None => persistent_path(tcx),
    }
}

pub enum LoadOutcome<'tcx> {
    Matched(Cache<'tcx>),
    UpstreamChanged,
    Miss(&'static str),
}

pub fn load_matching<'tcx>(tcx: TyCtxt<'tcx>, expected_session: u64, expected_upstream: &[(u64, u128)]) -> LoadOutcome<'tcx> {
    if !enabled() {
        return LoadOutcome::Miss("disabled");
    }
    let Some(path) = old_path(tcx) else {
        return LoadOutcome::Miss("no previous session");
    };
    let Ok(metadata) = std::fs::metadata(&path) else {
        return LoadOutcome::Miss("no cache in the previous session");
    };
    if metadata.len() > FILE_BYTES_MAX {
        return LoadOutcome::Miss("cache too large");
    }
    let Ok(file) = std::fs::read(&path) else {
        return LoadOutcome::Miss("cache unreadable");
    };
    decode_matching(tcx, &file, expected_session, expected_upstream)
}

fn decode_matching<'tcx>(tcx: TyCtxt<'tcx>, file: &[u8], expected_session: u64, expected_upstream: &[(u64, u128)]) -> LoadOutcome<'tcx> {
    if file.len() < MAGIC.len() + 8 || &file[..MAGIC.len()] != MAGIC {
        return LoadOutcome::Miss("not a mono cache");
    }
    let Ok(sum_bytes) = file[MAGIC.len()..MAGIC.len() + 8].try_into() else {
        return LoadOutcome::Miss("short");
    };
    let sum = u64::from_le_bytes(sum_bytes);
    let rest = &file[MAGIC.len() + 8..];
    if checksum(rest) != sum {
        return LoadOutcome::Miss("checksum mismatch");
    }
    let Ok(mut meta) = MemDecoder::new(rest, 0) else {
        return LoadOutcome::Miss("short");
    };
    let session = meta.read_u64();
    if session != expected_session {
        return LoadOutcome::Miss("compiler, options or reachable exports changed");
    }
    let upstream_count = meta.read_usize();
    let upstream: Vec<(u64, u128)> = (0..upstream_count).map(|_| (meta.read_u64(), meta.read_u128())).collect();
    if upstream != expected_upstream {
        return LoadOutcome::UpstreamChanged;
    }
    match decode_rest(tcx, rest, &mut meta, session, upstream) {
        Ok(cache) => LoadOutcome::Matched(cache),
        Err(reason) => LoadOutcome::Miss(reason),
    }
}

fn decode_rest<'tcx>(
    tcx: TyCtxt<'tcx>,
    rest: &[u8],
    meta: &mut MemDecoder<'_>,
    session: u64,
    upstream: Vec<(u64, u128)>,
) -> Result<Cache<'tcx>, &'static str> {
    let owner_count = meta.read_usize();
    let mut owners = FxHashMap::default();
    for _ in 0..owner_count {
        let owner = DefPathHash(read_fingerprint(meta));
        let full = read_fingerprint(meta);
        let interface = read_fingerprint(meta);
        let body = read_fingerprint(meta);
        owners.insert(owner, OwnerHashes { full, interface, body });
    }
    let def_count = meta.read_usize();
    let mut defs = Vec::with_capacity(def_count);
    for _ in 0..def_count {
        let hash = DefPathHash(read_fingerprint(meta));
        defs.push(tcx.def_path_hash_to_def_id(hash).ok_or("a cached definition no longer exists")?);
    }
    let item_count = meta.read_usize();
    let mut uses = Vec::with_capacity(item_count);
    let mut item_owners = Vec::with_capacity(item_count);
    for _ in 0..item_count {
        let flags = meta.read_u8();
        uses.push(if flags & 1 == 1 { Some(read_fingerprint(meta)) } else { None });
        item_owners.push(if flags & 2 == 2 {
            Some(DefPathHash(read_fingerprint(meta)))
        } else {
            None
        });
    }
    let unit_count = meta.read_usize();
    let mut units = Vec::with_capacity(unit_count);
    for _ in 0..unit_count {
        let name = meta.read_str().to_string();
        let primary = meta.read_u8() == 1;
        let count = meta.read_usize();
        let mut items = Vec::with_capacity(count);
        for _ in 0..count {
            let index = meta.read_u32();
            let inlined = meta.read_u8() == 1;
            let linkage = linkage_of(meta.read_u8()).ok_or("bad linkage")?;
            let visibility = visibility_of(meta.read_u8()).ok_or("bad visibility")?;
            let size_estimate = meta.read_usize();
            if index as usize >= item_count {
                return Err("bad item index");
            }
            items.push((
                index,
                MonoItemData {
                    inlined,
                    linkage,
                    visibility,
                    size_estimate,
                },
            ));
        }
        units.push(Unit { name, primary, items });
    }
    let body_start = meta.read_usize();
    let body = rest.get(body_start..).ok_or("bad body offset")?;
    let mut decoder = Dec {
        tcx,
        bytes: MemDecoder::new(body, 0).map_err(|_| "short")?,
        defs: &defs,
        types: FxHashMap::default(),
    };
    let items: Vec<MonoItem<'tcx>> = (0..item_count).map(|_| MonoItem::decode(&mut decoder)).collect();
    Ok(Cache {
        session,
        upstream,
        owners,
        items,
        uses,
        item_owners,
        units,
    })
}

pub fn store<'tcx>(tcx: TyCtxt<'tcx>, cache: &Cache<'tcx>) {
    if !enabled() {
        return;
    }
    let Some(path) = new_path(tcx) else { return };
    let Some(bytes) = encode(tcx, cache) else {
        if std::env::var_os("NANORUST_MONO_CACHE_LOG").is_some() {
            eprintln!("nanorust: mono cache not stored: an item does not encode");
        }
        return;
    };
    let temporary = path.with_extension("tmp");
    if std::fs::write(&temporary, &bytes).is_ok() {
        let _ = std::fs::rename(&temporary, &path);
    } else {
        let _ = std::fs::remove_file(&temporary);
    }
}

fn encode<'tcx>(tcx: TyCtxt<'tcx>, cache: &Cache<'tcx>) -> Option<Vec<u8>> {
    let mut body = Enc {
        tcx,
        bytes: MemEncoder::new(),
        types: FxHashMap::default(),
        predicates: FxHashMap::default(),
        defs: Vec::new(),
        slots: FxHashMap::default(),
        failed: false,
    };
    for item in &cache.items {
        item.encode(&mut body);
        if body.failed {
            if std::env::var_os("NANORUST_MONO_CACHE_LOG").is_some() {
                eprintln!("nanorust: mono cache cannot encode {item:?}");
            }
            return None;
        }
    }
    let Enc {
        bytes: body_bytes, defs, ..
    } = body;
    let body_bytes = body_bytes.finish();
    let mut meta = MemEncoder::new();
    meta.emit_u64(cache.session);
    meta.emit_usize(cache.upstream.len());
    for (krate, hash) in &cache.upstream {
        meta.emit_u64(*krate);
        meta.emit_u128(*hash);
    }
    let mut owners: Vec<(&DefPathHash, &OwnerHashes)> = cache.owners.iter().collect();
    owners.sort_unstable_by_key(|(owner, _)| **owner);
    meta.emit_usize(owners.len());
    for (owner, hashes) in owners {
        emit_fingerprint(&mut meta, owner.0);
        emit_fingerprint(&mut meta, hashes.full);
        emit_fingerprint(&mut meta, hashes.interface);
        emit_fingerprint(&mut meta, hashes.body);
    }
    meta.emit_usize(defs.len());
    for hash in &defs {
        emit_fingerprint(&mut meta, hash.0);
    }
    meta.emit_usize(cache.items.len());
    for (uses, owner) in cache.uses.iter().zip(&cache.item_owners) {
        meta.emit_u8(u8::from(uses.is_some()) | (u8::from(owner.is_some()) << 1));
        if let Some(fingerprint) = uses {
            emit_fingerprint(&mut meta, *fingerprint);
        }
        if let Some(owner) = owner {
            emit_fingerprint(&mut meta, owner.0);
        }
    }
    meta.emit_usize(cache.units.len());
    for unit in &cache.units {
        meta.emit_str(&unit.name);
        meta.emit_u8(u8::from(unit.primary));
        meta.emit_usize(unit.items.len());
        for (index, data) in &unit.items {
            meta.emit_u32(*index);
            meta.emit_u8(u8::from(data.inlined));
            meta.emit_u8(linkage_code(data.linkage));
            meta.emit_u8(visibility_code(data.visibility));
            meta.emit_usize(data.size_estimate);
        }
    }
    let mut rest = meta.finish();
    let body_start = rest.len() + 10;
    let mut tail = MemEncoder::new();
    tail.emit_usize(body_start);
    let tail = tail.finish();
    let padded = body_start - rest.len() - tail.len();
    rest.extend_from_slice(&tail);
    rest.extend(std::iter::repeat_n(0u8, padded));
    assert_eq!(rest.len(), body_start);
    rest.extend_from_slice(&body_bytes);
    rest.extend_from_slice(rustc_serialize::opaque::MAGIC_END_BYTES);
    let mut file = Vec::with_capacity(MAGIC.len() + 8 + rest.len());
    file.extend_from_slice(MAGIC);
    file.extend_from_slice(&checksum(&rest).to_le_bytes());
    file.extend_from_slice(&rest);
    Some(file)
}

pub fn current_owners(tcx: TyCtxt<'_>, previous: Option<&FxHashMap<DefPathHash, OwnerHashes>>) -> FxHashMap<DefPathHash, OwnerHashes> {
    let mut owners = FxHashMap::default();
    for owner in tcx.hir_crate_items(()).owners() {
        let hash = tcx.def_path_hash(owner.to_def_id());
        let Some(info) = tcx.lower_to_hir(owner.def_id).as_owner() else {
            continue;
        };
        if let Some(full) = full_fingerprint(info)
            && let Some(seen) = previous.and_then(|previous| previous.get(&hash))
            && seen.full == full
        {
            owners.insert(hash, *seen);
            continue;
        }
        if let Some(hashes) = owner_hashes(tcx, owner.def_id) {
            owners.insert(hash, hashes);
        }
    }
    owners
}

fn edited_item(cache: &Cache<'_>, index: usize, edited: &FxHashSet<DefPathHash>) -> bool {
    cache.item_owners[index].is_some_and(|owner| edited.contains(&owner))
}

pub fn refreshed<'tcx>(
    tcx: TyCtxt<'tcx>,
    mut cache: Cache<'tcx>,
    owners: FxHashMap<DefPathHash, OwnerHashes>,
    edited: &FxHashSet<DefPathHash>,
) -> Cache<'tcx> {
    if !edited.is_empty() {
        let sizes: FxHashMap<u32, usize> = (0..cache.items.len())
            .filter(|index| edited_item(&cache, *index, edited))
            .filter_map(|index| match cache.items[index] {
                MonoItem::Fn(instance) => Some((index as u32, tcx.size_estimate(instance))),
                _ => None,
            })
            .collect();
        for unit in &mut cache.units {
            for (index, data) in &mut unit.items {
                if let Some(size) = sizes.get(index) {
                    data.size_estimate = *size;
                }
            }
        }
    }
    cache.owners = owners;
    cache
}

pub fn from_partitions_with<'tcx>(
    tcx: TyCtxt<'tcx>,
    partitions: &MonoItemPartitions<'tcx>,
    owners: FxHashMap<DefPathHash, OwnerHashes>,
    session_hash: u64,
    upstream_crates: Vec<(u64, u128)>,
) -> Cache<'tcx> {
    let mut index: FxHashMap<MonoItem<'tcx>, u32> = FxHashMap::default();
    let mut items: Vec<MonoItem<'tcx>> = Vec::new();
    let mut units = Vec::with_capacity(partitions.codegen_units.len());
    for cgu in partitions.codegen_units {
        let mut members = Vec::with_capacity(cgu.items().len());
        for (item, data) in cgu.items().iter().map(|(item, data)| (*item, *data)) {
            let slot = *index.entry(item).or_insert_with(|| {
                items.push(item);
                u32::try_from(items.len() - 1).expect("item count fits u32")
            });
            members.push((slot, data));
        }
        units.push(Unit {
            name: cgu.name().as_str().to_string(),
            primary: cgu.is_primary(),
            items: members,
        });
    }
    let uses = if items.len() >= 32 {
        let indices: Vec<usize> = (0..items.len()).collect();
        let items_ref = &items;
        rustc_data_structures::sync::par_map(indices, |idx| uses(tcx, &items_ref[idx]))
    } else {
        items.iter().map(|item| uses(tcx, item)).collect()
    };
    let item_owners = items
        .iter()
        .map(|item| owner_of(tcx, item).map(|owner| tcx.def_path_hash(owner.to_def_id())))
        .collect();
    Cache {
        session: session_hash,
        upstream: upstream_crates,
        owners,
        items,
        uses,
        item_owners,
        units,
    }
}

pub enum Verdict {
    Reuse(FxHashSet<DefPathHash>),
    Recompute(&'static str),
}

pub fn judge<'tcx>(tcx: TyCtxt<'tcx>, cache: &Cache<'tcx>, owners: &FxHashMap<DefPathHash, OwnerHashes>) -> Verdict {
    if cache.session != session(tcx) {
        return Verdict::Recompute("compiler, options or reachable exports changed");
    }
    if cache.upstream != upstream(tcx) {
        return Verdict::Recompute("upstream crates changed");
    }
    if cache.owners.len() != owners.len() {
        return Verdict::Recompute("items added or removed");
    }
    let mut edited = FxHashSet::default();
    for (hash, now) in owners {
        let Some(before) = cache.owners.get(hash) else {
            return Verdict::Recompute("items added or removed");
        };
        if before.full == now.full || before.body == now.body && before.interface == now.interface {
            continue;
        }
        if before.interface != now.interface {
            if std::env::var_os("NANORUST_MONO_CACHE_LOG").is_some()
                && let Some(def_id) = tcx.def_path_hash_to_def_id(*hash)
            {
                eprintln!("nanorust: mono cache: interface of {} changed", tcx.def_path_str(def_id));
            }
            return Verdict::Recompute("an item's interface changed");
        }
        let Some(def_id) = tcx.def_path_hash_to_def_id(*hash).and_then(|def_id| def_id.as_local()) else {
            return Verdict::Recompute("items added or removed");
        };
        if !matches!(tcx.def_kind(def_id), DefKind::Fn | DefKind::AssocFn) {
            return Verdict::Recompute("a body other than a function's changed");
        }
        edited.insert(*hash);
    }
    if edited.is_empty() {
        return Verdict::Reuse(edited);
    }
    let changed = AtomicBool::new(false);
    rustc_data_structures::sync::par_range(0..cache.items.len(), |index| {
        let item = &cache.items[index];
        let before = cache.uses[index];
        if matches!(item, MonoItem::Fn(_)) && !changed.load(Ordering::Relaxed) && (before.is_none() || uses(tcx, item) != before) {
            changed.store(true, Ordering::Relaxed);
        }
    });
    if changed.into_inner() {
        return Verdict::Recompute("function references or instantiation mode changed");
    }
    Verdict::Reuse(edited)
}

pub fn partitions<'tcx>(tcx: TyCtxt<'tcx>, cache: &Cache<'tcx>, edited: &FxHashSet<DefPathHash>) -> MonoItemPartitions<'tcx> {
    let mut units: Vec<CodegenUnit<'tcx>> = Vec::with_capacity(cache.units.len());
    for unit in &cache.units {
        let name = Symbol::intern(&unit.name);
        let mut cgu = CodegenUnit::new(name);
        cgu.set_symbol_name(Symbol::intern(&rustc_symbol_mangling::mangle_cgu(
            tcx,
            LOCAL_CRATE,
            rustc_data_structures::either::Either::Right(name.as_str()),
        )));
        for (index, data) in &unit.items {
            let item = cache.items[*index as usize];
            let mut data = *data;
            if let MonoItem::Fn(instance) = item
                && edited_item(cache, *index as usize, edited)
            {
                data.size_estimate = tcx.size_estimate(instance);
            }
            cgu.items_mut().insert(item, data);
        }
        if unit.primary {
            cgu.make_primary();
        }
        cgu.compute_size_estimate();
        units.push(cgu);
    }
    units.sort_by(|left, right| left.name().as_str().cmp(right.name().as_str()));
    let all: rustc_hir::def_id::DefIdSet = cache
        .items
        .iter()
        .filter_map(|item| match item {
            MonoItem::Fn(instance) => Some(instance.def_id()),
            MonoItem::Static(def_id) => Some(*def_id),
            MonoItem::GlobalAsm(_) => None,
        })
        .collect();
    MonoItemPartitions {
        codegen_units: tcx.arena.alloc_from_iter(units),
        all_mono_items: tcx.arena.alloc(all),
    }
}
