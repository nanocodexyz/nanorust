use rustc_attr_ir::Linkage;
use rustc_data_structures::either::Either;
use rustc_hir::def_id::{DefId, LOCAL_CRATE};
use rustc_middle::mono::{CodegenUnit, MonoItem, MonoItemData, MonoItemPartitions, Visibility};
use rustc_middle::ty::TyCtxt;
use rustc_middle::ty::print::characteristic_def_id_of_type;
use rustc_middle::util::Providers;
use rustc_span::Symbol;
use std::hash::{DefaultHasher, Hash, Hasher};
use std::sync::OnceLock;

pub const SPLIT_ROOTS_MIN: usize = 4096;
pub const BUCKET_ROOTS_TARGET: usize = 1024;
pub const BUCKETS_MAX: usize = 64;

type Partition = for<'tcx> fn(TyCtxt<'tcx>, ()) -> MonoItemPartitions<'tcx>;

static RUSTC_PARTITION: OnceLock<Partition> = OnceLock::new();

pub fn provide(providers: &mut Providers) {
    let _ = RUSTC_PARTITION.set(providers.queries.collect_and_partition_mono_items);
    providers.queries.collect_and_partition_mono_items = partition;
}

pub const FORCE_BUCKETS_MAX: usize = 4;
pub const CANARY_KEEPS_INTERNAL: &str = "cgu-split-keeps-internal";

#[derive(Clone, Copy, PartialEq, Eq)]
enum Mode {
    Large,
    Force,
}

impl Mode {
    fn of(tcx: TyCtxt<'_>) -> Option<Mode> {
        tcx.sess.opts.incremental.as_ref()?;
        match std::env::var("NANORUST_SPLIT_CGUS").as_deref() {
            Ok("0") => None,
            Ok("force") => Some(Mode::Force),
            _ => Some(Mode::Large),
        }
    }

    fn roots_min(self) -> usize {
        match self {
            Mode::Large => SPLIT_ROOTS_MIN,
            Mode::Force => 2,
        }
    }

    fn bucket_count(self, roots: usize) -> usize {
        assert!(roots >= self.roots_min());
        match self {
            Mode::Large => roots.div_ceil(BUCKET_ROOTS_TARGET).next_power_of_two().min(BUCKETS_MAX),
            Mode::Force => roots.min(FORCE_BUCKETS_MAX),
        }
    }
}

fn roots(cgu: &CodegenUnit<'_>) -> usize {
    cgu.items().values().filter(|data| !data.inlined).count()
}

fn partition<'tcx>(tcx: TyCtxt<'tcx>, key: ()) -> MonoItemPartitions<'tcx> {
    if !crate::monocache::enabled() || !crate::monocache::active(tcx) {
        return split_partition(tcx, key);
    }
    let clock = std::time::Instant::now();
    let log = std::env::var_os("NANORUST_MONO_CACHE_LOG").is_some();
    let (expected_session, expected_upstream, outcome) = tcx.dep_graph.with_ignore(|| {
        let sess = crate::monocache::session(tcx);
        let up = crate::monocache::upstream(tcx);
        let outcome = crate::monocache::load_matching(tcx, sess, &up);
        (sess, up, outcome)
    });
    let loaded = clock.elapsed();
    let cache = match outcome {
        crate::monocache::LoadOutcome::Matched(cache) => Some(cache),
        crate::monocache::LoadOutcome::UpstreamChanged => {
            if log {
                eprintln!("nanorust: mono cache skipped: upstream crates changed ({}ms)", loaded.as_millis());
            }
            return split_partition(tcx, key);
        }
        crate::monocache::LoadOutcome::Miss(reason) => {
            if log {
                eprintln!("nanorust: mono cache not loaded: {reason}");
            }
            None
        }
    };
    let owners = tcx
        .dep_graph
        .with_ignore(|| crate::monocache::current_owners(tcx, cache.as_ref().map(|cache| &cache.owners)));
    let hashed = clock.elapsed();
    if let Some(cache) = cache {
        let verdict = tcx.dep_graph.with_ignore(|| crate::monocache::judge(tcx, &cache, &owners));
        let decided = clock.elapsed();
        match verdict {
            crate::monocache::Verdict::Reuse(edited) => {
                let partitions = crate::monocache::partitions(tcx, &cache, &edited);
                let judged = clock.elapsed();
                tcx.dep_graph.with_ignore(|| {
                    let next = crate::monocache::refreshed(tcx, cache, owners, &edited);
                    crate::monocache::store(tcx, &next);
                });
                if log {
                    eprintln!(
                        "nanorust: mono cache reused ({} edited functions): loaded {}ms, owners {}ms, judged {}ms, built {}ms, stored {}ms",
                        edited.len(),
                        loaded.as_millis(),
                        hashed.as_millis(),
                        decided.as_millis(),
                        judged.as_millis(),
                        clock.elapsed().as_millis()
                    );
                }
                return partitions;
            }
            crate::monocache::Verdict::Recompute(reason) => {
                if log {
                    eprintln!("nanorust: mono cache recomputed: {reason}");
                }
            }
        }
    }
    let partitions = split_partition(tcx, key);
    let collected = clock.elapsed();
    tcx.dep_graph.with_ignore(|| {
        let next = crate::monocache::from_partitions_with(tcx, &partitions, owners, expected_session, expected_upstream);
        crate::monocache::store(tcx, &next);
    });
    if log {
        eprintln!(
            "nanorust: mono cache filled: collected in {}ms, stored in {}ms",
            collected.as_millis(),
            clock.elapsed().as_millis()
        );
    }
    partitions
}

const COLD_SPLIT_MIR_WEIGHT_MIN: usize = 2048;
const COLD_SPLIT_BUCKETS_MAX: usize = 32;
const DEBUG_SPLIT_MIR_WEIGHT_MIN: usize = 8192;
const DEBUG_SPLIT_MIR_WEIGHT_TARGET: usize = 4096;
const DEBUG_SPLIT_BUCKETS_MAX: usize = 16;
const LOCALITY_GROUP_ITEMS_MAX: usize = 32;
const NON_LTO_DEDUP_WEIGHT_MIN: usize = 512;

pub type MirWeightCache<'tcx> = rustc_data_structures::fx::FxHashMap<rustc_middle::ty::InstanceKind<'tcx>, usize>;

#[inline]
fn weight_from_estimate(optimized: bool, size_estimate: usize) -> usize {
    let base = size_estimate.max(1);
    if optimized {
        let superlinear = base.saturating_mul(base) / 2048;
        base.saturating_add(superlinear).max(1)
    } else {
        base
    }
}

#[inline]
fn item_weight_with_data<'tcx>(tcx: TyCtxt<'tcx>, item: MonoItem<'tcx>, data: &MonoItemData, cache: &mut MirWeightCache<'tcx>) -> usize {
    if data.size_estimate > 0 {
        return weight_from_estimate(tcx.sess.opts.optimize != rustc_session::config::OptLevel::No, data.size_estimate);
    }
    item_weight_cached(tcx, item, cache)
}

pub fn item_weight_cached<'tcx>(tcx: TyCtxt<'tcx>, item: MonoItem<'tcx>, cache: &mut MirWeightCache<'tcx>) -> usize {
    match item {
        MonoItem::Fn(instance) => *cache.entry(instance.def).or_insert_with(|| {
            let mir = tcx.instance_mir(instance.def);
            let blocks = mir.basic_blocks.len();
            let mut stmts = 0usize;
            for block in mir.basic_blocks.iter() {
                stmts += block.statements.len();
            }
            let base = mir.local_decls.len() + stmts + blocks;
            if tcx.sess.opts.optimize != rustc_session::config::OptLevel::No {
                let superlinear = base.saturating_mul(base) / 2048 + blocks.saturating_mul(blocks) / 64;
                base.saturating_add(superlinear).max(1)
            } else {
                base.max(1)
            }
        }),
        MonoItem::Static(_) => 4,
        MonoItem::GlobalAsm(_) => 32,
    }
}

pub fn cgu_weight_cached<'tcx>(tcx: TyCtxt<'tcx>, cgu: &CodegenUnit<'tcx>, cache: &mut MirWeightCache<'tcx>) -> usize {
    let optimized = tcx.sess.opts.optimize != rustc_session::config::OptLevel::No;
    let mut total = 0usize;
    for (&item, data) in cgu.items() {
        total += if data.size_estimate > 0 {
            weight_from_estimate(optimized, data.size_estimate)
        } else {
            item_weight_cached(tcx, item, cache)
        };
    }
    total
}

fn split_cgu_lpt<'tcx>(
    tcx: TyCtxt<'tcx>,
    from: &CodegenUnit<'tcx>,
    count: usize,
    duplicated: &rustc_data_structures::fx::FxHashSet<MonoItem<'tcx>>,
    mir_weights: &mut MirWeightCache<'tcx>,
) -> Vec<CodegenUnit<'tcx>> {
    assert!((2..=COLD_SPLIT_BUCKETS_MAX).contains(&count));
    let is_lto = tcx.sess.lto() != rustc_session::config::Lto::No;
    let mut items_list: Vec<(usize, &str, Option<rustc_hir::def_id::DefId>, MonoItem<'tcx>, MonoItemData)> =
        Vec::with_capacity(from.items().len());
    let mut shared_inlined: Vec<(MonoItem<'tcx>, MonoItemData)> = Vec::new();
    let mut total_weight = 0usize;
    for (&item, &data) in from.items() {
        let is_dup = duplicated.contains(&item);
        if data.linkage == Linkage::Internal && is_dup && is_lto {
            shared_inlined.push((item, data));
            continue;
        }
        let mut adjusted = data;
        if adjusted.linkage == Linkage::Internal {
            adjusted.linkage = if is_dup || adjusted.inlined {
                Linkage::LinkOnceODR
            } else {
                Linkage::External
            };
            adjusted.visibility = Visibility::Hidden;
            adjusted.inlined = false;
        }
        let weight = item_weight_with_data(tcx, item, &data, mir_weights);
        let sym = item.symbol_name(tcx).name;
        let locality = local_def(tcx, item);
        total_weight += weight;
        items_list.push((weight, sym, locality, item, adjusted));
    }
    if items_list.len() < 2 {
        return vec![copy(tcx, from)];
    }
    items_list.sort_unstable_by(|a, b| a.1.cmp(b.1));
    struct WeightedItem<'tcx> {
        weight: usize,
        sym: &'tcx str,
        item: MonoItem<'tcx>,
        data: MonoItemData,
    }
    struct LocalityGroup<'tcx> {
        weight: usize,
        sym: &'tcx str,
        members: Vec<WeightedItem<'tcx>>,
    }
    struct WeightedChunk<'tcx> {
        weight: usize,
        sym: &'tcx str,
        members: Vec<(MonoItem<'tcx>, MonoItemData)>,
    }
    let mut groups: Vec<LocalityGroup<'tcx>> = Vec::new();
    let mut group_index: rustc_data_structures::fx::FxHashMap<rustc_hir::def_id::DefId, usize> =
        rustc_data_structures::fx::FxHashMap::default();
    let mut ungrouped: Vec<WeightedItem<'tcx>> = Vec::new();
    for (weight, sym, locality, item, data) in items_list {
        let entry = WeightedItem { weight, sym, item, data };
        match locality {
            Some(def_id) => {
                if let Some(&idx) = group_index.get(&def_id) {
                    groups[idx].weight += weight;
                    groups[idx].members.push(entry);
                } else {
                    let idx = groups.len();
                    group_index.insert(def_id, idx);
                    groups.push(LocalityGroup {
                        weight,
                        sym,
                        members: vec![entry],
                    });
                }
            }
            None => ungrouped.push(entry),
        }
    }
    let chunk_cap = (total_weight / count / 4).max(1);
    let mut chunks: Vec<WeightedChunk<'tcx>> = Vec::with_capacity(groups.len() + ungrouped.len());
    for group in groups {
        if group.weight <= chunk_cap && group.members.len() <= LOCALITY_GROUP_ITEMS_MAX {
            let packed = group.members.into_iter().map(|m| (m.item, m.data)).collect();
            chunks.push(WeightedChunk {
                weight: group.weight,
                sym: group.sym,
                members: packed,
            });
        } else {
            for m in group.members {
                chunks.push(WeightedChunk {
                    weight: m.weight,
                    sym: m.sym,
                    members: vec![(m.item, m.data)],
                });
            }
        }
    }
    for m in ungrouped {
        chunks.push(WeightedChunk {
            weight: m.weight,
            sym: m.sym,
            members: vec![(m.item, m.data)],
        });
    }
    if chunks.len() < 2 {
        return vec![copy(tcx, from)];
    }
    chunks.sort_unstable_by(|a, b| b.weight.cmp(&a.weight).then_with(|| a.sym.cmp(b.sym)));
    let mut buckets: Vec<Vec<(MonoItem<'tcx>, MonoItemData)>> = (0..count).map(|_| Vec::new()).collect();
    let mut loads: Vec<usize> = vec![0; count];
    for chunk in chunks {
        let weight = chunk.weight;
        let members = chunk.members;
        let mut best = 0usize;
        let mut best_load = loads[0];
        for (idx, &load) in loads.iter().enumerate().skip(1) {
            if load < best_load {
                best_load = load;
                best = idx;
            }
        }
        loads[best] += weight;
        buckets[best].extend(members);
    }
    let mut units = Vec::with_capacity(count);
    for (index, items) in buckets.into_iter().enumerate() {
        if items.is_empty() {
            continue;
        }
        let name = Symbol::intern(&format!("{}-b{index:02}", from.name()));
        let mut cgu = unit(tcx, name, from);
        cgu.items_mut().extend(items);
        cgu.items_mut().extend(shared_inlined.iter().copied());
        cgu.compute_size_estimate();
        units.push(cgu);
    }
    assert!(!units.is_empty());
    if from.is_primary() {
        units[0].make_primary();
    }
    units
}

fn can_dedup_inlined_item<'tcx>(
    tcx: TyCtxt<'tcx>,
    item: MonoItem<'tcx>,
    data: Option<&MonoItemData>,
    dedup_all: bool,
    mir_weights: &mut MirWeightCache<'tcx>,
) -> bool {
    let MonoItem::Fn(instance) = item else {
        return false;
    };
    if dedup_all {
        return true;
    }
    let inline_attr = tcx.codegen_instance_attrs(instance.def).inline;
    if !matches!(inline_attr, rustc_attr_ir::InlineAttr::None | rustc_attr_ir::InlineAttr::Never) {
        return false;
    }
    let weight = match data {
        Some(d) => item_weight_with_data(tcx, item, d, mir_weights),
        None => item_weight_cached(tcx, item, mir_weights),
    };
    weight >= NON_LTO_DEDUP_WEIGHT_MIN
}

fn dedup_cold_inlined<'tcx>(tcx: TyCtxt<'tcx>, units: &mut Vec<CodegenUnit<'tcx>>, mir_weights: &mut MirWeightCache<'tcx>) -> bool {
    if units.len() < 2 || std::env::var("NANORUST_DEDUP_INLINED").as_deref() == Ok("0") {
        return false;
    }
    let dedup_all = tcx.sess.lto() != rustc_session::config::Lto::No || tcx.sess.opts.optimize == rustc_session::config::OptLevel::No;
    let mut order: Vec<usize> = (0..units.len()).collect();
    order.sort_by(|&a, &b| units[a].name().as_str().cmp(units[b].name().as_str()));
    let mut has_non_internal: rustc_data_structures::fx::FxHashSet<MonoItem<'tcx>> = rustc_data_structures::fx::FxHashSet::default();
    let mut inlined_cgus: rustc_data_structures::fx::FxHashMap<MonoItem<'tcx>, Vec<usize>> =
        rustc_data_structures::fx::FxHashMap::default();
    for &idx in &order {
        for (&item, &data) in units[idx].items() {
            if !matches!(item, MonoItem::Fn(_)) {
                continue;
            }
            if data.linkage != Linkage::Internal {
                has_non_internal.insert(item);
            } else if data.inlined {
                inlined_cgus.entry(item).or_default().push(idx);
            }
        }
    }
    let mut dup_items: Vec<(usize, &str, MonoItem<'tcx>, Vec<usize>)> = Vec::new();
    let mut redundant_with_primary: rustc_data_structures::fx::FxHashSet<MonoItem<'tcx>> = rustc_data_structures::fx::FxHashSet::default();
    for (item, holders) in inlined_cgus {
        let sample = holders.first().and_then(|&idx| units[idx].items().get(&item));
        if has_non_internal.contains(&item) {
            if can_dedup_inlined_item(tcx, item, sample, dedup_all, mir_weights) {
                redundant_with_primary.insert(item);
            }
            continue;
        }
        if holders.len() <= 1 {
            continue;
        }
        if !can_dedup_inlined_item(tcx, item, sample, dedup_all, mir_weights) {
            continue;
        }
        let weight = match sample {
            Some(d) => item_weight_with_data(tcx, item, d, mir_weights),
            None => item_weight_cached(tcx, item, mir_weights),
        };
        let sym = item.symbol_name(tcx).name;
        dup_items.push((weight, sym, item, holders));
    }
    if dup_items.is_empty() && redundant_with_primary.is_empty() {
        return false;
    }
    let mut cgu_loads: Vec<usize> = vec![0; units.len()];
    let mut dup_set: rustc_data_structures::fx::FxHashSet<MonoItem<'tcx>> =
        rustc_data_structures::fx::FxHashSet::with_capacity_and_hasher(dup_items.len(), Default::default());
    for (_, _, item, _) in &dup_items {
        dup_set.insert(*item);
    }
    for (idx, cgu) in units.iter().enumerate() {
        let mut load = 0usize;
        for (&item, data) in cgu.items() {
            if !dup_set.contains(&item) && !redundant_with_primary.contains(&item) {
                load += item_weight_with_data(tcx, item, data, mir_weights);
            }
        }
        cgu_loads[idx] = load;
    }
    dup_items.sort_unstable_by(|a, b| b.0.cmp(&a.0).then_with(|| a.1.cmp(b.1)));
    let mut to_remove: Vec<rustc_data_structures::fx::FxHashSet<MonoItem<'tcx>>> = vec![Default::default(); units.len()];
    let mut to_promote: Vec<Vec<MonoItem<'tcx>>> = vec![Vec::new(); units.len()];
    for &idx in &order {
        for (&item, &data) in units[idx].items() {
            if data.inlined && data.linkage == Linkage::Internal && redundant_with_primary.contains(&item) {
                to_remove[idx].insert(item);
            }
        }
    }
    for (weight, _, item, holders) in dup_items {
        let mut best = holders[0];
        let mut best_load = cgu_loads[best];
        for &cand in holders.iter().skip(1) {
            if cgu_loads[cand] < best_load {
                best_load = cgu_loads[cand];
                best = cand;
            }
        }
        cgu_loads[best] += weight;
        to_promote[best].push(item);
        for cand in holders {
            if cand != best {
                to_remove[cand].insert(item);
            }
        }
    }
    let mut changed = false;
    for idx in 0..units.len() {
        if !to_remove[idx].is_empty() || !to_promote[idx].is_empty() {
            let items = units[idx].items_mut();
            if !to_remove[idx].is_empty() {
                let remove_set = &to_remove[idx];
                items.retain(|item, _| !remove_set.contains(item));
            }
            for item in &to_promote[idx] {
                if let Some(data) = items.get_mut(item) {
                    data.linkage = Linkage::LinkOnceODR;
                    data.visibility = Visibility::Hidden;
                    data.inlined = false;
                }
            }
            units[idx].compute_size_estimate();
            changed = true;
        }
    }
    if changed {
        units.retain(|cgu| cgu.is_primary() || !cgu.items().is_empty());
    }
    changed
}

fn balance_cold_partition<'tcx>(tcx: TyCtxt<'tcx>, partitions: MonoItemPartitions<'tcx>) -> MonoItemPartitions<'tcx> {
    if tcx.sess.opts.incremental.is_some() || tcx.sess.codegen_units().as_usize() <= 1 || partitions.codegen_units.is_empty() {
        return partitions;
    }
    let primary_before = partitions.codegen_units.iter().filter(|cgu| cgu.is_primary()).count();
    let mut base_units: Vec<CodegenUnit<'tcx>> = partitions.codegen_units.iter().map(|cgu| copy(tcx, cgu)).collect();
    let mut mir_weights: MirWeightCache<'tcx> = MirWeightCache::default();
    let dedup_changed = dedup_cold_inlined(tcx, &mut base_units, &mut mir_weights);
    let allow_split = match std::env::var("NANORUST_SPLIT_CGUS").as_deref() {
        Ok("0") => false,
        Ok("1") => true,
        _ => tcx.sess.lto() != rustc_session::config::Lto::No || tcx.sess.opts.optimize == rustc_session::config::OptLevel::No,
    };
    let mut split_changed = false;
    let mut final_units: Vec<CodegenUnit<'tcx>> = Vec::new();
    let total_items: usize = base_units.iter().map(|cgu| cgu.items().len()).sum();
    if allow_split && !base_units.is_empty() && total_items >= 16 {
        let mut weights: Vec<usize> = Vec::with_capacity(base_units.len());
        let mut max_items: Vec<usize> = Vec::with_capacity(base_units.len());
        let mut total_weight = 0usize;
        let mut max_weight = 0usize;
        for cgu in &base_units {
            let mut w = 0usize;
            let mut m = 0usize;
            for (&item, data) in cgu.items() {
                let iw = item_weight_with_data(tcx, item, data, &mut mir_weights);
                w = w.saturating_add(iw);
                m = m.max(iw);
            }
            weights.push(w);
            max_items.push(m);
            total_weight = total_weight.saturating_add(w);
            if w > max_weight {
                max_weight = w;
            }
        }
        let avg_weight = total_weight / base_units.len().max(1);
        let threshold = (avg_weight.saturating_mul(4) / 3).max(COLD_SPLIT_MIR_WEIGHT_MIN);
        if max_weight > threshold {
            let target_weight = avg_weight.max(COLD_SPLIT_MIR_WEIGHT_MIN / 2);
            let mut seen: rustc_data_structures::fx::FxHashSet<MonoItem<'tcx>> = rustc_data_structures::fx::FxHashSet::default();
            let mut duplicated: rustc_data_structures::fx::FxHashSet<MonoItem<'tcx>> = rustc_data_structures::fx::FxHashSet::default();
            for cgu in &base_units {
                for &item in cgu.items().keys() {
                    if !seen.insert(item) {
                        duplicated.insert(item);
                    }
                }
            }
            let max_total = (tcx.sess.codegen_units().as_usize().saturating_mul(3)).max(48);
            let mut budget = max_total.saturating_sub(base_units.len());
            let mut order: Vec<usize> = (0..base_units.len()).collect();
            order.sort_by(|&a, &b| {
                weights[b]
                    .cmp(&weights[a])
                    .then_with(|| base_units[a].name().as_str().cmp(base_units[b].name().as_str()))
            });
            let mut want_for = vec![1usize; base_units.len()];
            for idx in order {
                let w = weights[idx];
                let item_count = base_units[idx].items().len();
                if w > threshold && item_count >= 2 && budget > 0 {
                    let rem = w.saturating_sub(max_items[idx]);
                    let useful_cap = if rem == 0 {
                        1
                    } else {
                        1usize.saturating_add(rem.div_ceil(target_weight))
                    };
                    let want = w
                        .div_ceil(target_weight)
                        .min(useful_cap)
                        .min(item_count)
                        .min(COLD_SPLIT_BUCKETS_MAX)
                        .min(budget + 1);
                    if want >= 2 {
                        want_for[idx] = want;
                        budget = budget.saturating_sub(want - 1);
                    }
                }
            }
            let planned_extra: usize = want_for.iter().map(|&n| n.saturating_sub(1)).sum();
            final_units.reserve(base_units.len() + planned_extra);
            for (idx, cgu) in base_units.iter().enumerate() {
                let want = want_for[idx];
                if want >= 2 {
                    let split = split_cgu_lpt(tcx, cgu, want, &duplicated, &mut mir_weights);
                    final_units.extend(split);
                    split_changed = true;
                } else {
                    final_units.push(copy(tcx, cgu));
                }
            }
        }
    }
    if !dedup_changed && !split_changed {
        return partitions;
    }
    let mut units = if split_changed { final_units } else { base_units };
    units.sort_by(|left, right| left.name().as_str().cmp(right.name().as_str()));
    assert!(units.windows(2).all(|pair| pair[0].name() != pair[1].name()));
    assert_eq!(units.iter().filter(|cgu| cgu.is_primary()).count(), primary_before);
    MonoItemPartitions {
        codegen_units: tcx.arena.alloc_from_iter(units),
        all_mono_items: partitions.all_mono_items,
    }
}

fn dedup_incremental_inlined<'tcx>(tcx: TyCtxt<'tcx>, units: &mut Vec<CodegenUnit<'tcx>>) -> bool {
    let keeps_internal = std::env::var("NANORUST_CANARY").is_ok_and(|name| name == CANARY_KEEPS_INTERNAL);
    if keeps_internal
        || units.len() < 2
        || tcx.sess.opts.optimize != rustc_session::config::OptLevel::No
        || std::env::var("NANORUST_DEDUP_INLINED").as_deref() == Ok("0")
    {
        return false;
    }
    let mut order: Vec<usize> = (0..units.len()).collect();
    order.sort_by(|&a, &b| units[a].name().as_str().cmp(units[b].name().as_str()));
    let mut item_units: rustc_data_structures::fx::FxHashMap<MonoItem<'tcx>, Vec<usize>> = rustc_data_structures::fx::FxHashMap::default();
    for &idx in &order {
        for (&item, data) in units[idx].items() {
            if data.linkage == Linkage::Internal && data.inlined && matches!(item, MonoItem::Fn(_)) {
                item_units.entry(item).or_default().push(idx);
            }
        }
    }
    let mut to_remove: Vec<rustc_data_structures::fx::FxHashSet<MonoItem<'tcx>>> = vec![Default::default(); units.len()];
    let mut to_promote: Vec<Vec<MonoItem<'tcx>>> = vec![Vec::new(); units.len()];
    for (item, holders) in item_units {
        if holders.len() < 2 {
            continue;
        }
        let owner = holders[0];
        to_promote[owner].push(item);
        for &cand in holders.iter().skip(1) {
            to_remove[cand].insert(item);
        }
    }
    let mut changed = false;
    for idx in 0..units.len() {
        if !to_remove[idx].is_empty() || !to_promote[idx].is_empty() {
            let items = units[idx].items_mut();
            if !to_remove[idx].is_empty() {
                let remove_set = &to_remove[idx];
                items.retain(|item, _| !remove_set.contains(item));
            }
            for item in &to_promote[idx] {
                if let Some(data) = items.get_mut(item) {
                    data.linkage = Linkage::LinkOnceODR;
                    data.visibility = Visibility::Hidden;
                    data.inlined = false;
                }
            }
            units[idx].compute_size_estimate();
            changed = true;
        }
    }
    if changed {
        units.retain(|cgu| cgu.is_primary() || !cgu.items().is_empty());
    }
    changed
}

fn split_partition<'tcx>(tcx: TyCtxt<'tcx>, key: ()) -> MonoItemPartitions<'tcx> {
    let rustc_partition = RUSTC_PARTITION.get().expect("rustc's partitioning saved by provide");
    let partitions = rustc_partition(tcx, key);
    let Some(mode) = Mode::of(tcx) else {
        return balance_cold_partition(tcx, partitions);
    };
    let allow_weight_split = mode == Mode::Large
        && tcx.sess.opts.optimize == rustc_session::config::OptLevel::No
        && std::env::var("NANORUST_SPLIT_CGUS").as_deref() != Ok("0");
    let mut mir_weights: MirWeightCache<'tcx> = MirWeightCache::default();
    let mut split_plan: Vec<(Mode, usize)> = Vec::with_capacity(partitions.codegen_units.len());
    let mut needs_split = false;
    for cgu in partitions.codegen_units {
        let count = roots(cgu);
        if count >= mode.roots_min() {
            split_plan.push((mode, mode.bucket_count(count)));
            needs_split = true;
        } else if allow_weight_split && count >= 16 {
            let w = cgu_weight_cached(tcx, cgu, &mut mir_weights);
            if w >= DEBUG_SPLIT_MIR_WEIGHT_MIN {
                let buckets = (w / DEBUG_SPLIT_MIR_WEIGHT_TARGET)
                    .next_power_of_two()
                    .clamp(2, DEBUG_SPLIT_BUCKETS_MAX);
                split_plan.push((Mode::Force, buckets));
                needs_split = true;
            } else {
                split_plan.push((mode, 1));
            }
        } else {
            split_plan.push((mode, 1));
        }
    }
    if !needs_split {
        if tcx.sess.opts.optimize == rustc_session::config::OptLevel::No && partitions.codegen_units.len() >= 2 {
            let mut units: Vec<CodegenUnit<'tcx>> = partitions.codegen_units.iter().map(|cgu| copy(tcx, cgu)).collect();
            if dedup_incremental_inlined(tcx, &mut units) {
                return MonoItemPartitions {
                    codegen_units: tcx.arena.alloc_from_iter(units),
                    ..partitions
                };
            }
        }
        return partitions;
    }
    let primary_before = partitions.codegen_units.iter().filter(|cgu| cgu.is_primary()).count();
    let mut units: Vec<CodegenUnit<'tcx>> = Vec::with_capacity(partitions.codegen_units.len() + BUCKETS_MAX);
    for (cgu, (split_mode, buckets)) in partitions.codegen_units.iter().zip(split_plan) {
        if buckets <= 1 {
            units.push(copy(tcx, cgu));
        } else {
            units.extend(split(tcx, cgu, split_mode, buckets));
        }
    }
    dedup_incremental_inlined(tcx, &mut units);
    units.sort_by(|left, right| left.name().as_str().cmp(right.name().as_str()));
    assert!(units.windows(2).all(|pair| pair[0].name() != pair[1].name()));
    assert_eq!(units.iter().filter(|cgu| cgu.is_primary()).count(), primary_before);
    MonoItemPartitions {
        codegen_units: tcx.arena.alloc_from_iter(units),
        all_mono_items: partitions.all_mono_items,
    }
}

fn unit<'tcx>(tcx: TyCtxt<'tcx>, name: Symbol, from: &CodegenUnit<'tcx>) -> CodegenUnit<'tcx> {
    let mut cgu = CodegenUnit::new(name);
    cgu.set_symbol_name(Symbol::intern(&rustc_symbol_mangling::mangle_cgu(
        tcx,
        LOCAL_CRATE,
        Either::Right(name.as_str()),
    )));
    if from.is_code_coverage_dead_code_cgu() {
        cgu.make_code_coverage_dead_code_cgu();
    }
    cgu
}

fn copy<'tcx>(tcx: TyCtxt<'tcx>, from: &CodegenUnit<'tcx>) -> CodegenUnit<'tcx> {
    let mut cgu = unit(tcx, from.name(), from);
    cgu.items_mut().extend(from.items().iter().map(|(item, data)| (*item, *data)));
    if from.is_primary() {
        cgu.make_primary();
    }
    cgu.compute_size_estimate();
    cgu
}

fn split<'tcx>(tcx: TyCtxt<'tcx>, from: &CodegenUnit<'tcx>, mode: Mode, count: usize) -> Vec<CodegenUnit<'tcx>> {
    assert!((2..=BUCKETS_MAX).contains(&count));
    let keeps_internal = std::env::var("NANORUST_CANARY").is_ok_and(|name| name == CANARY_KEEPS_INTERNAL);
    let dedup_inlined = !keeps_internal && tcx.sess.opts.optimize == rustc_session::config::OptLevel::No;
    let mut buckets: Vec<Vec<(MonoItem<'tcx>, MonoItemData)>> = vec![Vec::new(); count];
    let mut inlined: Vec<(MonoItem<'tcx>, MonoItemData)> = Vec::new();
    for (item, data) in from.items() {
        if data.inlined {
            if dedup_inlined && matches!(item, MonoItem::Fn(_)) {
                let mut data = *data;
                data.linkage = Linkage::LinkOnceODR;
                data.visibility = Visibility::Hidden;
                data.inlined = false;
                let index = (bucket_key(tcx, *item, mode) % count as u64) as usize;
                buckets[index].push((*item, data));
            } else {
                inlined.push((*item, *data));
            }
            continue;
        }
        let mut data = *data;
        if data.linkage == Linkage::Internal && !keeps_internal {
            data.linkage = Linkage::External;
            data.visibility = Visibility::Hidden;
        }
        let index = (bucket_key(tcx, *item, mode) % count as u64) as usize;
        buckets[index].push((*item, data));
    }
    let mut units = Vec::with_capacity(count);
    for (index, items) in buckets.into_iter().enumerate() {
        if items.is_empty() {
            continue;
        }
        let name = Symbol::intern(&format!("{}-s{index:02}", from.name()));
        let mut cgu = unit(tcx, name, from);
        cgu.items_mut().extend(items);
        cgu.items_mut().extend(inlined.iter().copied());
        cgu.compute_size_estimate();
        units.push(cgu);
    }
    assert!(!units.is_empty());
    if from.is_primary() {
        units[0].make_primary();
    }
    units
}

fn local_def<'tcx>(tcx: TyCtxt<'tcx>, item: MonoItem<'tcx>) -> Option<DefId> {
    let found = match item {
        MonoItem::Fn(instance) => instance
            .args
            .types()
            .flat_map(|ty| ty.walk())
            .filter_map(|arg| arg.as_type())
            .find_map(|ty| characteristic_def_id_of_type(ty).filter(|def_id| def_id.is_local()))
            .or_else(|| Some(instance.def_id()).filter(|def_id| def_id.is_local())),
        MonoItem::Static(def_id) => Some(def_id).filter(|def_id| def_id.is_local()),
        MonoItem::GlobalAsm(item_id) => Some(item_id.owner_id.to_def_id()),
    }?;
    Some(tcx.parent_module_from_def_id(found.expect_local()).to_def_id())
}

fn bucket_key<'tcx>(tcx: TyCtxt<'tcx>, item: MonoItem<'tcx>, mode: Mode) -> u64 {
    let mut hasher = DefaultHasher::new();
    let module = match mode {
        Mode::Large => local_def(tcx, item),
        Mode::Force => None,
    };
    match module {
        Some(module) => {
            let (high, low) = tcx.def_path_hash(module).0.split();
            0u8.hash(&mut hasher);
            high.as_u64().hash(&mut hasher);
            low.as_u64().hash(&mut hasher);
        }
        None => {
            1u8.hash(&mut hasher);
            item.symbol_name(tcx).name.hash(&mut hasher);
        }
    }
    hasher.finish()
}

pub fn mark_reusable_units(tcx: TyCtxt<'_>) {
    if !tcx.dep_graph.is_fully_enabled()
        || !tcx.sess.opts.jobs.frontend.is_parallel()
        || tcx.sess.opts.unstable_opts.disable_incr_comp_backend_caching
        || std::env::var("NANORUST_PARALLEL_REUSE").is_ok_and(|value| value == "0")
    {
        return;
    }
    let units = tcx.collect_and_partition_mono_items(()).codegen_units;
    for cgu in units {
        tcx.ensure_ok().codegen_unit(cgu.name());
    }
    let candidates: Vec<&CodegenUnit<'_>> = units
        .iter()
        .filter(|cgu| tcx.dep_graph.previous_work_product(&cgu.work_product_id()).is_some())
        .collect();
    rustc_data_structures::sync::par_for_each_in(&candidates[..], |cgu| {
        let _ = tcx.dep_graph.try_mark_green(tcx, &cgu.codegen_dep_node(tcx));
    });
}
