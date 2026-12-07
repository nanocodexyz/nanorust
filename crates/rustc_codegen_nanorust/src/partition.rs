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
    let cache = match crate::monocache::load(tcx) {
        Ok(cache) => Some(cache),
        Err(reason) => {
            if log {
                eprintln!("nanorust: mono cache not loaded: {reason}");
            }
            None
        }
    };
    let loaded = clock.elapsed();
    let owners = crate::monocache::current_owners(tcx, cache.as_ref().map(|cache| &cache.owners));
    let hashed = clock.elapsed();
    if let Some(cache) = cache {
        let verdict = crate::monocache::judge(tcx, &cache, &owners);
        let decided = clock.elapsed();
        match verdict {
            crate::monocache::Verdict::Reuse(edited) => {
                let partitions = crate::monocache::partitions(tcx, &cache, &edited);
                let judged = clock.elapsed();
                let next = crate::monocache::refreshed(tcx, cache, owners, &edited);
                crate::monocache::store(tcx, &next);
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
    let next = crate::monocache::from_partitions(tcx, &partitions, owners);
    crate::monocache::store(tcx, &next);
    if log {
        eprintln!(
            "nanorust: mono cache filled: collected in {}ms, stored in {}ms",
            collected.as_millis(),
            clock.elapsed().as_millis()
        );
    }
    partitions
}

fn split_partition<'tcx>(tcx: TyCtxt<'tcx>, key: ()) -> MonoItemPartitions<'tcx> {
    let rustc_partition = RUSTC_PARTITION.get().expect("rustc's partitioning saved by provide");
    let partitions = rustc_partition(tcx, key);
    let Some(mode) = Mode::of(tcx) else {
        return partitions;
    };
    if partitions.codegen_units.iter().all(|cgu| roots(cgu) < mode.roots_min()) {
        return partitions;
    }
    let primary_before = partitions.codegen_units.iter().filter(|cgu| cgu.is_primary()).count();
    let mut units: Vec<CodegenUnit<'tcx>> = Vec::with_capacity(partitions.codegen_units.len() + BUCKETS_MAX);
    for cgu in partitions.codegen_units {
        let count = roots(cgu);
        if count < mode.roots_min() {
            units.push(copy(tcx, cgu));
        } else {
            units.extend(split(tcx, cgu, mode, mode.bucket_count(count)));
        }
    }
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
