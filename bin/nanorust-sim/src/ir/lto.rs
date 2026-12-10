use super::generate::generate;
use crate::{Stats, Violation};
use nanorust_backend::{BackendError, ObjectRelocKind, OptLevel, Precompiled, PrecompiledReloc, Target};
use nanorust_fncache::{Key, KeyContext, RecordStore, SALT_BYTES};
use nanorust_index::{IndexSlice, IndexVec};
use nanorust_ir::{
    Body, Data, DataId, DataInit, FuncId, Inst, InstData, Linkage, Module, Reloc, SymbolRef, Visibility, link_modules_owned, print_module,
};
use nanorust_lto::{
    LtoError, LtoInput, Pack, ReferenceInput, build_pack, decode_image, encode_image, link_and_generate, reference_link_and_generate,
    summarize,
};
use nanorust_sim_core::{Check, Prng};
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Mutex;

const UNITS_MAX: u64 = 3;
const THREADS: usize = 3;

#[derive(Default)]
struct MemoryStore {
    records: Mutex<BTreeMap<Key, Vec<u8>>>,
}

impl RecordStore for MemoryStore {
    fn get(&self, key: Key, out: &mut Vec<u8>) -> bool {
        match self.records.lock().expect("store lock").get(&key) {
            Some(bytes) => {
                out.clear();
                out.extend_from_slice(bytes);
                true
            }
            None => false,
        }
    }

    fn put(&self, key: Key, bytes: &[u8]) {
        self.records
            .lock()
            .expect("store lock")
            .entry(key)
            .or_insert_with(|| bytes.to_vec());
    }
}

fn violation(kind: &str, seed: u64, detail: String, module: &Module) -> Violation {
    Violation {
        check: Check::FunctionCache,
        kind: kind.to_string(),
        seed,
        detail,
        reproducer: Some(print_module(module)),
    }
}

fn part(module: &Module, owner_of_func: &IndexSlice<FuncId, u64>, owner_of_data: &IndexSlice<DataId, u64>, part: u64) -> Module {
    let mut out = module.clone();
    for (index, function) in out.funcs.iter_enumerated_mut() {
        if function.body.is_some() && owner_of_func[index] != part {
            function.body = None;
            function.linkage = Linkage::Import;
            function.visibility = Visibility::Default;
        }
    }
    for (index, data) in out.datas.iter_enumerated_mut() {
        if data.init.is_some() && owner_of_data[index] != part {
            data.init = None;
            data.linkage = Linkage::Import;
            data.visibility = Visibility::Default;
            data.section = None;
        }
    }
    out
}

fn add_anchored_local(module: &mut Module, prng: &mut Prng) {
    let defined: Vec<FuncId> = module.funcs.indices().filter(|index| module.funcs[*index].body.is_some()).collect();
    if defined.is_empty() {
        return;
    }
    let source = *prng.pick(&defined);
    let mut local = module.funcs[source].clone();
    local.name = "lto_local".to_string();
    local.linkage = Linkage::Local;
    local.visibility = Visibility::Default;
    let target = SymbolRef::Func(module.funcs.push(local));
    module.datas.push(Data {
        name: "lto_anchor".to_string(),
        linkage: Linkage::Local,
        visibility: Visibility::Default,
        align: 8,
        mutable: false,
        tls: false,
        section: Some(".init_array.65535".to_string()),
        init: Some(DataInit::Bytes {
            bytes: vec![0; 8],
            relocs: vec![Reloc {
                offset: 0,
                target,
                addend: 0,
            }],
        }),
    });
}

struct Scenario {
    units: Vec<Module>,
    own: Module,
    keep: BTreeSet<String>,
    helper_target: Option<String>,
}

const HELPER: &str = "lto_asm_helper";

fn helper_for(target: Target, callee: &str) -> Precompiled {
    let (code, kind, offset, addend) = match target {
        Target::X86_64Linux => (vec![0xe9, 0, 0, 0, 0, 0xcc, 0xcc, 0xcc], ObjectRelocKind::Pc32, 1, -4),
        _ => (vec![0, 0, 0, 0x14], ObjectRelocKind::A64Jump26, 0, 0),
    };
    Precompiled {
        code,
        relocs: vec![PrecompiledReloc {
            offset,
            symbol: callee.to_string(),
            addend,
            kind,
        }],
        linkage: Linkage::Export,
        visibility: Visibility::Default,
        symbols: Vec::new(),
    }
}

fn defines(object: &[u8], name: &str) -> bool {
    nanorust_object::read::read(object).is_ok_and(|summary| {
        summary
            .symbols
            .iter()
            .any(|symbol| symbol.name == name && symbol.definition != "undefined")
    })
}

fn scenario(module: &Module, exports: &[FuncId], prng: &mut Prng) -> Scenario {
    let mut base = module.clone();
    for function in base.funcs.iter_mut() {
        if function.body.is_some() && function.linkage == Linkage::Local {
            function.linkage = Linkage::Export;
        }
    }
    for data in base.datas.iter_mut() {
        if data.init.is_some() && data.linkage == Linkage::Local {
            data.linkage = Linkage::Export;
        }
    }
    let units = prng.between(1, UNITS_MAX);
    let owner_of_func: IndexVec<FuncId, u64> = base.funcs.iter().map(|_| prng.below(units + 1)).collect();
    let owner_of_data: IndexVec<DataId, u64> = base.datas.iter().map(|_| prng.below(units + 1)).collect();
    let mut parts: Vec<Module> = (0..=units)
        .map(|index| part(&base, &owner_of_func, &owner_of_data, index))
        .collect();
    for module in parts.iter_mut() {
        if prng.chance(600) {
            add_anchored_local(module, prng);
        }
    }
    let own_index = units as usize;
    let defined_upstream: Vec<FuncId> = base
        .funcs
        .indices()
        .filter(|index| base.funcs[*index].body.is_some() && owner_of_func[*index] != units)
        .collect();
    if !defined_upstream.is_empty() && prng.chance(500) {
        let index = *prng.pick(&defined_upstream);
        let unit = owner_of_func[index] as usize;
        parts[unit].funcs[index].linkage = Linkage::Weak;
        let body: Option<Body> = parts[unit].funcs[index].body.clone();
        let own = &mut parts[own_index].funcs[index];
        own.body = body;
        own.linkage = Linkage::Export;
    }
    let mut keep: BTreeSet<String> = exports.iter().map(|func| base.func(*func).name.clone()).collect();
    if let Some(data) = base.datas.raw.first()
        && prng.chance(500)
    {
        keep.insert(data.name.clone());
    }
    let mut own = parts.pop().expect("own part");
    let mut helper_target = None;
    if !defined_upstream.is_empty() && prng.chance(500) {
        let index = *prng.pick(&defined_upstream);
        if !keep.contains(&base.funcs[index].name) {
            helper_target = Some(base.funcs[index].name.clone());
            own.declare_func(HELPER, nanorust_ir::Signature::new(&[], &[]), Linkage::Import, Visibility::Default);
            keep.insert(HELPER.to_string());
        }
    }
    Scenario {
        units: parts,
        own,
        keep,
        helper_target,
    }
}

fn edit_constant(module: &mut Module, prng: &mut Prng) {
    let candidates: Vec<(FuncId, Inst)> = module
        .funcs
        .iter_enumerated()
        .filter_map(|(index, function)| function.body.as_ref().map(|body| (index, body)))
        .flat_map(|(index, body)| {
            body.insts
                .iter_enumerated()
                .filter(|(_, inst)| matches!(inst, InstData::Iconst { .. }))
                .map(move |(inst, _)| (index, inst))
        })
        .collect();
    if candidates.is_empty() {
        return;
    }
    let (func, inst) = *prng.pick(&candidates);
    if let Some(InstData::Iconst { imm, .. }) = module.funcs[func].body.as_mut().map(|body| &mut body.insts[inst]) {
        *imm ^= 1;
    }
}

pub fn check(seed: u64, stats: &mut Stats) -> Result<(), Violation> {
    let generated = generate(seed);
    let mut prng = Prng::new(seed ^ 0x6c74_6f66_6173_7431);
    let scenario = scenario(&generated.module, &generated.exports, &mut prng);
    let Ok(upstream) = link_modules_owned(scenario.units.clone()) else {
        return Ok(());
    };
    let exported: BTreeSet<&str> = scenario.keep.iter().map(String::as_str).collect();
    let always = |name: &str| name.ends_with('3');
    let keep = |name: &str| exported.contains(name) || always(name);
    let none = BTreeMap::new();
    for target in [Target::X86_64Linux, Target::Aarch64Linux] {
        let context = KeyContext {
            target,
            opt: OptLevel::Speed,
            salt: [seed as u8 ^ 0x5a; SALT_BYTES],
        };
        let image = summarize(&upstream, &context, &none, &always, THREADS);
        if encode_image(&image, 2, 1) != encode_image(&image, 2, THREADS) {
            return Err(violation(
                "LtoImageThreads",
                seed,
                "the image encodes differently on 1 and 3 threads".to_string(),
                &upstream,
            ));
        }
        let decoded = decode_image(&encode_image(&image, 2, THREADS), THREADS)
            .map_err(|error| violation("LtoImageDecode", seed, error, &upstream))?;
        if decoded != image {
            return Err(violation(
                "LtoImageRoundTrip",
                seed,
                "decode(encode(image)) differs".to_string(),
                &upstream,
            ));
        }
        let helpers: BTreeMap<String, Precompiled> = scenario
            .helper_target
            .iter()
            .map(|callee| (HELPER.to_string(), helper_for(target, callee)))
            .collect();
        let store = MemoryStore::default();
        let mut own = scenario.own.clone();
        for round in 0..2 {
            let identities = round == 1;
            let reference = reference_link_and_generate(ReferenceInput {
                upstream: upstream.clone(),
                upstream_precompiled: &none,
                own: own.clone(),
                own_precompiled: &helpers,
                keep: &keep,
                context: &context,
                store: &store,
                threads: THREADS,
                identities,
            });
            let reference = match reference {
                Ok((bytes, _)) => bytes,
                Err(LtoError::Backend(BackendError::Unsupported { what, .. })) => {
                    *stats.unsupported.entry(format!("lto: {what}")).or_insert(0) += 1;
                    break;
                }
                Err(LtoError::Link(_)) => break,
                Err(error) => return Err(violation("LtoReference", seed, format!("{target:?}: {error}"), &own)),
            };
            let fast = link_and_generate(&LtoInput {
                image: &decoded,
                own: &own,
                own_precompiled: &helpers,
                exported: &exported,
                always_kept: &always,
                context: &context,
                store: &store,
                threads: THREADS,
                identities,
                pack: None,
                upstream: None,
            });
            match fast {
                Ok((bytes, fast_stats)) if bytes == reference => {
                    stats.keys += fast_stats.functions as u64;
                    if let Some(callee) = &scenario.helper_target
                        && !defines(&bytes, callee)
                    {
                        return Err(violation(
                            "LtoHelperTargetPruned",
                            seed,
                            format!("{target:?} round {round}: {callee}, referenced only by a precompiled helper, is not defined"),
                            &own,
                        ));
                    }
                    let mut entries: Vec<(Key, Vec<u8>)> = store
                        .records
                        .lock()
                        .expect("store lock")
                        .iter()
                        .map(|(key, bytes)| (*key, bytes.clone()))
                        .collect();
                    let packed = build_pack(&mut entries);
                    let pack = Pack::parse(&packed).map_err(|error| violation("LtoPackParse", seed, error, &own))?;
                    let empty = MemoryStore::default();
                    let from_pack = link_and_generate(&LtoInput {
                        image: &decoded,
                        own: &own,
                        own_precompiled: &helpers,
                        exported: &exported,
                        always_kept: &always,
                        context: &context,
                        store: &empty,
                        threads: THREADS,
                        identities,
                        pack: Some(&pack),
                        upstream: None,
                    });
                    let cold_store = MemoryStore::default();
                    let from_upstream = link_and_generate(&LtoInput {
                        image: &decoded,
                        own: &own,
                        own_precompiled: &helpers,
                        exported: &exported,
                        always_kept: &always,
                        context: &context,
                        store: &cold_store,
                        threads: THREADS,
                        identities,
                        pack: None,
                        upstream: Some(&upstream),
                    });
                    match from_upstream {
                        Ok((bytes, _)) if bytes == reference => {}
                        Ok(_) => {
                            return Err(violation(
                                "LtoUpstreamMismatch",
                                seed,
                                format!(
                                    "{target:?} round {round}: compiling upstream misses from the upstream module differs from the reference"
                                ),
                                &own,
                            ));
                        }
                        Err(error) => {
                            return Err(violation(
                                "LtoUpstreamError",
                                seed,
                                format!("{target:?} round {round}: {error}"),
                                &own,
                            ));
                        }
                    }
                    match from_pack {
                        Ok((bytes, _)) if bytes == reference => {}
                        Ok(_) => {
                            return Err(violation(
                                "LtoPackMismatch",
                                seed,
                                format!("{target:?} round {round}: the object built from the record pack differs from the reference"),
                                &own,
                            ));
                        }
                        Err(error) => return Err(violation("LtoPackError", seed, format!("{target:?} round {round}: {error}"), &own)),
                    }
                }
                Ok((bytes, fast_stats)) => {
                    return Err(violation(
                        "LtoFastMismatch",
                        seed,
                        format!(
                            "{target:?} round {round}: incremental LTO object ({} bytes, {fast_stats:?}) differs from the reference ({} bytes)",
                            bytes.len(),
                            reference.len()
                        ),
                        &own,
                    ));
                }
                Err(error) => return Err(violation("LtoFastError", seed, format!("{target:?} round {round}: {error}"), &own)),
            }
            edit_constant(&mut own, &mut prng);
        }
    }
    check_cross_cgu_icf_spec(seed)?;
    check_cross_cgu_cold_and_always(seed)?;
    check_archive_icf_linker_gc(seed)?;
    check_multicrate_rlib_live_patch(seed)?;
    Ok(())
}

fn check_cross_cgu_icf_spec(seed: u64) -> Result<(), Violation> {
    let k1 = ((seed.wrapping_mul(0x9e37_79b9_7f4a_7c15)) ^ 0x1234_5678_9abc_def0) as i64;
    let k2 = ((seed.wrapping_mul(0xbf58_476d_1ce4_e5b9)) | 1) as i64;
    let k3 = ((seed.wrapping_add(31)).wrapping_mul(0x2545_f491_4f6c_dd1d)) as i64;
    let upstream_text = format!(
        r#"func f0 "icf_alpha" export default c (i64, i64) -> (i64) {{
block0(v0: i64, v1: i64):
    v2 = iconst.i64 {k1}
    v3 = iconst.i64 {k2}
    v4 = iadd.i64 v0, v2
    v5 = imul.i64 v1, v3
    v6 = bxor.i64 v4, v5
    v7 = iconst.i64 3
    v8 = ushr.i64 v0, v7
    v9 = iadd.i64 v6, v8
    return v9
}}
func f1 "icf_beta" export default c (i64, i64) -> (i64) {{
block0(v0: i64, v1: i64):
    v2 = iconst.i64 {k1}
    v3 = iconst.i64 {k2}
    v4 = iadd.i64 v0, v2
    v5 = imul.i64 v1, v3
    v6 = bxor.i64 v4, v5
    v7 = iconst.i64 3
    v8 = ushr.i64 v0, v7
    v9 = iadd.i64 v6, v8
    return v9
}}
func f2 "icf_near" export default c (i64, i64) -> (i64) {{
block0(v0: i64, v1: i64):
    v2 = iconst.i64 {k1}
    v3 = iconst.i64 {k2}
    v4 = iadd.i64 v0, v2
    v5 = imul.i64 v1, v3
    v6 = bxor.i64 v4, v5
    v7 = iconst.i64 3
    v8 = sshr.i64 v0, v7
    v9 = iadd.i64 v6, v8
    return v9
}}
func f3 "spec_hot" export default c (i64, i64) -> (i64) {{
block0(v0: i64, v1: i64):
    v2 = iconst.i64 0
    v3 = icmp eq v1, v2
    brif v3, block1, block2
block1:
    v4 = iconst.i64 {k3}
    v5 = iadd.i64 v0, v4
    return v5
block2:
    v6 = iconst.i64 1
    v7 = icmp eq v1, v6
    brif v7, block3, block4
block3:
    v8 = iconst.i64 {k2}
    v9 = bxor.i64 v0, v8
    return v9
block4:
    v10 = imul.i64 v0, v1
    return v10
}}
"#
    );
    let own_text = r#"func f0 "icf_alpha" import default c (i64, i64) -> (i64)
func f1 "icf_beta" import default c (i64, i64) -> (i64)
func f2 "icf_near" import default c (i64, i64) -> (i64)
func f3 "spec_hot" import default c (i64, i64) -> (i64)
func f4 "cgu_entry" export default c (i64, i64) -> (i64) {
block0(v0: i64, v1: i64):
    v2 = call f0(v0, v1)
    v3 = call f1(v1, v0)
    v4 = call f2(v0, v1)
    v5 = iconst.i64 0
    v6 = call f3(v0, v5)
    v7 = iconst.i64 1
    v8 = call f3(v1, v7)
    v9 = iadd.i64 v2, v3
    v10 = bxor.i64 v9, v4
    v11 = iadd.i64 v10, v6
    v12 = bxor.i64 v11, v8
    return v12
}
"#;
    let upstream = nanorust_ir::parse_module(&upstream_text).expect("valid upstream lto stress");
    let own = nanorust_ir::parse_module(own_text).expect("valid own lto stress");
    let exported: BTreeSet<&str> = BTreeSet::from(["cgu_entry"]);
    let always = |_name: &str| false;
    let keep = |name: &str| exported.contains(name);
    let none = BTreeMap::new();
    let context = KeyContext {
        target: Target::X86_64Linux,
        opt: OptLevel::Speed,
        salt: [seed as u8 ^ 0x3c; SALT_BYTES],
    };
    let image = summarize(&upstream, &context, &none, &always, THREADS);
    let decoded =
        decode_image(&encode_image(&image, 2, THREADS), THREADS).map_err(|error| violation("LtoIcfImageDecode", seed, error, &upstream))?;
    let reference_ir =
        link_modules_owned(vec![upstream.clone(), own.clone()]).map_err(|error| violation("LtoIcfLink", seed, format!("{error}"), &own))?;
    let mut test_ir = reference_ir.clone();
    if nanorust_sim_core::armed(nanorust_sim_core::Canary::LtoCrossCguIcfSpec)
        && let (Some(alpha), Some(near)) = (test_ir.func_by_name("icf_alpha"), test_ir.func_by_name("icf_near"))
    {
        test_ir.funcs[near].body = test_ir.funcs[alpha].body.clone();
    }
    nanorust_opt::optimize(&mut test_ir);
    let calls = vec![
        ("cgu_entry".to_string(), vec![0xffff_ffff_ffff_ff01u128, 17]),
        ("cgu_entry".to_string(), vec![0x8000_0000_0000_0015u128, seed as u128 + 3]),
        ("cgu_entry".to_string(), vec![seed as u128 + 9, 0xffff_ffff_ffff_fe99u128]),
    ];
    let want = super::check::interpret(&reference_ir, &calls);
    let got = super::check::interpret(&test_ir, &calls);
    for (w, g) in want.iter().zip(&got) {
        if w.result != g.result {
            return Err(violation(
                "LtoCrossCguIcfSpecMismatch",
                seed,
                format!("{}({:x?}): ref {:x?} vs lto {:x?}", w.name, w.args, w.result, g.result),
                &test_ir,
            ));
        }
    }
    let store = MemoryStore::default();
    let (ref_bytes, _) = reference_link_and_generate(ReferenceInput {
        upstream: upstream.clone(),
        upstream_precompiled: &none,
        own: own.clone(),
        own_precompiled: &none,
        keep: &keep,
        context: &context,
        store: &store,
        threads: THREADS,
        identities: true,
    })
    .map_err(|error| violation("LtoIcfRefCompile", seed, format!("{error}"), &own))?;
    let (fast_bytes, _) = link_and_generate(&LtoInput {
        image: &decoded,
        own: &own,
        own_precompiled: &none,
        exported: &exported,
        always_kept: &always,
        context: &context,
        store: &store,
        threads: THREADS,
        identities: true,
        pack: None,
        upstream: Some(&upstream),
    })
    .map_err(|error| violation("LtoIcfFastCompile", seed, format!("{error}"), &own))?;
    if fast_bytes != ref_bytes {
        return Err(violation(
            "LtoCrossCguIcfSpecObjectMismatch",
            seed,
            format!(
                "cross-CGU ICF/specialization LTO object ({} bytes) differs from reference ({} bytes)",
                fast_bytes.len(),
                ref_bytes.len()
            ),
            &own,
        ));
    }
    Ok(())
}

fn check_archive_icf_linker_gc(seed: u64) -> Result<(), Violation> {
    let k1 = ((seed.wrapping_mul(0x9e37_79b9_7f4a_7c15)) ^ 0x1122_3344_5566_7788) as i64;
    let k2 = ((seed.wrapping_mul(0xbf58_476d_1ce4_e5b9)) | 1) as i64;
    let archive_text = format!(
        r#"data d0 "dead_rodata" local default align 8 const bytes "0908070605040302"
func f0 "icf_live_a" export default c (i64, i64) -> (i64) {{
block0(v0: i64, v1: i64):
    v2 = iconst.i64 {k1}
    v3 = iadd.i64 v0, v2
    v4 = bxor.i64 v3, v1
    return v4
}}
func f1 "icf_live_b" export default c (i64, i64) -> (i64) {{
block0(v0: i64, v1: i64):
    v2 = iconst.i64 {k1}
    v3 = iadd.i64 v0, v2
    v4 = bxor.i64 v3, v1
    return v4
}}
func f2 "icf_distinct" export default c (i64, i64) -> (i64) {{
block0(v0: i64, v1: i64):
    v2 = iconst.i64 {k2}
    v3 = iadd.i64 v0, v2
    v4 = bxor.i64 v3, v1
    return v4
}}
func f3 "dead_archive_fn" export default c (i64) -> (i64) {{
block0(v0: i64):
    v1 = data_addr d0 + 0
    v2 = load.i64 [v1 + 0] align 8
    v3 = iadd.i64 v0, v2
    return v3
}}
"#
    );
    let app_text = r#"func f0 "icf_live_a" import default c (i64, i64) -> (i64)
func f1 "icf_live_b" import default c (i64, i64) -> (i64)
func f2 "icf_distinct" import default c (i64, i64) -> (i64)
func f3 "archive_entry" export default c (i64, i64) -> (i64) {
block0(v0: i64, v1: i64):
    v2 = call f0(v0, v1)
    v3 = call f1(v1, v0)
    v4 = call f2(v0, v1)
    v5 = iadd.i64 v2, v3
    v6 = bxor.i64 v5, v4
    return v6
}
"#;
    let upstream = nanorust_ir::parse_module(&archive_text).expect("valid archive icf upstream");
    let own = nanorust_ir::parse_module(app_text).expect("valid archive icf app");
    let none = BTreeMap::new();
    let exported: BTreeSet<&str> = BTreeSet::from(["archive_entry"]);
    let always = |_name: &str| false;
    let keep = |name: &str| exported.contains(name);
    let context = KeyContext {
        target: Target::X86_64Linux,
        opt: OptLevel::Speed,
        salt: [seed as u8 ^ 0x5a; SALT_BYTES],
    };
    let image_src = if nanorust_sim_core::armed(nanorust_sim_core::Canary::ArchiveIcfLinkerGc) {
        let mut bad = upstream.clone();
        if let Some(body) = bad.funcs[FuncId(2)].body.as_mut() {
            for inst in &mut body.insts {
                if let nanorust_ir::InstData::Iconst { imm, .. } = inst
                    && *imm == k2 as u128
                {
                    *imm = k1 as u128;
                    break;
                }
            }
        }
        bad
    } else {
        upstream.clone()
    };
    let image = summarize(&image_src, &context, &none, &always, THREADS);
    let decoded =
        decode_image(&encode_image(&image, 2, THREADS), THREADS).map_err(|error| violation("ArchiveIcfDecode", seed, error, &upstream))?;
    let store = MemoryStore::default();
    let (ref_bytes, _) = reference_link_and_generate(ReferenceInput {
        upstream: upstream.clone(),
        upstream_precompiled: &none,
        own: own.clone(),
        own_precompiled: &none,
        keep: &keep,
        context: &context,
        store: &store,
        threads: THREADS,
        identities: true,
    })
    .map_err(|error| violation("ArchiveIcfRefCompile", seed, format!("{error}"), &own))?;
    let (fast_bytes, _) = link_and_generate(&LtoInput {
        image: &decoded,
        own: &own,
        own_precompiled: &none,
        exported: &exported,
        always_kept: &always,
        context: &context,
        store: &store,
        threads: THREADS,
        identities: true,
        pack: None,
        upstream: Some(&image_src),
    })
    .map_err(|error| violation("ArchiveIcfFastCompile", seed, format!("{error}"), &own))?;
    if fast_bytes != ref_bytes {
        return Err(violation(
            "ArchiveIcfLinkerGcMismatch",
            seed,
            format!(
                "archive ICF/GC object ({} bytes) differs from reference ({} bytes)",
                fast_bytes.len(),
                ref_bytes.len()
            ),
            &own,
        ));
    }
    Ok(())
}

fn check_multicrate_rlib_live_patch(seed: u64) -> Result<(), Violation> {
    let v1_const = ((seed.wrapping_mul(0x9e37_79b9_7f4a_7c15)) & 0x7fff) as i64 + 101;
    let v2_const = v1_const + 17;
    let base_v1_text = format!(
        r#"func f0 "base_calc" export default c (i64) -> (i64) {{
block0(v0: i64):
    v1 = iconst.i64 {v1_const}
    v2 = iadd.i64 v0, v1
    return v2
}}
"#
    );
    let base_v2_text = format!(
        r#"func f0 "base_calc" export default c (i64) -> (i64) {{
block0(v0: i64):
    v1 = iconst.i64 {v2_const}
    v2 = iadd.i64 v0, v1
    return v2
}}
"#
    );
    let mid_text = r#"func f0 "base_calc" import default c (i64) -> (i64)
func f1 "mid_wrap" export default c (i64, i64) -> (i64) {
block0(v0: i64, v1: i64):
    v2 = call f0(v0)
    v3 = bxor.i64 v2, v1
    return v3
}
"#;
    let app_text = r#"func f0 "mid_wrap" import default c (i64, i64) -> (i64)
func f1 "app_main" export default c (i64, i64) -> (i64) {
block0(v0: i64, v1: i64):
    v2 = call f0(v0, v1)
    v3 = iconst.i64 3
    v4 = iadd.i64 v2, v3
    return v4
}
"#;
    let base_v1 = nanorust_ir::parse_module(&base_v1_text).expect("valid base v1");
    let base_v2 = nanorust_ir::parse_module(&base_v2_text).expect("valid base v2");
    let mid = nanorust_ir::parse_module(mid_text).expect("valid mid");
    let app = nanorust_ir::parse_module(app_text).expect("valid app");
    let up_v1 = link_modules_owned(vec![base_v1, mid.clone()]).expect("link v1 rlibs");
    let up_v2 = link_modules_owned(vec![base_v2, mid]).expect("link v2 rlibs");
    let none = BTreeMap::new();
    let exported: BTreeSet<&str> = BTreeSet::from(["app_main"]);
    let always = |_name: &str| false;
    let context = KeyContext {
        target: Target::X86_64Linux,
        opt: OptLevel::Speed,
        salt: [seed as u8 ^ 0xa5; SALT_BYTES],
    };
    let img_v1 = summarize(&up_v1, &context, &none, &always, THREADS);
    let img_v2 = summarize(&up_v2, &context, &none, &always, THREADS);
    let dec_v1 =
        decode_image(&encode_image(&img_v1, 2, THREADS), THREADS).map_err(|error| violation("MultiCrateDecodeV1", seed, error, &up_v1))?;
    let dec_v2 =
        decode_image(&encode_image(&img_v2, 2, THREADS), THREADS).map_err(|error| violation("MultiCrateDecodeV2", seed, error, &up_v2))?;
    let store = MemoryStore::default();
    let (v1_bytes, _) = link_and_generate(&LtoInput {
        image: &dec_v1,
        own: &app,
        own_precompiled: &none,
        exported: &exported,
        always_kept: &always,
        context: &context,
        store: &store,
        threads: THREADS,
        identities: true,
        pack: None,
        upstream: Some(&up_v1),
    })
    .map_err(|error| violation("MultiCrateV1Compile", seed, format!("{error}"), &app))?;
    let (patched_image, patched_up) = if nanorust_sim_core::armed(nanorust_sim_core::Canary::MultiCrateRlibLivePatch) {
        (&dec_v1, &up_v1)
    } else {
        (&dec_v2, &up_v2)
    };
    let (v2_patched, _) = link_and_generate(&LtoInput {
        image: patched_image,
        own: &app,
        own_precompiled: &none,
        exported: &exported,
        always_kept: &always,
        context: &context,
        store: &store,
        threads: THREADS,
        identities: true,
        pack: None,
        upstream: Some(patched_up),
    })
    .map_err(|error| violation("MultiCrateV2PatchedCompile", seed, format!("{error}"), &app))?;
    let fresh_store = MemoryStore::default();
    let (v2_clean, _) = link_and_generate(&LtoInput {
        image: &dec_v2,
        own: &app,
        own_precompiled: &none,
        exported: &exported,
        always_kept: &always,
        context: &context,
        store: &fresh_store,
        threads: THREADS,
        identities: true,
        pack: None,
        upstream: Some(&up_v2),
    })
    .map_err(|error| violation("MultiCrateV2CleanCompile", seed, format!("{error}"), &app))?;
    if v2_patched != v2_clean || v2_patched == v1_bytes {
        return Err(violation(
            "MultiCrateRlibLivePatchMismatch",
            seed,
            format!(
                "live-patched rlib output ({} bytes) failed clean v2 ({} bytes) or matched stale v1 ({} bytes)",
                v2_patched.len(),
                v2_clean.len(),
                v1_bytes.len()
            ),
            &app,
        ));
    }
    Ok(())
}

fn check_cross_cgu_cold_and_always(seed: u64) -> Result<(), Violation> {
    let k = ((seed.wrapping_mul(0x9e37_79b9_7f4a_7c15)) | 1) as i64;
    let mut big_body = format!(
        "block0(v0: i64, v1: i64):
    v2 = iconst.i64 {k}
"
    );
    let mut prev = String::from("v0");
    let mut vid = 3u32;
    for _ in 0..160 {
        let a = format!("v{vid}");
        vid += 1;
        let b = format!("v{vid}");
        vid += 1;
        big_body.push_str(&format!(
            "    {a} = imul.i64 {prev}, v2
    {b} = bxor.i64 {a}, v1
"
        ));
        prev = b;
    }
    big_body.push_str(&format!(
        "    return {prev}
"
    ));
    let upstream_text = format!(
        r#"func f0 "cold_path" export default c () -> () cold {{
block0:
    return
}}
func f1 "big_always" export default c (i64, i64) -> (i64) inline_always {{
{big_body}}}
"#
    );
    let own_text = r#"func f0 "cold_path" import default c () -> () cold
func f1 "big_always" import default c (i64, i64) -> (i64) inline_always
func f2 "own_cold_always" export default c (i64, i64) -> (i64) {
block0(v0: i64, v1: i64):
    v2 = iconst.i64 0
    v3 = icmp eq v0, v2
    brif v3, block1, block2
block1:
    call f0()
    return v1
block2:
    v4 = call f1(v0, v1)
    return v4
}
"#;
    let upstream = nanorust_ir::parse_module(&upstream_text).expect("valid upstream cold/always");
    let own = nanorust_ir::parse_module(own_text).expect("valid own cold/always");
    let exported: BTreeSet<&str> = BTreeSet::from(["own_cold_always"]);
    let always = |_name: &str| false;
    let keep = |name: &str| exported.contains(name);
    let none = BTreeMap::new();
    let context = KeyContext {
        target: Target::X86_64Linux,
        opt: OptLevel::Speed,
        salt: [seed as u8 ^ 0x5a; SALT_BYTES],
    };
    let image = summarize(&upstream, &context, &none, &always, THREADS);
    let decoded = decode_image(&encode_image(&image, 2, THREADS), THREADS)
        .map_err(|error| violation("LtoColdAlwaysDecode", seed, error, &upstream))?;
    let store = MemoryStore::default();
    let (ref_bytes, _) = reference_link_and_generate(ReferenceInput {
        upstream: upstream.clone(),
        upstream_precompiled: &none,
        own: own.clone(),
        own_precompiled: &none,
        keep: &keep,
        context: &context,
        store: &store,
        threads: THREADS,
        identities: true,
    })
    .map_err(|error| violation("LtoColdAlwaysRef", seed, format!("{error}"), &own))?;
    let (fast_bytes, _) = link_and_generate(&LtoInput {
        image: &decoded,
        own: &own,
        own_precompiled: &none,
        exported: &exported,
        always_kept: &always,
        context: &context,
        store: &store,
        threads: THREADS,
        identities: true,
        pack: None,
        upstream: Some(&upstream),
    })
    .map_err(|error| violation("LtoColdAlwaysFast", seed, format!("{error}"), &own))?;
    if fast_bytes != ref_bytes {
        return Err(violation(
            "LtoColdAlwaysMismatch",
            seed,
            format!(
                "cold/always LTO object ({} bytes) differs from reference ({} bytes)",
                fast_bytes.len(),
                ref_bytes.len()
            ),
            &own,
        ));
    }
    Ok(())
}
