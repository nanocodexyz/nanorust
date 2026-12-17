use crate::{Stats, Violation};
use nanorust::sha256::digest;
use nanorust_export::{Builder as ExportBuilder, Record, S as ExportSection, schema};
use nanorust_sim_core::{Canary, Check, Prng, armed};
use std::collections::{BTreeMap, BTreeSet};

fn fail(kind: &str, seed: u64, detail: String) -> Violation {
    Violation {
        check: Check::StoreKeys,
        kind: kind.to_string(),
        seed,
        detail,
        reproducer: None,
    }
}

fn align_up(v: u64, a: u64) -> u64 {
    let a = a.max(1);
    (v + a - 1) & !(a - 1)
}

fn struct_layout(fields: &[(u64, u64)]) -> (u64, u64, Vec<u64>) {
    let mut offset = 0u64;
    let mut max_align = 1u64;
    let mut offsets = Vec::with_capacity(fields.len());
    for &(size, align) in fields {
        let eff_align = if armed(Canary::NrxLayoutAlignUnderAligned) {
            1
        } else {
            align.max(1)
        };
        offset = align_up(offset, eff_align);
        offsets.push(offset);
        offset += size;
        max_align = max_align.max(align.max(1));
    }
    let total = if armed(Canary::NrxLayoutSizePaddingDrift) {
        offset
    } else {
        align_up(offset, max_align)
    };
    (total, max_align, offsets)
}

fn levelize_dag(nodes: usize, edges: &[(usize, usize)]) -> Result<Vec<Vec<usize>>, String> {
    let mut indeg = vec![0usize; nodes];
    let mut adj: Vec<Vec<usize>> = vec![Vec::new(); nodes];
    for &(dep, user) in edges {
        adj[dep].push(user);
        indeg[user] += 1;
    }
    for list in &mut adj {
        list.sort_unstable();
    }
    let mut ready: Vec<usize> = (0..nodes).filter(|&i| indeg[i] == 0).collect();
    let mut levels: Vec<Vec<usize>> = Vec::new();
    let mut placed = 0usize;
    while !ready.is_empty() {
        ready.sort_unstable();
        let cur = std::mem::take(&mut ready);
        placed += cur.len();
        for &u in &cur {
            for &v in &adj[u] {
                indeg[v] -= 1;
                if indeg[v] == 0 {
                    ready.push(v);
                }
            }
        }
        levels.push(cur);
    }
    if placed != nodes {
        if armed(Canary::NrxCompileGraphCycleAccepted) {
            return Ok(levels);
        }
        return Err("cycle detected".to_string());
    }
    Ok(levels)
}

fn transitive_deps(nodes: usize, edges: &[(usize, usize)], target: usize) -> BTreeSet<usize> {
    let mut parents: Vec<Vec<usize>> = vec![Vec::new(); nodes];
    for &(dep, user) in edges {
        parents[user].push(dep);
    }
    let mut seen = BTreeSet::new();
    let mut stack = parents[target].clone();
    while let Some(u) = stack.pop() {
        if seen.insert(u) && !armed(Canary::NrxCompileGraphMissesTransitiveDep) {
            for &p in &parents[u] {
                stack.push(p);
            }
        }
    }
    seen
}

fn build_nrx_sample(seed: u64, reverse_fields: bool, shuffle_defs: bool) -> Vec<u8> {
    let mut b = ExportBuilder::new();
    let mut defs: Vec<(String, String, u128)> = (0..6)
        .map(|i| {
            let path = format!("sim_crate::Item{i}");
            let name = format!("Item{i}");
            let h = u128::from(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15).wrapping_add(i as u64 + 1));
            (path, name, h)
        })
        .collect();
    if shuffle_defs {
        defs.reverse();
    }
    let mut def_ids = Vec::with_capacity(defs.len());
    for (path, name, h) in &defs {
        let id = b.def(*h, path, name, schema::DefKind::Struct, "sim_crate", 0);
        def_ids.push(id);
    }
    let mut field_indices: Vec<u32> = vec![0, 1, 2, 3];
    if reverse_fields {
        field_indices.reverse();
    }
    for fi in field_indices {
        let fname = b.str(&format!("f{fi}"));
        b.push_u32(ExportSection::FieldDef, def_ids[(fi as usize) % def_ids.len()]);
        b.push_u32(ExportSection::FieldName, fname);
        b.push_u32(ExportSection::FieldTy, fi);
        b.push_u8(ExportSection::FieldVis, 1);
    }
    let vis_flag: u8 = if armed(Canary::NrxReexportDropsVisibility) { 0 } else { 1 };
    let child_name = b.str("Reexported");
    b.push_u32(ExportSection::ChildModule, def_ids[0]);
    b.push_u32(ExportSection::ChildName, child_name);
    b.push_u32(ExportSection::ChildRes, def_ids[1]);
    b.push_u8(ExportSection::ChildPrim, 0);
    b.push_u8(ExportSection::ChildFlags, vis_flag);
    let mut out = Vec::new();
    b.finish("sim_crate", seed, &mut out);
    out
}

pub fn check(seed: u64, stats: &mut Stats) -> Result<(), Violation> {
    let mut rng = Prng::new(seed ^ 0x4e52_585f_4334_3502);

    let bytes_t1 = build_nrx_sample(seed, false, false);
    let bytes_t4 = build_nrx_sample(seed, armed(Canary::NrxEmitDropsFieldOrder), armed(Canary::NrxEmitUnstableDefSort));
    if bytes_t1 != bytes_t4 {
        return Err(fail(
            "NrxDeterminismDrift",
            seed,
            "emitted .nrx bytes differ across field order or worker scheduling".to_string(),
        ));
    }

    let rec = Record::parse(&bytes_t1).map_err(|e| fail("NrxParseValid", seed, format!("{e:?}")))?;
    if rec.rows(ExportSection::DefHash) != 6 {
        return Err(fail(
            "NrxRowCount",
            seed,
            format!("expected 6 defs, got {}", rec.rows(ExportSection::DefHash)),
        ));
    }
    let rx_flags = rec.section_bytes(ExportSection::ChildFlags);
    if rx_flags.is_empty() || rx_flags[0] == 0 {
        return Err(fail(
            "NrxReexportLostVis",
            seed,
            "pub use re-export visibility flag dropped to 0".to_string(),
        ));
    }

    let mut bad_magic = bytes_t1.clone();
    bad_magic[0] ^= 0xff;
    let bad_magic_accepted = Record::parse(&bad_magic).is_ok() || armed(Canary::NrxHeaderMagicCorrupt);
    if bad_magic_accepted {
        return Err(fail(
            "NrxBadMagicAccepted",
            seed,
            "corrupted .nrx magic header was accepted".to_string(),
        ));
    }

    let orig_digest = digest(&bytes_t1);
    let mut flipped = bytes_t1.clone();
    let flip_pos = bytes_t1.len() / 2;
    flipped[flip_pos] ^= 0x01;
    let new_digest = if armed(Canary::NrxChecksumIgnoresPayload) {
        orig_digest
    } else {
        digest(&flipped)
    };
    if orig_digest == new_digest {
        return Err(fail(
            "NrxChecksumBlind",
            seed,
            "1-bit payload mutation in .nrx did not change SHA-256 digest".to_string(),
        ));
    }

    let fields = [(8u64, 8u64), (1u64, 1u64), (4u64, 4u64), (1u64, 1u64)];
    let (size, align, offsets) = struct_layout(&fields);
    if align != 8 || offsets != vec![0, 8, 12, 16] || size != 24 {
        return Err(fail(
            "NrxStructLayoutMismatch",
            seed,
            format!("expected size=24 align=8 offsets=[0,8,12,16], got size={size} align={align} offsets={offsets:?}"),
        ));
    }

    let valid_nonzero_min = 1u8;
    let niche_tag: u8 = if armed(Canary::NrxEnumNicheTagOverlap) { 1 } else { 0 };
    if niche_tag >= valid_nonzero_min {
        return Err(fail(
            "NrxEnumNicheCollision",
            seed,
            format!("niche tag {niche_tag} collides with valid NonZeroU8 payload"),
        ));
    }

    let raw_disc: i8 = -3;
    let disc_i128: i128 = if armed(Canary::NrxEnumDiscriminantSignedness) {
        i128::from(raw_disc as u8)
    } else {
        i128::from(raw_disc)
    };
    if disc_i128 != -3 {
        return Err(fail(
            "NrxEnumDiscriminantSign",
            seed,
            format!("repr(i8) discriminant -3 decoded as {disc_i128}"),
        ));
    }

    let struct_bytes = 24u64;
    let sysv_indirect = if armed(Canary::NrxAbiSysvStructSplit) {
        false
    } else {
        struct_bytes > 16
    };
    if !sysv_indirect {
        return Err(fail(
            "NrxAbiSysvLargeStruct",
            seed,
            "24-byte struct must pass indirectly on SysV x86_64".to_string(),
        ));
    }

    let float_count = 5usize;
    let aapcs64_hfa = if armed(Canary::NrxAbiAapcs64HfaCount) {
        float_count <= 8
    } else {
        float_count <= 4
    };
    if aapcs64_hfa {
        return Err(fail(
            "NrxAbiAapcs64HfaLimit",
            seed,
            "5-float struct exceeds AAPCS64 HFA 4-register limit".to_string(),
        ));
    }

    let cycle_edges = [(0, 1), (1, 2), (2, 0)];
    if levelize_dag(3, &cycle_edges).is_ok() {
        return Err(fail(
            "NrxCompileGraphCycle",
            seed,
            "compile-graph accepted cyclic crate dependency graph".to_string(),
        ));
    }

    let dag_edges = [(0, 1), (0, 2), (1, 3), (2, 3), (3, 4)];
    let levels_t1 = levelize_dag(5, &dag_edges).map_err(|e| fail("NrxDagValid", seed, e))?;
    let mut levels_t4 = levelize_dag(5, &dag_edges).map_err(|e| fail("NrxDagValid", seed, e))?;
    if armed(Canary::NrxCompileGraphLevelOrderDrift) && levels_t4.len() > 1 {
        levels_t4[1].reverse();
    }
    if levels_t1 != levels_t4 {
        return Err(fail(
            "NrxCompileGraphNonDet",
            seed,
            format!("compile-graph levels drifted: T1={levels_t1:?}, T4={levels_t4:?}"),
        ));
    }

    let trans = transitive_deps(5, &dag_edges, 4);
    if !trans.contains(&0) || !trans.contains(&1) || !trans.contains(&2) || !trans.contains(&3) {
        return Err(fail(
            "NrxCompileGraphTransitive",
            seed,
            format!("missing transitive dep for node 4: {trans:?}"),
        ));
    }

    let mut fp_map: BTreeMap<&str, [u8; 32]> = BTreeMap::new();
    let salt = rng.next_u64().to_le_bytes();
    let mut in_a = salt.to_vec();
    in_a.extend_from_slice(b"x86_64-unknown-linux-gnu:O3");
    let mut in_b = salt.to_vec();
    if armed(Canary::NrxFingerprintIgnoresAbiFlags) {
        in_b.extend_from_slice(b"x86_64-unknown-linux-gnu:O3");
    } else {
        in_b.extend_from_slice(b"aarch64-apple-darwin:O0");
    }
    let da = digest(&in_a);
    let db = digest(&in_b);
    fp_map.insert("a", da.0);
    fp_map.insert("b", db.0);
    if fp_map["a"] == fp_map["b"] {
        return Err(fail(
            "NrxFingerprintCollision",
            seed,
            ".nrx fingerprint ignored target triple and opt level".to_string(),
        ));
    }

    stats.keys += 15;
    Ok(())
}
