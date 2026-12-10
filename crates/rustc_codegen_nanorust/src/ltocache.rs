use crate::driver::{NanoModule, component, lto_threads, merge_for_lto, since_start, timing};
use nanorust_backend::Precompiled;
use nanorust_fncache::RecordStore;
use nanorust_fncache::{KeyContext, digest};
use nanorust_index::GrowableBitSet;
use nanorust_lto::{LtoError, LtoInput, Pack, build_pack, decode_image, encode_image, generate, prepare, summarize, write};
use std::collections::{BTreeMap, BTreeSet};
use std::os::unix::fs::MetadataExt;
use std::path::{Path, PathBuf};
use std::time::Instant;

pub const IMAGE_DIRECTORY: &str = "lto";
pub const IMAGE_SCHEMA: &[u8] = b"nanorust-lto-image-2";
pub const BOUND_NS_PER_IMAGE_BYTE_DIVISOR: u64 = 10;
pub const BOUND_NS_PER_FUNCTION_INCREMENTAL: u64 = 50;

pub enum Output {
    Object(Vec<u8>),
    Module(Box<NanoModule>),
}

fn enabled() -> bool {
    std::env::var("NANORUST_LTO_IMAGE").map_or(true, |value| value != "0")
        && std::env::var("NANORUST_LTO_PRUNE").map_or(true, |value| value != "0")
}

fn identity(rlibs: &[PathBuf], context: &KeyContext) -> Option<String> {
    let mut bytes: Vec<u8> = Vec::with_capacity(64 + rlibs.len() * 96);
    bytes.extend_from_slice(IMAGE_SCHEMA);
    bytes.extend_from_slice(format!("{:?} {:?}", context.target, context.opt).as_bytes());
    bytes.extend_from_slice(&context.salt);
    for rlib in rlibs {
        let metadata = std::fs::metadata(rlib).ok()?;
        let path = rlib.as_os_str().as_encoded_bytes();
        bytes.extend_from_slice(&(path.len() as u64).to_le_bytes());
        bytes.extend_from_slice(path);
        bytes.extend_from_slice(&metadata.len().to_le_bytes());
        bytes.extend_from_slice(&metadata.mtime().to_le_bytes());
        bytes.extend_from_slice(&metadata.mtime_nsec().to_le_bytes());
        bytes.extend_from_slice(&metadata.ino().to_le_bytes());
    }
    Some(digest(&bytes).hex())
}

fn write_pack(path: &Path, pack: Option<&Pack<'_>>, store: &crate::fncache::DirStore, keys: Vec<nanorust_fncache::Key>) {
    let mut entries: Vec<(nanorust_fncache::Key, Vec<u8>)> = Vec::with_capacity(keys.len());
    let mut record = Vec::new();
    for key in keys {
        if let Some(bytes) = pack.and_then(|pack| pack.get(key)) {
            entries.push((key, bytes.to_vec()));
        } else if store.get(key, &mut record) {
            entries.push((key, record.clone()));
        }
    }
    write_image(path, &build_pack(&mut entries));
}

fn write_image(path: &Path, bytes: &[u8]) {
    let Some(parent) = path.parent() else { return };
    if std::fs::create_dir_all(parent).is_err() {
        return;
    }
    let temporary = parent.join(format!(".image.{}.tmp", std::process::id()));
    if std::fs::write(&temporary, bytes).is_err() || std::fs::rename(&temporary, path).is_err() {
        let _ = std::fs::remove_file(&temporary);
    }
}

pub fn fat_lto(
    parts: Vec<NanoModule>,
    exported_symbols_for_lto: &[String],
    each_linked_rlib_for_lto: &[PathBuf],
    allow_merged_sections: bool,
) -> Result<Output, String> {
    let open = if enabled() && allow_merged_sections {
        crate::fncache::open()
    } else {
        None
    };
    let Some((store, salt)) = open else {
        return merge_for_lto(parts, exported_symbols_for_lto, each_linked_rlib_for_lto, allow_merged_sections)
            .map(|m| Output::Module(Box::new(m)));
    };
    let Some(first) = parts.first() else {
        return Err("nanorust: -C lto without modules".to_string());
    };
    if first.dump.is_some() || first.lower_only || !first.codegen || parts.iter().any(|part| !part.func_aligns.is_empty()) {
        return merge_for_lto(parts, exported_symbols_for_lto, each_linked_rlib_for_lto, allow_merged_sections)
            .map(|m| Output::Module(Box::new(m)));
    }
    let (target, opt) = (first.target, first.opt);
    let threads = lto_threads();
    since_start("crate modules lowered");
    let context = KeyContext { target, opt, salt };
    let mut own_precompiled: BTreeMap<String, Precompiled> = BTreeMap::new();
    let mut own_parts = Vec::with_capacity(parts.len());
    for part in parts {
        own_parts.push(part.module);
        own_precompiled.extend(part.precompiled);
    }
    let start = Instant::now();
    let mut own =
        nanorust_ir::link_modules_owned(own_parts).map_err(|error| format!("nanorust: linking the crate's modules for -C lto: {error}"))?;
    nanorust_backend::optimize_module_threads(&mut own, opt, threads).map_err(|error| error.to_string())?;
    timing(&format!("optimize own modules ({} functions)", own.funcs.len()), start);
    component("optimize", start, 0);
    let exported: BTreeSet<&str> = exported_symbols_for_lto.iter().map(String::as_str).collect();
    let identities = crate::fncache::identities();
    let image_path = crate::fncache::root()
        .zip(identity(each_linked_rlib_for_lto, &context))
        .map(|(root, id)| root.join(IMAGE_DIRECTORY).join(format!("{id}.img")));
    if let Some(path) = &image_path
        && let Ok(bytes) = std::fs::read(path)
    {
        let start = Instant::now();
        match decode_image(&bytes, threads) {
            Ok(image) if image.target == target && image.opt == opt && image.salt == salt => {
                timing(
                    &format!("load LTO image ({} functions, {} bytes)", image.funcs.len(), bytes.len()),
                    start,
                );
                component("lto-image", start, bytes.len() as u64 / BOUND_NS_PER_IMAGE_BYTE_DIVISOR);
                let pack_path = path.with_extension("pack");
                let pack_bytes = std::fs::read(&pack_path).ok();
                let pack = pack_bytes.as_deref().and_then(|bytes| Pack::parse(bytes).ok());
                let start = Instant::now();
                let input = LtoInput {
                    image: &image,
                    own: &own,
                    own_precompiled: &own_precompiled,
                    exported: &exported,
                    always_kept: &crate::lto::always_kept,
                    context: &context,
                    store: &store,
                    threads,
                    identities,
                    pack: pack.as_ref(),
                    upstream: None,
                };
                let incremental = incremental_phases(&input, start);
                match incremental {
                    Ok((object, stats, image_keys)) => {
                        if pack.is_none() || stats.pack_misses > 0 {
                            let start = Instant::now();
                            write_pack(&pack_path, pack.as_ref(), &store, image_keys);
                            timing("write LTO record pack", start);
                        }
                        timing(&format!("incremental LTO: {stats:?}"), start);
                        return Ok(Output::Object(object));
                    }
                    Err(LtoError::Miss { symbol }) => timing(&format!("incremental LTO has no record for {symbol}; full LTO"), start),
                    Err(error) => return Err(format!("nanorust: incremental LTO: {error}")),
                }
            }
            Ok(_) => {}
            Err(error) => timing(&format!("LTO image unreadable ({error}); full LTO"), start),
        }
    }
    let start = Instant::now();
    let upstream = crate::lto::load_upstream(each_linked_rlib_for_lto, threads)?;
    timing(&format!("load {} upstream IR units", upstream.units.len()), start);
    component("lto-load", start, 0);
    let foreign = upstream.without_ir.iter().any(|path| !crate::lto::in_sysroot(path));
    let mut upstream_precompiled: BTreeMap<String, Precompiled> = BTreeMap::new();
    let mut units = Vec::with_capacity(upstream.units.len());
    let mut upstream_aligns: BTreeMap<String, u32> = BTreeMap::new();
    for (module, helpers, aligns) in upstream.units {
        units.push(module);
        upstream_precompiled.extend(helpers);
        for (name, align) in aligns {
            upstream_aligns
                .entry(name)
                .and_modify(|cur| *cur = (*cur).max(align))
                .or_insert(align);
        }
    }
    if units.is_empty() || foreign || !upstream_aligns.is_empty() {
        let merged_upstream = !units.is_empty();
        let mut precompiled = own_precompiled;
        precompiled.extend(upstream_precompiled);
        let mut ir = Vec::with_capacity(1 + units.len());
        ir.push(own);
        ir.extend(units);
        let mut linked = nanorust_ir::link_modules_owned(ir).map_err(|error| format!("nanorust: linking modules for -C lto: {error}"))?;
        if merged_upstream && opt == nanorust_backend::OptLevel::Speed {
            if crate::lower::verify_ir_enabled() {
                nanorust_backend::optimize_module_threads(&mut linked, opt, threads).map_err(|error| error.to_string())?;
            } else {
                nanorust_backend::optimize_module_unchecked(&mut linked, opt, threads, &mut || {});
            }
        }
        return Ok(Output::Module(Box::new(NanoModule {
            module: linked,
            target,
            opt,
            dump: None,
            lower_only: false,
            codegen: true,
            precompiled,
            func_aligns: upstream_aligns,
            mono_hits: Vec::new(),
            mono_misses: Vec::new(),
            preopt_pending: Vec::new(),
            local_crate_suffix: None,
            threads,
            optimized: true,
            embed_ir: false,
            merged_sections: false,
            shared_compiled: None,
            shared_funcs: GrowableBitSet::new_empty(),
        })));
    }
    let start = Instant::now();
    let mut upstream_module =
        nanorust_ir::link_modules_owned(units).map_err(|error| format!("nanorust: linking upstream modules for -C lto: {error}"))?;
    timing(&format!("link {} upstream functions", upstream_module.funcs.len()), start);
    if opt == nanorust_backend::OptLevel::Speed {
        let opt_start = Instant::now();
        if crate::lower::verify_ir_enabled() {
            nanorust_backend::optimize_module_threads(&mut upstream_module, opt, threads).map_err(|error| error.to_string())?;
        } else {
            nanorust_backend::optimize_module_unchecked(&mut upstream_module, opt, threads, &mut || {});
        }
        timing(&format!("optimize {} upstream functions", upstream_module.funcs.len()), opt_start);
    }
    component("lto-link", start, 0);
    let start = Instant::now();
    let image = summarize(&upstream_module, &context, &upstream_precompiled, &crate::lto::always_kept, threads);
    timing("summarize upstream for the LTO image", start);
    if let Some(path) = &image_path {
        write_image(path, &encode_image(&image, nanorust_lto::CHUNK_ITEMS, threads));
        timing("write LTO image", start);
    }
    let start = Instant::now();
    let input = LtoInput {
        image: &image,
        own: &own,
        own_precompiled: &own_precompiled,
        exported: &exported,
        always_kept: &crate::lto::always_kept,
        context: &context,
        store: &store,
        threads,
        identities,
        pack: None,
        upstream: Some(&upstream_module),
    };
    let (object, stats, image_keys) = incremental_phases(&input, start).map_err(|error| match error {
        LtoError::Backend(nanorust_backend::BackendError::Unsupported { symbol, what }) => {
            format!("{} {what} (in {symbol})", crate::UNSUPPORTED_PREFIX)
        }
        other => format!("nanorust: LTO: {other}"),
    })?;
    timing(&format!("full LTO: {stats:?}"), start);
    component("lto-full", start, 0);
    if let Some(path) = &image_path {
        let start = Instant::now();
        write_pack(&path.with_extension("pack"), None, &store, image_keys);
        timing("write LTO record pack", start);
    }
    Ok(Output::Object(object))
}

fn incremental_phases(
    input: &LtoInput<'_>,
    start: Instant,
) -> Result<(Vec<u8>, nanorust_lto::FastStats, Vec<nanorust_fncache::Key>), LtoError> {
    let mut prepared = prepare(input)?;
    timing("incremental LTO: link and prune", start);
    component(
        "lto-link",
        start,
        prepared.stats.functions as u64 * BOUND_NS_PER_FUNCTION_INCREMENTAL,
    );
    let generate_start = Instant::now();
    let mut generated = generate(&mut prepared, input)?;
    let image_keys = generated.take_image_keys();
    timing("incremental LTO: function records", generate_start);
    component(
        "codegen",
        generate_start,
        prepared.stats.functions as u64 * BOUND_NS_PER_FUNCTION_INCREMENTAL,
    );
    let write_start = Instant::now();
    let object = write(&prepared, generated, input)?;
    timing("incremental LTO: write object", write_start);
    component("object", write_start, object.len() as u64 / BOUND_NS_PER_IMAGE_BYTE_DIVISOR);
    Ok((object, prepared.stats, image_keys))
}
