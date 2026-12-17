use crate::{Stats, Violation};
use nanorust_sim_core::{Canary, Check, Prng, armed};
use std::collections::BTreeMap;

const PAGE_SIZE: usize = 4096;

fn fail(kind: &str, seed: u64, detail: String) -> Violation {
    Violation {
        check: Check::StoreKeys,
        kind: kind.to_string(),
        seed,
        detail,
        reproducer: None,
    }
}

struct SimMmapAlloc {
    arena: Vec<u8>,
    cursor: usize,
    live: BTreeMap<usize, (usize, usize)>,
    freed: Vec<(usize, usize)>,
}

impl SimMmapAlloc {
    fn new(cap: usize) -> Self {
        Self {
            arena: vec![0u8; cap],
            cursor: 64,
            live: BTreeMap::new(),
            freed: Vec::new(),
        }
    }

    fn page_round(len: usize) -> usize {
        if armed(Canary::MmapAllocPageRoundDown) {
            len & !(PAGE_SIZE - 1)
        } else {
            len.div_ceil(PAGE_SIZE) * PAGE_SIZE
        }
    }

    fn size_class(size: usize) -> Option<usize> {
        if armed(Canary::MmapAllocSizeClassOverflow) {
            return Some(size.wrapping_add(15) & !15);
        }
        size.checked_add(15).map(|v| v & !15)
    }

    fn alloc(&mut self, size: usize, align: usize) -> usize {
        if size == 0 {
            return if armed(Canary::MmapAllocZeroSizeNull) { 0 } else { align.max(1) };
        }
        if let Some(pos) = self.freed.iter().position(|&(off, cap)| cap >= size && off % align == 0) {
            let (off, cap) = if armed(Canary::MmapAllocOverlapFreeReuse) {
                self.freed[pos]
            } else {
                self.freed.remove(pos)
            };
            self.live.insert(off, (size, cap));
            return off;
        }
        let eff_align = if armed(Canary::MmapAllocUnalignedBase) { 1 } else { align.max(1) };
        let base = (self.cursor + eff_align - 1) & !(eff_align - 1);
        let base = if armed(Canary::MmapAllocUnalignedBase) && align > 1 && base.is_multiple_of(align) {
            base + 1
        } else {
            base
        };
        let cap = Self::size_class(size).unwrap_or(size);
        let guard = if armed(Canary::MmapAllocGuardPageMissing) { 0 } else { 16 };
        let header_off = base.saturating_sub(16);
        if header_off + 8 <= self.arena.len() {
            self.arena[header_off..header_off + 8].copy_from_slice(&0xdead_beef_cafe_babe_u64.to_le_bytes());
        }
        self.cursor = base + cap + guard;
        self.live.insert(base, (size, cap));
        base
    }

    fn free(&mut self, ptr: usize) {
        if let Some((_, cap)) = self.live.remove(&ptr) {
            self.freed.push((ptr, cap));
        }
    }

    fn realloc(&mut self, ptr: usize, old_size: usize, new_size: usize, align: usize) -> usize {
        let new_ptr = self.alloc(new_size, align);
        let copy_len = old_size.min(new_size);
        let actual_copy = if armed(Canary::MmapAllocReallocDropsPrefix) && copy_len > 0 {
            copy_len - 1
        } else {
            copy_len
        };
        for i in 0..actual_copy {
            self.arena[new_ptr + i] = self.arena[ptr + i];
        }
        self.free(ptr);
        new_ptr
    }
}

fn check_mmap_allocator(seed: u64, rng: &mut Prng) -> Result<(), Violation> {
    let mut alloc = SimMmapAlloc::new(1 << 16);

    let z = alloc.alloc(0, 16);
    if z == 0 || z % 16 != 0 {
        return Err(fail(
            "MmapAllocZeroSized",
            seed,
            format!("zero-sized allocation returned invalid ptr {z:#x}"),
        ));
    }

    let rounded = SimMmapAlloc::page_round(4097);
    if rounded < 4097 || !rounded.is_multiple_of(PAGE_SIZE) {
        return Err(fail(
            "MmapAllocPageRound",
            seed,
            format!("page_round(4097) = {rounded}, expected 8192"),
        ));
    }

    if SimMmapAlloc::size_class(usize::MAX - 4).is_some() {
        return Err(fail(
            "MmapAllocSizeOverflow",
            seed,
            "size_class accepted overflowing request usize::MAX - 4".to_string(),
        ));
    }

    let p1 = alloc.alloc(64, 32);
    if !p1.is_multiple_of(32) {
        return Err(fail("MmapAllocAlign", seed, format!("32-byte aligned alloc returned {p1:#x}")));
    }
    let p2 = alloc.alloc(64, 32);
    if !p2.is_multiple_of(32) {
        return Err(fail("MmapAllocAlign32", seed, format!("32-byte aligned alloc returned {p2:#x}")));
    }
    let p2_hdr = u64::from_le_bytes(alloc.arena[p2 - 16..p2 - 8].try_into().expect("u64"));
    for i in 0..64 {
        alloc.arena[p1 + i] = (rng.next_u64() as u8) | 1;
    }
    let p2_hdr_after = u64::from_le_bytes(alloc.arena[p2 - 16..p2 - 8].try_into().expect("u64"));
    if p2_hdr != 0xdead_beef_cafe_babe || p2_hdr_after != p2_hdr || p1 + 64 + 16 > p2 {
        return Err(fail(
            "MmapAllocGuardCorrupt",
            seed,
            format!("adjacent allocation lacked 16B guard gap: p1={p1:#x} p2={p2:#x}"),
        ));
    }

    let orig_bytes: Vec<u8> = alloc.arena[p1..p1 + 48].to_vec();
    let p1_new = alloc.realloc(p1, 48, 96, 32);
    if alloc.arena[p1_new..p1_new + 48] != orig_bytes[..] {
        return Err(fail("MmapAllocReallocLostData", seed, "realloc dropped prefix bytes".to_string()));
    }

    let r1 = alloc.alloc(32, 32);
    let r2 = alloc.alloc(32, 32);
    if r1 == r2 {
        return Err(fail(
            "MmapAllocDoubleUse",
            seed,
            format!("freed block {r1:#x} handed out twice while live"),
        ));
    }
    Ok(())
}

fn apply_x86_pc32(s: i64, a: i64, p: i64) -> Result<i32, String> {
    let delta = s.wrapping_add(a).wrapping_sub(p);
    if armed(Canary::LdElfRelocPc32SignExtend) {
        return Ok(delta as i32);
    }
    i32::try_from(delta).map_err(|_| format!("R_X86_64_PC32 overflow: {delta:#x}"))
}

fn apply_x86_plt32(s: i64, a: i64, p: i64) -> i32 {
    let eff_a = if armed(Canary::LdElfRelocPlt32WrongAddend) { 0 } else { a };
    (s + eff_a - p) as i32
}

fn apply_x86_gotpcrel(got_slot: i64, sym_addr: i64, a: i64, p: i64) -> i32 {
    let target = if armed(Canary::LdElfRelocGotpcrelOffset) {
        sym_addr
    } else {
        got_slot
    };
    (target + a - p) as i32
}

fn apply_x86_tpoff32(sym_tls_off: i64, tls_mem_size: i64) -> i32 {
    let off = if armed(Canary::LdElfRelocTlsTpoffPositive) {
        tls_mem_size - sym_tls_off
    } else {
        sym_tls_off - tls_mem_size
    };
    off as i32
}

fn apply_a64_adrp(insn: u32, s: u64, p: u64) -> u32 {
    let s_page = s & !0xfff;
    let p_page = if armed(Canary::LdElfAarch64AdrpPageMask) { p } else { p & !0xfff };
    let delta = ((s_page as i64) - (p_page as i64)) >> 12;
    let imm = delta as u32;
    let immlo = (imm & 0x3) << 29;
    let immhi = ((imm >> 2) & 0x7ffff) << 5;
    (insn & 0x9f00_001f) | immlo | immhi
}

fn apply_a64_add_lo12(insn: u32, s: u64) -> u32 {
    let imm12 = (s as u32) & 0xfff;
    if armed(Canary::LdElfAarch64AddLo12Shift) {
        (insn & !0xfff) | imm12
    } else {
        (insn & !(0xfff << 10)) | (imm12 << 10)
    }
}

fn apply_a64_call26(insn: u32, s: u64, p: u64) -> Result<u32, String> {
    let delta = (s as i64) - (p as i64);
    let max_range = 1i64 << 27;
    if !armed(Canary::LdElfAarch64Call26Range) && (delta < -max_range || delta >= max_range || (delta & 3) != 0) {
        return Err(format!("R_AARCH64_CALL26 out of range: {delta:#x}"));
    }
    let imm26 = ((delta >> 2) as u32) & 0x03ff_ffff;
    Ok((insn & 0xfc00_0000) | imm26)
}

fn apply_macho_arm64_page21(insn: u32, s: u64, p: u64) -> Result<u32, String> {
    let s_page = (s & !0xfff) as i64;
    let p_page = (p & !0xfff) as i64;
    let pages = (s_page - p_page) >> 12;
    if armed(Canary::LdMachoArm64Page21Signed) && pages < 0 {
        return Err("negative page delta rejected".to_string());
    }
    let imm = pages as u32;
    let immlo = (imm & 0x3) << 29;
    let immhi = ((imm >> 2) & 0x7ffff) << 5;
    Ok((insn & 0x9f00_001f) | immlo | immhi)
}

fn apply_macho_arm64_pageoff12(insn: u32, s: u64, shift: u32) -> u32 {
    let eff_shift = if armed(Canary::LdMachoArm64Pageoff12Scale) { 0 } else { shift };
    let imm12 = (((s as u32) & 0xfff) >> eff_shift) & 0xfff;
    (insn & !(0xfff << 10)) | (imm12 << 10)
}

fn check_relocations(seed: u64) -> Result<(), Violation> {
    let base = 0x40_0000i64 + ((seed as i64 & 0xff) << 12);
    if apply_x86_pc32(base + (1i64 << 33), -4, base).is_ok() {
        return Err(fail(
            "LdElfPc32OverflowAccepted",
            seed,
            "R_X86_64_PC32 accepted 8GiB displacement".to_string(),
        ));
    }
    let plt_disp = apply_x86_plt32(base + 0x200, -4, base + 0x100);
    if plt_disp != 0xfc {
        return Err(fail("LdElfPlt32Addend", seed, format!("expected 0xfc, got {plt_disp:#x}")));
    }
    let got_disp = apply_x86_gotpcrel(base + 0x4000, base + 0x9000, -4, base + 0x100);
    if got_disp != 0x3efc {
        return Err(fail("LdElfGotpcrel", seed, format!("expected 0x3efc, got {got_disp:#x}")));
    }
    let tpoff = apply_x86_tpoff32(8, 32);
    if tpoff != -24 {
        return Err(fail("LdElfTlsTpoff", seed, format!("variant-II TPOFF32 expected -24, got {tpoff}")));
    }

    let adrp_base = 0x9000_0000u32;
    let pc = 0x40_1f80u64;
    let sym = 0x40_3040u64;
    let adrp = apply_a64_adrp(adrp_base, sym, pc);
    let want_adrp = 0x9000_0000u32 | (2u32 << 29);
    if adrp != want_adrp {
        return Err(fail(
            "LdElfA64Adrp",
            seed,
            format!("ADRP page mask mismatch: want {want_adrp:#010x}, got {adrp:#010x}"),
        ));
    }

    let add_base = 0x9100_0000u32;
    let add_insn = apply_a64_add_lo12(add_base, sym);
    let want_add = add_base | (0x040u32 << 10);
    if add_insn != want_add {
        return Err(fail(
            "LdElfA64AddLo12",
            seed,
            format!("ADD_ABS_LO12_NC mismatch: want {want_add:#010x}, got {add_insn:#010x}"),
        ));
    }

    if apply_a64_call26(0x9400_0000, pc + (1u64 << 28), pc).is_ok() {
        return Err(fail(
            "LdElfA64Call26Overflow",
            seed,
            "CALL26 accepted 256MiB displacement without veneer".to_string(),
        ));
    }

    let neg_page = apply_macho_arm64_page21(adrp_base, 0x1_0000_1000, 0x1_0000_4f00).map_err(|e| fail("LdMachoPage21Neg", seed, e))?;
    let expected_neg = {
        let imm = (-3i32) as u32;
        adrp_base | ((imm & 3) << 29) | (((imm >> 2) & 0x7ffff) << 5)
    };
    if neg_page != expected_neg {
        return Err(fail(
            "LdMachoPage21Mismatch",
            seed,
            format!("Mach-O PAGE21 want {expected_neg:#010x}, got {neg_page:#010x}"),
        ));
    }

    let ldr_x_base = 0xf940_0000u32;
    let ldr_insn = apply_macho_arm64_pageoff12(ldr_x_base, 0x1_0000_1040, 3);
    let want_ldr = ldr_x_base | ((0x040u32 >> 3) << 10);
    if ldr_insn != want_ldr {
        return Err(fail(
            "LdMachoPageoff12Scale",
            seed,
            format!("Mach-O PAGEOFF12 LDR X scale want {want_ldr:#010x}, got {ldr_insn:#010x}"),
        ));
    }
    Ok(())
}

pub fn check(seed: u64, stats: &mut Stats) -> Result<(), Violation> {
    let mut rng = Prng::new(seed ^ 0x414c_4c4f_435f_5245);
    check_mmap_allocator(seed, &mut rng)?;
    check_relocations(seed)?;
    stats.keys += 16;
    Ok(())
}
