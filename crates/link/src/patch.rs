use crate::args::Options;
use crate::ehframe::{EhFrame, NONE as EH_NONE};
use crate::elf::{self, Sym, align_up, put_u32, put_u64};
use crate::image::{
    R_X86_64_32, R_X86_64_32S, R_X86_64_64, R_X86_64_DTPOFF32, R_X86_64_DTPOFF64, R_X86_64_GLOB_DAT, R_X86_64_GOTOFF64, R_X86_64_GOTPC32,
    R_X86_64_GOTPC64, R_X86_64_GOTPCREL, R_X86_64_GOTPCRELX, R_X86_64_GOTTPOFF, R_X86_64_NONE, R_X86_64_PC32, R_X86_64_PC64,
    R_X86_64_PLT32, R_X86_64_RELATIVE, R_X86_64_REX_GOTPCRELX, R_X86_64_TLSGD, R_X86_64_TLSLD, R_X86_64_TPOFF32, Relaxation, TlsGdRelax,
    TlsIeRelax, TlsLdRelax, is_tls_get_addr_symbol, relax, relax_tls_gd, relax_tls_ie, relax_tls_ld, relaxation, relocation_bytes,
    tls_gd_relaxation, tls_ie_relaxation, tls_ld_relaxation,
};
use crate::input::Object;
use crate::resolve::Linker;
use crate::state::{self, Header, InputRecord, State, SymbolRecord};
use crate::{FastMap, Files, Outcome, OutputFile};
use nanorust_index::DenseBitSet;

const GOT_ENTRY_BYTES: u64 = 8;
const PLT_STUB_BYTES: u64 = 16;
const NOTE_DESC_OFFSET: usize = 16;
const R_X86_64_DTPMOD64: u32 = 16;
const R_X86_64_TPOFF64: u32 = 18;
const BUILD_ID_BYTES: usize = 20;
const EH_HDR_HEADER_BYTES: u64 = 12;
const EH_HDR_ENTRY_BYTES: u64 = 8;
const EH_HDR_COUNT_OFFSET: usize = 8;
const STALE_SCAN_ENTRIES: usize = 1 << 14;
const TRAMPOLINE_BYTES: u64 = 5;
const SCRATCH_BYTES: u64 = 8;
const PATCH_SHARE_MAX_DIVISOR: u64 = 4;
const PATCH_ALWAYS_BYTES: u64 = 32 << 20;
const OPCODE_JUMP: u8 = 0xe9;
const UNPLACED: u64 = u64::MAX;

const EM_AARCH64: u16 = 183;
const R_AARCH64_NONE: u32 = 0;
const R_AARCH64_ABS64: u32 = 257;
const R_AARCH64_PREL32: u32 = 261;
const R_AARCH64_ADR_PREL_PG_HI21: u32 = 275;
const R_AARCH64_ADD_ABS_LO12_NC: u32 = 277;
const R_AARCH64_LDST8_ABS_LO12_NC: u32 = 278;
const R_AARCH64_JUMP26: u32 = 282;
const R_AARCH64_CALL26: u32 = 283;
const R_AARCH64_LDST16_ABS_LO12_NC: u32 = 284;
const R_AARCH64_LDST32_ABS_LO12_NC: u32 = 285;
const R_AARCH64_LDST64_ABS_LO12_NC: u32 = 286;
const R_AARCH64_LDST128_ABS_LO12_NC: u32 = 299;
const R_AARCH64_ADR_GOT_PAGE: u32 = 311;
const R_AARCH64_LD64_GOT_LO12_NC: u32 = 312;
const R_AARCH64_GLOB_DAT: u32 = 1025;
const R_AARCH64_RELATIVE: u32 = 1027;
const AARCH64_BRANCH_BYTES: u64 = 4;
const AARCH64_LONG_TRAMPOLINE_BYTES: u64 = 12;
const AARCH64_BRANCH_RANGE_BYTES: i64 = 1 << 27;
const AARCH64_ADRP_PAGE_RANGE: i64 = 1 << 20;

const MH_MAGIC_64: u32 = 0xfeed_facf;
const CPU_TYPE_ARM64: u32 = 0x0100_000c;
const MH_EXECUTE: u32 = 2;
const MACHO_HEADER_BYTES: usize = 32;
const MACHO_SEGMENT_64_BYTES: usize = 72;
const MACHO_SECTION_64_BYTES: usize = 80;
const MACHO_LINKEDIT_DATA_BYTES: usize = 16;
const MACHO_NLIST_64_BYTES: usize = 16;
const MACHO_PAGE_BYTES: u64 = 0x4000;
const LC_SEGMENT_64: u32 = 0x19;
const LC_SYMTAB: u32 = 0x02;
const LC_DYSYMTAB: u32 = 0x0b;
const LC_CODE_SIGNATURE: u32 = 0x1d;
const LC_DYLD_INFO: u32 = 0x22;
const LC_DYLD_INFO_ONLY: u32 = 0x8000_0022;
const LC_FUNCTION_STARTS: u32 = 0x26;
const LC_DATA_IN_CODE: u32 = 0x29;
const LC_DYLD_EXPORTS_TRIE: u32 = 0x8000_0033;
const LC_DYLD_CHAINED_FIXUPS: u32 = 0x8000_0034;
const VM_PROT_READ: u32 = 1;
const VM_PROT_WRITE: u32 = 2;
const VM_PROT_EXEC: u32 = 4;
const S_ATTR_PURE_INSTRUCTIONS: u32 = 0x8000_0000;
const S_ATTR_SOME_INSTRUCTIONS: u32 = 0x0000_0400;
const CSMAGIC_EMBEDDED_SIGNATURE: u32 = 0xfade_0cc0;
const CSMAGIC_CODEDIRECTORY: u32 = 0xfade_0c02;
const CSSLOT_CODEDIRECTORY: u32 = 0;
const CS_CD_VERSION: u32 = 0x0002_0400;
const CS_ADHOC: u32 = 0x0000_0002;
const CS_EXECSEG_MAIN_BINARY: u64 = 0x1;
const CS_HASH_SIZE_SHA256: u8 = 32;
const CS_HASHTYPE_SHA256: u8 = 2;
const CS_PAGE_SHIFT: u8 = 12;
const CS_PAGE_BYTES: usize = 1 << CS_PAGE_SHIFT;
const CS_SUPERBLOB_HEADER_BYTES: usize = 20;
const CS_CD_HEADER_BYTES: usize = 88;
const CS_SIGN_ALIGN_BYTES: u64 = 16;

#[derive(Clone, Copy)]
enum Resolved {
    Address(u64),
    Absolute(u64),
    Shared { plt: u64, dynsym: u32 },
    Zero,
}

type Target = (Resolved, Option<SymbolRecord>);
type Dynamics = (Vec<(u64, u64, i64)>, Vec<(u64, u64, i64)>);
type InputChanges = (Vec<(state::Identity, u64)>, Vec<(usize, u32)>, u64);

fn split_version(name: &[u8]) -> (&[u8], &[u8]) {
    match name.iter().position(|&byte| byte == b'@') {
        Some(at) => {
            let version = &name[at + 1..];
            (&name[..at], version.strip_prefix(b"@").unwrap_or(version))
        }
        None => (name, b""),
    }
}

fn fits_i32(value: i64) -> bool {
    value >= i32::MIN as i64 && value <= i32::MAX as i64
}

fn write_i32(bytes: &mut [u8], at: usize, value: i64) -> Option<()> {
    if !fits_i32(value) {
        return None;
    }
    put_u32(bytes, at, value as i32 as u32);
    Some(())
}

struct Site<'b> {
    bytes: &'b mut [u8],
    at: usize,
    place: u64,
    writable: bool,
}

fn patch_relocation_bytes(machine: u16, kind: u32) -> usize {
    if machine == EM_AARCH64 {
        match kind {
            R_AARCH64_ABS64 => 8,
            R_AARCH64_NONE => 0,
            _ => 4,
        }
    } else {
        relocation_bytes(kind)
    }
}

fn encode_aarch64_trampoline(at: u64, target: u64) -> Option<([u8; 12], usize)> {
    if at & 3 != 0 || target & 3 != 0 {
        return None;
    }
    let delta = (target as i64).wrapping_sub(at as i64);
    let mut out = [0u8; 12];
    if (-AARCH64_BRANCH_RANGE_BYTES..AARCH64_BRANCH_RANGE_BYTES).contains(&delta) {
        let insn = 0x1400_0000u32 | (((delta >> 2) as u32) & 0x03ff_ffff);
        put_u32(&mut out, 0, insn);
        return Some((out, AARCH64_BRANCH_BYTES as usize));
    }
    let page_delta = ((target as i64) & !0xfff).wrapping_sub((at as i64) & !0xfff);
    let imm21 = page_delta >> 12;
    if !(-AARCH64_ADRP_PAGE_RANGE..AARCH64_ADRP_PAGE_RANGE).contains(&imm21) {
        return None;
    }
    let immlo = ((imm21 as u32) & 0x3) << 29;
    let immhi = (((imm21 as u32) >> 2) & 0x7_ffff) << 5;
    let adrp = 0x9000_0000u32 | immlo | immhi | 16;
    let lo12 = (target as u32) & 0xfff;
    let add = 0x9100_0000u32 | (lo12 << 10) | (16 << 5) | 16;
    let br = 0xd61f_0200u32;
    put_u32(&mut out, 0, adrp);
    put_u32(&mut out, 4, add);
    put_u32(&mut out, 8, br);
    Some((out, AARCH64_LONG_TRAMPOLINE_BYTES as usize))
}

fn patch_aarch64_reloc(kind: u32, bytes: &mut [u8], at: usize, place: u64, target: u64, addend: i64) -> Option<()> {
    let value = (target as i64).wrapping_add(addend);
    match kind {
        R_AARCH64_NONE => Some(()),
        R_AARCH64_ABS64 => {
            if at.checked_add(8).is_none_or(|end| end > bytes.len()) {
                return None;
            }
            put_u64(bytes, at, value as u64);
            Some(())
        }
        R_AARCH64_PREL32 => {
            if at.checked_add(4).is_none_or(|end| end > bytes.len()) {
                return None;
            }
            write_i32(bytes, at, value.wrapping_sub(place as i64))
        }
        R_AARCH64_CALL26 | R_AARCH64_JUMP26 => {
            if at.checked_add(4).is_none_or(|end| end > bytes.len()) {
                return None;
            }
            let delta = value.wrapping_sub(place as i64);
            if delta & 3 != 0 || !(-AARCH64_BRANCH_RANGE_BYTES..AARCH64_BRANCH_RANGE_BYTES).contains(&delta) {
                return None;
            }
            let insn = elf::u32_at(bytes, at);
            let patched = (insn & 0xfc00_0000) | (((delta >> 2) as u32) & 0x03ff_ffff);
            put_u32(bytes, at, patched);
            Some(())
        }
        R_AARCH64_ADR_PREL_PG_HI21 | R_AARCH64_ADR_GOT_PAGE => {
            if at.checked_add(4).is_none_or(|end| end > bytes.len()) {
                return None;
            }
            let page_delta = (value & !0xfff).wrapping_sub((place as i64) & !0xfff);
            let imm21 = page_delta >> 12;
            if !(-AARCH64_ADRP_PAGE_RANGE..AARCH64_ADRP_PAGE_RANGE).contains(&imm21) {
                return None;
            }
            let insn = elf::u32_at(bytes, at);
            let immlo = ((imm21 as u32) & 0x3) << 29;
            let immhi = (((imm21 as u32) >> 2) & 0x7_ffff) << 5;
            let patched = (insn & 0x9f00_001f) | immlo | immhi;
            put_u32(bytes, at, patched);
            Some(())
        }
        R_AARCH64_ADD_ABS_LO12_NC | R_AARCH64_LDST8_ABS_LO12_NC => {
            if at.checked_add(4).is_none_or(|end| end > bytes.len()) {
                return None;
            }
            let imm12 = ((value as u64) & 0xfff) as u32;
            let insn = elf::u32_at(bytes, at);
            put_u32(bytes, at, (insn & !0x003f_fc00) | (imm12 << 10));
            Some(())
        }
        R_AARCH64_LDST16_ABS_LO12_NC => {
            if at.checked_add(4).is_none_or(|end| end > bytes.len()) || (value & 1) != 0 {
                return None;
            }
            let imm12 = (((value as u64) & 0xfff) >> 1) as u32;
            let insn = elf::u32_at(bytes, at);
            put_u32(bytes, at, (insn & !0x003f_fc00) | (imm12 << 10));
            Some(())
        }
        R_AARCH64_LDST32_ABS_LO12_NC => {
            if at.checked_add(4).is_none_or(|end| end > bytes.len()) || (value & 3) != 0 {
                return None;
            }
            let imm12 = (((value as u64) & 0xfff) >> 2) as u32;
            let insn = elf::u32_at(bytes, at);
            put_u32(bytes, at, (insn & !0x003f_fc00) | (imm12 << 10));
            Some(())
        }
        R_AARCH64_LDST64_ABS_LO12_NC | R_AARCH64_LD64_GOT_LO12_NC => {
            if at.checked_add(4).is_none_or(|end| end > bytes.len()) || (value & 7) != 0 {
                return None;
            }
            let imm12 = (((value as u64) & 0xfff) >> 3) as u32;
            let insn = elf::u32_at(bytes, at);
            put_u32(bytes, at, (insn & !0x003f_fc00) | (imm12 << 10));
            Some(())
        }
        R_AARCH64_LDST128_ABS_LO12_NC => {
            if at.checked_add(4).is_none_or(|end| end > bytes.len()) || (value & 15) != 0 {
                return None;
            }
            let imm12 = (((value as u64) & 0xfff) >> 4) as u32;
            let insn = elf::u32_at(bytes, at);
            put_u32(bytes, at, (insn & !0x003f_fc00) | (imm12 << 10));
            Some(())
        }
        _ => None,
    }
}

impl Patcher<'_, '_> {
    fn apply_aarch64(&self, kind: u32, addend: i64, site: Site, target: Target, plan: &mut Dynamics) -> Option<()> {
        let (resolved, record) = target;
        let Site {
            bytes,
            at,
            place,
            writable,
        } = site;
        let s = match resolved {
            Resolved::Address(value) | Resolved::Absolute(value) => value,
            Resolved::Shared { plt, .. } => plt,
            Resolved::Zero => 0,
        };
        let shared = matches!(resolved, Resolved::Shared { .. });
        match kind {
            R_AARCH64_NONE => Some(()),
            R_AARCH64_ABS64 => match resolved {
                Resolved::Address(_) => {
                    if !writable {
                        return None;
                    }
                    let val = (s as i64).wrapping_add(addend);
                    if self.header.base_vaddr == 0 {
                        plan.0.push((place, R_AARCH64_RELATIVE as u64, val));
                    }
                    put_u64(bytes, at, val as u64);
                    Some(())
                }
                Resolved::Shared { dynsym, .. } => {
                    if !writable || dynsym == state::NONE {
                        return None;
                    }
                    plan.1.push((place, ((dynsym as u64) << 32) | R_AARCH64_ABS64 as u64, addend));
                    put_u64(bytes, at, 0);
                    Some(())
                }
                _ => patch_aarch64_reloc(kind, bytes, at, place, s, addend),
            },
            R_AARCH64_CALL26 | R_AARCH64_JUMP26 => {
                let target_addr = if shared && s == 0 {
                    let Resolved::Shared { dynsym, .. } = resolved else {
                        return None;
                    };
                    if dynsym == state::NONE {
                        return None;
                    }
                    self.plt_or_new(record?, dynsym)?
                } else {
                    s
                };
                patch_aarch64_reloc(kind, bytes, at, place, target_addr, addend)
            }
            R_AARCH64_ADR_GOT_PAGE | R_AARCH64_LD64_GOT_LO12_NC => {
                let got = match record {
                    Some(rec) => self.got_or_new(rec, resolved)?,
                    None => match resolved {
                        Resolved::Address(addr) => self.got_for_address(addr)?,
                        Resolved::Absolute(val) => self.got_for_const(1, val, Resolved::Absolute(val))?,
                        Resolved::Zero => self.got_for_const(2, 0, Resolved::Zero)?,
                        Resolved::Shared { .. } => return None,
                    },
                };
                patch_aarch64_reloc(kind, bytes, at, place, got as u64, addend)
            }
            R_AARCH64_PREL32
            | R_AARCH64_ADR_PREL_PG_HI21
            | R_AARCH64_ADD_ABS_LO12_NC
            | R_AARCH64_LDST8_ABS_LO12_NC
            | R_AARCH64_LDST16_ABS_LO12_NC
            | R_AARCH64_LDST32_ABS_LO12_NC
            | R_AARCH64_LDST64_ABS_LO12_NC
            | R_AARCH64_LDST128_ABS_LO12_NC => patch_aarch64_reloc(kind, bytes, at, place, s, addend),
            _ => None,
        }
    }

    fn apply(&self, kind: u32, addend: i64, site: Site, target: Target, plan: &mut Dynamics) -> Option<()> {
        if self.machine == EM_AARCH64 {
            return self.apply_aarch64(kind, addend, site, target, plan);
        }
        let (resolved, record) = target;
        let Site {
            bytes,
            at,
            place,
            writable,
        } = site;
        let s = match resolved {
            Resolved::Address(value) | Resolved::Absolute(value) => value,
            Resolved::Shared { plt, .. } => plt,
            Resolved::Zero => 0,
        } as i64;
        let a = addend;
        let p = place as i64;
        let shared = matches!(resolved, Resolved::Shared { .. });
        match kind {
            R_X86_64_NONE => Some(()),
            R_X86_64_64 => match resolved {
                Resolved::Address(_) => {
                    if self.header.base_vaddr == 0 {
                        if !writable {
                            return None;
                        }
                        plan.0.push((place, R_X86_64_RELATIVE as u64, s.wrapping_add(a)));
                    }
                    put_u64(bytes, at, s.wrapping_add(a) as u64);
                    Some(())
                }
                Resolved::Shared { dynsym, .. } => {
                    if !writable || dynsym == state::NONE {
                        return None;
                    }
                    plan.1.push((place, ((dynsym as u64) << 32) | R_X86_64_64 as u64, a));
                    put_u64(bytes, at, 0);
                    Some(())
                }
                _ => {
                    put_u64(bytes, at, s.wrapping_add(a) as u64);
                    Some(())
                }
            },
            R_X86_64_PC32 | R_X86_64_PLT32 => {
                let target = if shared && s == 0 {
                    let Resolved::Shared { dynsym, .. } = resolved else {
                        return None;
                    };
                    if dynsym == state::NONE {
                        return None;
                    }
                    self.plt_or_new(record?, dynsym)? as i64
                } else {
                    s
                };
                write_i32(bytes, at, target.wrapping_add(a).wrapping_sub(p))
            }
            R_X86_64_GOTPCREL | R_X86_64_GOTPCRELX | R_X86_64_REX_GOTPCRELX => {
                let local = matches!(resolved, Resolved::Address(_));
                match relaxation(kind, bytes, at as u64, local) {
                    Relaxation::None => {
                        let got = match record {
                            Some(rec) => self.got_or_new(rec, resolved)?,
                            None => match resolved {
                                Resolved::Address(addr) => self.got_for_address(addr)?,
                                Resolved::Absolute(val) => self.got_for_const(1, val, Resolved::Absolute(val))?,
                                Resolved::Zero => self.got_for_const(2, 0, Resolved::Zero)?,
                                Resolved::Shared { .. } => return None,
                            },
                        };
                        write_i32(bytes, at, got.wrapping_add(a).wrapping_sub(p))
                    }
                    relaxed => relax(relaxed, bytes, at, s.wrapping_add(a).wrapping_sub(p)).ok(),
                }
            }
            R_X86_64_32 | R_X86_64_32S => {
                let addr_ok = self.header.base_vaddr != 0 && matches!(resolved, Resolved::Address(_));
                if !addr_ok && !matches!(resolved, Resolved::Absolute(_) | Resolved::Zero) {
                    return None;
                }
                let value = s.wrapping_add(a);
                if kind == R_X86_64_32 {
                    put_u32(bytes, at, u32::try_from(value).ok()?);
                    Some(())
                } else {
                    write_i32(bytes, at, value)
                }
            }
            R_X86_64_PC64 if !shared => {
                put_u64(bytes, at, s.wrapping_add(a).wrapping_sub(p) as u64);
                Some(())
            }
            R_X86_64_TLSGD => {
                let got = match record.and_then(|r| self.got(r.tls_gd)) {
                    Some(slot) => slot,
                    None => match record {
                        Some(rec) => self.tls_got_or_new((rec.hash, rec.check), resolved, true)?,
                        None => match resolved {
                            Resolved::Address(addr) => self.tls_got_or_new((0, addr), resolved, true)?,
                            _ => return None,
                        },
                    },
                };
                write_i32(bytes, at, got.wrapping_add(a).wrapping_sub(p))
            }
            R_X86_64_TLSLD => {
                let got = match self.got(self.header.tls_ld) {
                    Some(slot) => slot,
                    None => self.tls_ld_or_new()?,
                };
                write_i32(bytes, at, got.wrapping_add(a).wrapping_sub(p))
            }
            R_X86_64_GOTTPOFF => {
                let got = match record.and_then(|r| self.got(r.tp_off)) {
                    Some(slot) => slot,
                    None => match record {
                        Some(rec) => self.tls_got_or_new((rec.hash, rec.check), resolved, false)?,
                        None => match resolved {
                            Resolved::Address(addr) => self.tls_got_or_new((0, addr), resolved, false)?,
                            _ => return None,
                        },
                    },
                };
                write_i32(bytes, at, got.wrapping_add(a).wrapping_sub(p))
            }
            R_X86_64_DTPOFF32 => {
                let base = if !self.header.is_shared() && self.header.tls_ld == state::NONE {
                    self.header.tp_base as i64
                } else {
                    self.header.tls_start as i64
                };
                write_i32(bytes, at, s.wrapping_add(a).wrapping_sub(base))
            }
            R_X86_64_DTPOFF64 => {
                let base = if !self.header.is_shared() && self.header.tls_ld == state::NONE {
                    self.header.tp_base as i64
                } else {
                    self.header.tls_start as i64
                };
                put_u64(bytes, at, s.wrapping_add(a).wrapping_sub(base) as u64);
                Some(())
            }
            R_X86_64_TPOFF32 if !shared && !self.header.is_shared() => {
                write_i32(bytes, at, s.wrapping_add(a).wrapping_sub(self.header.tp_base as i64))
            }
            R_X86_64_GOTOFF64 => {
                put_u64(bytes, at, s.wrapping_add(a).wrapping_sub(self.header.got_start as i64) as u64);
                Some(())
            }
            R_X86_64_GOTPC32 => write_i32(bytes, at, (self.header.got_start as i64).wrapping_add(a).wrapping_sub(p)),
            R_X86_64_GOTPC64 => {
                put_u64(bytes, at, (self.header.got_start as i64).wrapping_add(a).wrapping_sub(p) as u64);
                Some(())
            }
            _ => None,
        }
    }
}

struct Patcher<'s, 'a> {
    state: &'s State<'a>,
    header: Header,
    machine: u16,
    got_used: std::cell::Cell<u32>,
    assigned: std::cell::RefCell<FastMap<(u64, u64), u32>>,
    new_slots: std::cell::RefCell<Vec<(u32, Resolved, u64)>>,
    tls_assigned: std::cell::RefCell<FastMap<(u64, u64, bool), u32>>,
    new_tls_slots: std::cell::RefCell<Vec<(u32, Resolved, bool)>>,
    tls_ld_slot: std::cell::Cell<u32>,
    new_tls_ld: std::cell::Cell<Option<u32>>,
    text_used: std::cell::Cell<u64>,
    plt_assigned: std::cell::RefCell<FastMap<u32, u64>>,
    new_plts: std::cell::RefCell<Vec<(u64, u64)>>,
}

struct Changed<'a> {
    object: Object<'a>,
    record: state::ObjectRecord,
    path: String,
    live: DenseBitSet<usize>,
    addresses: Vec<u64>,
    kept: DenseBitSet<usize>,
    old_functions: Vec<(u32, u64, u32)>,
    reused: Vec<(u64, u64)>,
}

#[derive(Default)]
struct Patch {
    data: Vec<u8>,
    writes: Vec<(u64, usize, usize)>,
    dynamics: Dynamics,
    fdes: Vec<(u64, u64)>,
    trampolines: Vec<u64>,
    symtab_updates: Vec<(u32, u64, u64)>,
    reused: Vec<(u64, u64)>,
    scratch: u64,
    state_edits: Vec<(u64, Vec<u8>)>,
}

impl Patch {
    fn push_write(&mut self, address: u64, bytes: &[u8]) {
        let offset = self.data.len();
        self.data.extend_from_slice(bytes);
        self.writes.push((address, offset, bytes.len()));
    }
}

fn class_of(flags: u64) -> usize {
    if flags & elf::SHF_EXECINSTR != 0 {
        0
    } else if flags & elf::SHF_WRITE == 0 {
        1
    } else {
        2
    }
}

impl<'s, 'a> Patcher<'s, 'a> {
    fn record(&self, name: &[u8], version: &[u8]) -> Option<SymbolRecord> {
        self.state.symbol(name, version)
    }

    fn got_or_new(&self, record: SymbolRecord, resolved: Resolved) -> Option<i64> {
        if record.got != state::NONE {
            return self.got(record.got);
        }
        if let Resolved::Shared { dynsym, .. } = resolved
            && dynsym == state::NONE
        {
            return None;
        }
        let key = (record.hash, record.check);
        let slot = self.assigned.borrow().get(&key).copied();
        let slot = match slot {
            Some(slot) => slot,
            None => {
                let slot = self.got_used.get();
                if slot >= self.header.got_capacity {
                    return None;
                }
                self.got_used.set(slot + 1);
                self.assigned.borrow_mut().insert(key, slot);
                self.new_slots.borrow_mut().push((slot, resolved, record.got_offset));
                slot
            }
        };
        Some((self.header.got_start + slot as u64 * GOT_ENTRY_BYTES) as i64)
    }

    fn got_for_address(&self, address: u64) -> Option<i64> {
        self.got_for_const(0, address, Resolved::Address(address))
    }

    fn got_for_const(&self, tag: u64, value: u64, resolved: Resolved) -> Option<i64> {
        let key = (tag, value);
        let slot = self.assigned.borrow().get(&key).copied();
        let slot = match slot {
            Some(slot) => slot,
            None => {
                let slot = self.got_used.get();
                if slot >= self.header.got_capacity {
                    return None;
                }
                self.got_used.set(slot + 1);
                self.assigned.borrow_mut().insert(key, slot);
                self.new_slots.borrow_mut().push((slot, resolved, 0));
                slot
            }
        };
        Some((self.header.got_start + slot as u64 * GOT_ENTRY_BYTES) as i64)
    }

    fn plt_or_new(&self, record: SymbolRecord, dynsym: u32) -> Option<u64> {
        if let Some(&stub) = self.plt_assigned.borrow().get(&dynsym) {
            return Some(stub);
        }
        let got = self.got_or_new(record, Resolved::Shared { plt: 0, dynsym })? as u64;
        let offset = align_up(self.text_used.get(), PLT_STUB_BYTES);
        if offset + PLT_STUB_BYTES > self.header.grow_text[1] {
            return None;
        }
        self.text_used.set(offset + PLT_STUB_BYTES);
        let stub = self.header.grow_text[0] + offset;
        self.plt_assigned.borrow_mut().insert(dynsym, stub);
        self.new_plts.borrow_mut().push((stub, got));
        Some(stub)
    }

    fn got(&self, slot: u32) -> Option<i64> {
        if slot == state::NONE || slot >= self.header.got_slots {
            return None;
        }
        Some((self.header.got_start + slot as u64 * GOT_ENTRY_BYTES) as i64)
    }

    fn tls_got_or_new(&self, id: (u64, u64), resolved: Resolved, gd: bool) -> Option<i64> {
        let slots_needed = if gd { 2u32 } else { 1u32 };
        let key = (id.0, id.1, gd);
        if let Some(&slot) = self.tls_assigned.borrow().get(&key) {
            return Some((self.header.got_start + slot as u64 * GOT_ENTRY_BYTES) as i64);
        }
        let slot = self.got_used.get();
        if slot + slots_needed > self.header.got_capacity {
            return None;
        }
        self.got_used.set(slot + slots_needed);
        self.tls_assigned.borrow_mut().insert(key, slot);
        self.new_tls_slots.borrow_mut().push((slot, resolved, gd));
        Some((self.header.got_start + slot as u64 * GOT_ENTRY_BYTES) as i64)
    }

    fn tls_ld_or_new(&self) -> Option<i64> {
        let existing = self.tls_ld_slot.get();
        if existing != state::NONE {
            return Some((self.header.got_start + existing as u64 * GOT_ENTRY_BYTES) as i64);
        }
        let slot = self.got_used.get();
        if slot + 2 > self.header.got_capacity {
            return None;
        }
        self.got_used.set(slot + 2);
        self.tls_ld_slot.set(slot);
        self.new_tls_ld.set(Some(slot));
        Some((self.header.got_start + slot as u64 * GOT_ENTRY_BYTES) as i64)
    }

    fn grow(&mut self, class: usize, size: u64, align: u64) -> Result<u64, String> {
        let region = match class {
            0 => &mut self.header.grow_text,
            1 => &mut self.header.grow_rodata,
            _ => &mut self.header.grow_data,
        };
        let offset = align_up(region[2], align.max(1));
        if offset + size > region[1] {
            return Err(format!(
                "the growth region {class} is full ({} of {} bytes used, {size} more wanted)",
                region[2], region[1]
            ));
        }
        region[2] = offset + size;
        if class == 0 {
            self.text_used.set(region[2]);
        }
        Ok(region[0] + offset)
    }

    fn resolve_global(
        &self,
        changed: &[Changed],
        definitions: &FastMap<&[u8], (usize, u32)>,
        sym: &Sym,
        name: &[u8],
    ) -> Result<Target, String> {
        let (base, version) = if sym.shndx == elf::SHN_UNDEF {
            split_version(name)
        } else {
            (name, &b""[..])
        };
        let hash = state::symbol_key(base, version);
        let check = state::symbol_check(base, version);
        if let Some(record) = self.state.symbol_by_hash(hash, check) {
            let resolved = match record.kind {
                state::SYMBOL_DEFINED => Resolved::Address(record.value),
                state::SYMBOL_ABSOLUTE => Resolved::Absolute(record.value),
                state::SYMBOL_SHARED => Resolved::Shared {
                    plt: record.plt,
                    dynsym: record.dynsym,
                },
                state::SYMBOL_UNDEFINED if sym.weak() => Resolved::Zero,
                _ => Resolved::Zero,
            };
            if record.kind != state::SYMBOL_UNPLACED && record.kind != state::SYMBOL_UNDEFINED {
                return Ok((resolved, Some(record)));
            }
        }
        if let Some((index, address, got, symtab)) = self.state.address_by_hash(hash, check) {
            let record = SymbolRecord {
                hash,
                check,
                kind: state::SYMBOL_DEFINED,
                value: address,
                plt: 0,
                dynsym: state::NONE,
                got,
                tls_gd: state::NONE,
                tp_off: state::NONE,
                slot: 0,
                symtab,
                got_offset: self.state.address_got_offset(index),
            };
            return Ok((Resolved::Address(address), Some(record)));
        }
        if let Some(&(owner, index)) = definitions.get(base)
            && version.is_empty()
        {
            let definition = changed[owner].object.symbol(index);
            if definition.shndx == elf::SHN_ABS {
                return Ok((Resolved::Absolute(definition.value), None));
            }
            let address = changed[owner].addresses[definition.shndx as usize];
            if address != UNPLACED {
                return Ok((Resolved::Address(address.wrapping_add(definition.value)), None));
            }
        }
        if sym.weak() {
            return Ok((Resolved::Zero, None));
        }
        Err(format!("{} is not in the last link", String::from_utf8_lossy(name)))
    }

    fn resolve(
        &self,
        changed: &[Changed],
        definitions: &FastMap<&[u8], (usize, u32)>,
        cache: &mut [Option<Target>],
        owner: usize,
        index: u32,
    ) -> Result<Target, String> {
        if index == 0 {
            return Ok((Resolved::Zero, None));
        }
        let entry = &changed[owner];
        let sym = entry.object.symbol(index);
        let local = index < entry.object.first_global || sym.binding() == elf::STB_LOCAL;
        if local {
            if sym.shndx == elf::SHN_ABS {
                return Ok((Resolved::Absolute(sym.value), None));
            }
            if !sym.regular() {
                return Ok((Resolved::Zero, None));
            }
            let address = entry.addresses[sym.shndx as usize];
            if address == UNPLACED {
                return Err(format!(
                    "{}: a local reference to dropped section {} (live {})",
                    entry.path,
                    String::from_utf8_lossy(entry.object.section_name(sym.shndx)),
                    entry.live.contains(sym.shndx as usize)
                ));
            }
            return Ok((Resolved::Address(address.wrapping_add(sym.value)), None));
        }
        let slot = (index - entry.object.first_global) as usize;
        if let Some(hit) = cache[slot] {
            return Ok(hit);
        }
        let name = entry.object.symbol_name(&sym);
        let resolved = self.resolve_global(changed, definitions, &sym, name)?;
        cache[slot] = Some(resolved);
        Ok(resolved)
    }

    fn decide(&self, entry: &mut Changed) -> Result<(), String> {
        let object = &entry.object;
        let won: Vec<u64> = (entry.record.groups_first..entry.record.groups_first + entry.record.groups_count)
            .map(|index| self.state.group(index as usize))
            .collect();
        let count = object.sections.len();
        let mut discarded = DenseBitSet::new_empty(count);
        for section in 0..count as u32 {
            let header = object.sections[section as usize];
            if header.kind != elf::SHT_GROUP {
                continue;
            }
            let data = object.data(section);
            if data.len() < 4 || elf::u32_at(data, 0) & elf::GRP_COMDAT == 0 || header.info >= object.symbol_count() {
                continue;
            }
            let signature = state::hash_bytes(&[object.group_signature(header.info)]);
            if !won.contains(&signature) {
                for at in (4..data.len()).step_by(4) {
                    let member = elf::u32_at(data, at) as usize;
                    if member < discarded.domain_size() {
                        discarded.insert(member);
                    }
                }
            }
        }
        let mut live = DenseBitSet::new_empty(count);
        let mut work = Vec::new();
        for (section, header) in object.sections.iter().enumerate() {
            let alloc = header.flags & elf::SHF_ALLOC != 0 && !discarded.contains(section) && header.kind != elf::SHT_GROUP;
            if !alloc || object.name_is(section as u32, b".eh_frame") {
                continue;
            }
            if matches!(header.kind, elf::SHT_INIT_ARRAY | elf::SHT_FINI_ARRAY | elf::SHT_PREINIT_ARRAY)
                || object.name_starts(section as u32, b".init_array")
                || object.name_starts(section as u32, b".fini_array")
            {
                if header.size == 0 {
                    continue;
                }
                return Err(format!("{} has constructors or destructors", entry.path));
            }
            if header.flags & elf::SHF_GNU_RETAIN != 0
                || header.kind == elf::SHT_NOTE
                || object.name_starts(section as u32, b".gcc_except_table")
            {
                live.insert(section);
                work.push(section as u32);
            }
        }
        let mut global_defs: FastMap<&[u8], u32> = FastMap::default();
        for index in object.first_global..object.symbol_count() {
            let sym = object.symbol(index);
            if !sym.regular() || discarded.contains(sym.shndx as usize) {
                continue;
            }
            if object.sections[sym.shndx as usize].flags & elf::SHF_ALLOC == 0 {
                continue;
            }
            let name = object.symbol_name(&sym);
            global_defs.entry(name).or_insert(sym.shndx);
            let hash = state::symbol_key(name, b"");
            let check = state::symbol_check(name, b"");
            let was_placed = self
                .state
                .symbol_by_hash(hash, check)
                .is_some_and(|r| r.kind == state::SYMBOL_DEFINED)
                || self.state.address_by_hash(hash, check).is_some();
            if was_placed && !live.contains(sym.shndx as usize) {
                live.insert(sym.shndx as usize);
                work.push(sym.shndx);
            }
        }
        while let Some(section) = work.pop() {
            let table = object.relocations(section);
            for index in 0..table.len() / elf::RELA_BYTES {
                let rela = elf::rela_at(table, index);
                if rela.symbol >= object.symbol_count() {
                    return Err(format!("{}: relocation symbol out of range", entry.path));
                }
                let sym = object.symbol(rela.symbol);
                let local = rela.symbol < object.first_global || sym.binding() == elf::STB_LOCAL;
                if local {
                    if sym.regular() && !discarded.contains(sym.shndx as usize) && !live.contains(sym.shndx as usize) {
                        live.insert(sym.shndx as usize);
                        work.push(sym.shndx);
                    }
                } else if sym.regular() && !discarded.contains(sym.shndx as usize) {
                    if !live.contains(sym.shndx as usize) {
                        live.insert(sym.shndx as usize);
                        work.push(sym.shndx);
                    }
                } else if let Some(&target_sec) = global_defs.get(object.symbol_name(&sym))
                    && !live.contains(target_sec as usize)
                {
                    live.insert(target_sec as usize);
                    work.push(target_sec);
                }
            }
        }
        entry.live = live;
        Ok(())
    }

    fn place(&mut self, entry: &mut Changed) -> Result<(), String> {
        let object = &entry.object;
        let count = object.sections.len();
        let mut addresses = vec![UNPLACED; count];
        let mut anchored = DenseBitSet::new_empty(count);
        let neutralize_nobits = nanorust_sim_core::armed(nanorust_sim_core::Canary::LinkPatchNeutralizesNobits);
        for index in object.first_global..object.symbol_count() {
            let sym = object.symbol(index);
            if !sym.regular() || !entry.live.contains(sym.shndx as usize) {
                continue;
            }
            let header = object.sections[sym.shndx as usize];
            if header.flags & (elf::SHF_EXECINSTR | elf::SHF_MERGE) != 0 {
                continue;
            }
            let Some(record) = self.record(object.symbol_name(&sym), b"") else {
                continue;
            };
            if record.kind != state::SYMBOL_DEFINED {
                continue;
            }
            if header.flags & elf::SHF_WRITE == 0 && record.slot == 0 {
                continue;
            }
            let start = record.value.wrapping_sub(sym.value);
            if header.size > record.slot as u64 + sym.value || start % header.align != 0 {
                return Err(format!(
                    "{} grew past its place",
                    String::from_utf8_lossy(object.section_name(sym.shndx))
                ));
            }
            if anchored.contains(sym.shndx as usize) && addresses[sym.shndx as usize] != start {
                return Err("a data section's symbols moved apart".to_string());
            }
            anchored.insert(sym.shndx as usize);
            addresses[sym.shndx as usize] = start;
            if (header.flags & elf::SHF_WRITE != 0 && header.kind != elf::SHT_NOBITS) || neutralize_nobits {
                entry.reused.push((start, record.slot as u64 + sym.value));
            }
        }
        let mut reused = anchored.clone();
        let old_placed: FastMap<u64, state::Placed> = (entry.record.placed_first..entry.record.placed_first + entry.record.placed_count)
            .filter_map(|index| self.state.placed(index as usize))
            .map(|placed| (placed.name, placed))
            .collect();
        for section in 0..count {
            let header = object.sections[section];
            if !entry.live.contains(section) || anchored.contains(section) || header.flags & elf::SHF_EXECINSTR != 0 {
                continue;
            }
            let name = state::hash_bytes(&[object.section_name(section as u32)]);
            let old = old_placed
                .get(&name)
                .filter(|old| header.size <= old.slot && old.address % header.align == 0);
            if let Some(old) = old {
                addresses[section] = old.address;
                reused.insert(section);
                if (header.flags & elf::SHF_WRITE != 0 && header.kind != elf::SHT_NOBITS) || neutralize_nobits {
                    entry.reused.push((old.address, old.slot));
                }
            } else if header.flags & elf::SHF_TLS != 0 {
                return Err("a thread-local section is new or grew".to_string());
            } else {
                addresses[section] = self.grow(class_of(header.flags), header.size, header.align)?;
            }
        }
        let (kept, old_functions) = self.keep(entry, &mut addresses, &reused);
        for section in 0..count {
            let header = object.sections[section];
            if entry.live.contains(section) && header.flags & elf::SHF_EXECINSTR != 0 && !kept.contains(section) {
                addresses[section] = self.grow(0, header.size, header.align)?;
            }
        }
        entry.kept = kept;
        entry.old_functions = old_functions;
        entry.addresses = addresses;
        Ok(())
    }

    fn keep(&self, entry: &Changed, addresses: &mut [u64], reused: &DenseBitSet<usize>) -> (DenseBitSet<usize>, Vec<(u32, u64, u32)>) {
        let object = &entry.object;
        let count = object.sections.len();
        let mut kept = DenseBitSet::new_empty(count);
        let mut old_functions = Vec::new();
        let entries = crate::fnid::fingerprint_functions(object);
        if entries.is_empty() {
            return (kept, old_functions);
        }
        let mut old: FastMap<(u64, u64), (u32, state::FunctionRecord)> = FastMap::default();
        for index in entry.record.functions_first..entry.record.functions_first + entry.record.functions_count {
            if let Some(record) = self.state.function(index as usize) {
                old.insert((record.hash, record.check), (index, record));
                old_functions.push((index, record.address, record.slot));
            }
        }
        let mut by_name: FastMap<&[u8], u32> = FastMap::default();
        let mut redirected = DenseBitSet::new_empty(count);
        for index in 1..object.symbol_count() {
            let sym = object.symbol(index);
            if sym.kind() == elf::STT_FUNC && sym.regular() {
                let name = object.symbol_name(&sym);
                by_name.insert(name, index);
                if old.contains_key(&(state::symbol_key(name, b""), state::symbol_check(name, b""))) {
                    redirected.insert(sym.shndx as usize);
                }
            }
        }
        let stale = nanorust_sim_core::armed(nanorust_sim_core::Canary::LinkPatchKeepsChangedFunction);
        for (name, link) in entries {
            let Some(&index) = by_name.get(name) else { continue };
            let sym = object.symbol(index);
            let section = sym.shndx as usize;
            let header = object.sections[section];
            if !entry.live.contains(section) || header.flags & elf::SHF_EXECINSTR == 0 || sym.value != 0 {
                continue;
            }
            let Some(&(_, record)) = old.get(&(state::symbol_key(name, b""), state::symbol_check(name, b""))) else {
                continue;
            };
            if record.link == [0; 16]
                || (record.link != link && !stale)
                || header.size > record.slot as u64
                || record.address % header.align != 0
            {
                continue;
            }
            kept.insert(section);
            addresses[section] = record.address;
        }
        loop {
            let mut changed = false;
            for (section, address) in addresses.iter_mut().enumerate().take(count) {
                if !kept.contains(section) {
                    continue;
                }
                let table = object.relocations(section as u32);
                let stable = (0..table.len() / elf::RELA_BYTES).all(|index| {
                    let rela = elf::rela_at(table, index);
                    if rela.symbol >= object.symbol_count() {
                        return false;
                    }
                    let sym = object.symbol(rela.symbol);
                    let local = rela.symbol < object.first_global || sym.binding() == elf::STB_LOCAL;
                    if !local || !sym.regular() {
                        return true;
                    }
                    let target = sym.shndx as usize;
                    let code = object.sections[target].flags & elf::SHF_EXECINSTR != 0;
                    kept.contains(target) || (code && redirected.contains(target)) || (!code && reused.contains(target))
                });
                if !stable {
                    kept.remove(section);
                    *address = UNPLACED;
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
        (kept, old_functions)
    }

    fn relocate_section(
        &self,
        changed: &[Changed],
        definitions: &FastMap<&[u8], (usize, u32)>,
        cache: &mut [Option<Target>],
        owner: usize,
        section: u32,
        patch: &mut Patch,
    ) -> Result<(), String> {
        let entry = &changed[owner];
        let object = &entry.object;
        let header = object.sections[section as usize];
        let address = entry.addresses[section as usize];
        if header.kind == elf::SHT_NOBITS || entry.kept.contains(section as usize) {
            return Ok(());
        }
        let raw = object.data(section);
        let offset = patch.data.len();
        patch.data.extend_from_slice(raw);
        let len = raw.len();
        let bytes = &mut patch.data[offset..offset + len];
        let table = object.relocations(section);
        let writable = header.flags & elf::SHF_WRITE != 0;
        let rela_count = table.len() / elf::RELA_BYTES;
        let can_relax_tls = !self.header.is_shared() && self.machine == elf::EM_X86_64;
        let mut index = 0;
        while index < rela_count {
            let rela = elf::rela_at(table, index);
            if rela
                .offset
                .checked_add(patch_relocation_bytes(self.machine, rela.kind) as u64)
                .is_none_or(|end| end > header.size)
            {
                return Err(format!("{}: relocation outside its section", entry.path));
            }
            let target = self.resolve(changed, definitions, cache, owner, rela.symbol)?;
            if can_relax_tls {
                if rela.kind == R_X86_64_TLSGD {
                    if let Resolved::Address(sym_addr) = target.0 {
                        let next = if index + 1 < rela_count {
                            Some(elf::rela_at(table, index + 1))
                        } else {
                            None
                        };
                        let next_ok = next.is_some_and(|n| is_tls_get_addr_symbol(object, n.symbol));
                        let kind = tls_gd_relaxation(raw, rela, next, next_ok);
                        if kind != TlsGdRelax::None {
                            let tpoff = (sym_addr as i64).wrapping_sub(self.header.tp_base as i64);
                            relax_tls_gd(kind, bytes, rela.offset as usize, tpoff)
                                .map_err(|()| format!("{}: TLS GD relaxation overflow", entry.path))?;
                            index += 2;
                            continue;
                        }
                    }
                } else if rela.kind == R_X86_64_GOTTPOFF {
                    if let Resolved::Address(sym_addr) = target.0 {
                        let kind = tls_ie_relaxation(raw, rela);
                        if kind != TlsIeRelax::None {
                            let tpoff = (sym_addr as i64).wrapping_sub(self.header.tp_base as i64);
                            relax_tls_ie(kind, bytes, rela.offset as usize, tpoff)
                                .map_err(|()| format!("{}: TLS IE relaxation overflow", entry.path))?;
                            index += 1;
                            continue;
                        }
                    }
                } else if rela.kind == R_X86_64_TLSLD && self.header.tls_ld == state::NONE {
                    let next = if index + 1 < rela_count {
                        Some(elf::rela_at(table, index + 1))
                    } else {
                        None
                    };
                    let next_ok = next.is_some_and(|n| is_tls_get_addr_symbol(object, n.symbol));
                    let kind = tls_ld_relaxation(raw, rela, next, next_ok);
                    if kind != TlsLdRelax::None {
                        relax_tls_ld(kind, bytes, rela.offset as usize)
                            .map_err(|()| format!("{}: TLS LD relaxation failed", entry.path))?;
                        index += 2;
                        continue;
                    }
                    return Err(format!("{}: unrelaxed TLS LD relocation requires full link", entry.path));
                }
            }
            let site = Site {
                bytes,
                at: rela.offset as usize,
                place: address + rela.offset,
                writable,
            };
            self.apply(rela.kind, rela.addend, site, target, &mut patch.dynamics)
                .ok_or_else(|| format!("{}: relocation {} cannot be patched", entry.path, rela.kind))?;
            index += 1;
        }
        patch.writes.push((address, offset, len));
        Ok(())
    }

    fn frames(
        &mut self,
        changed: &[Changed],
        definitions: &FastMap<&[u8], (usize, u32)>,
        cache: &mut [Option<Target>],
        owner: usize,
        patch: &mut Patch,
    ) -> Result<(), String> {
        let entry = &changed[owner];
        let object = &entry.object;
        let mut frames = Vec::new();
        let mut total = 0u32;
        for section in 0..object.sections.len() as u32 {
            if object.sections[section as usize].flags & elf::SHF_ALLOC == 0 || !object.name_is(section, b".eh_frame") {
                continue;
            }
            let mut frame = EhFrame::parse(0, object, section).map_err(|what| format!("{}: {what}", entry.path))?;
            for index in 0..frame.records.len() {
                let item = frame.records[index];
                if item.cie == EH_NONE {
                    continue;
                }
                let target = item.target as usize;
                let moved = item.target != EH_NONE
                    && entry.addresses.get(target).is_some_and(|&address| address != UNPLACED)
                    && object.sections[target].flags & elf::SHF_EXECINSTR != 0
                    && !entry.kept.contains(target);
                frame.records[index].live = moved;
                if moved {
                    frame.records[item.cie as usize].live = true;
                }
            }
            for item in frame.records.iter_mut().filter(|item| item.live) {
                item.output = total;
                total += item.size;
            }
            frames.push(frame);
        }
        if total == 0 {
            return Ok(());
        }
        let base = self.grow(1, total as u64, 8)?;
        let offset = patch.data.len();
        patch.data.resize(offset + total as usize, 0);
        let buffer = &mut patch.data[offset..offset + total as usize];
        let mut ignored: Dynamics = (Vec::new(), Vec::new());
        for frame in &frames {
            let data = object.data(frame.section);
            let table = object.relocations(frame.section);
            for item in frame.records.iter().filter(|item| item.live) {
                let at = item.output as usize;
                let input = item.input as usize;
                buffer[at..at + item.size as usize].copy_from_slice(&data[input..input + item.size as usize]);
                if item.cie != EH_NONE {
                    put_u32(buffer, at + 4, item.output + 4 - frame.records[item.cie as usize].output);
                }
                for index in item.relocation_first..item.relocation_end {
                    let rela = elf::rela_at(table, index as usize);
                    let delta = (rela.offset - item.input as u64) as usize;
                    if rela.symbol >= object.symbol_count() || delta + patch_relocation_bytes(self.machine, rela.kind) > item.size as usize
                    {
                        return Err(format!("{}: malformed .eh_frame relocation", entry.path));
                    }
                    let target = self.resolve(changed, definitions, cache, owner, rela.symbol)?;
                    if item.cie != EH_NONE && index == item.relocation_first && delta == 8 {
                        let pc = match target.0 {
                            Resolved::Address(value) => value.wrapping_add(rela.addend as u64),
                            _ => return Err("an FDE covers code outside the patch".to_string()),
                        };
                        patch.fdes.push((pc, base + at as u64));
                    }
                    let site = Site {
                        bytes: buffer,
                        at: at + delta,
                        place: base + (at + delta) as u64,
                        writable: false,
                    };
                    self.apply(rela.kind, rela.addend, site, target, &mut ignored)
                        .ok_or("an .eh_frame relocation cannot be patched")?;
                }
            }
        }
        if !ignored.0.is_empty() || !ignored.1.is_empty() {
            return Err(".eh_frame needs dynamic relocations".to_string());
        }
        patch.writes.push((base, offset, total as usize));
        Ok(())
    }

    fn trampoline(&self, at: u64, slot: u64, target: u64, name: &[u8], patch: &mut Patch) -> Result<(), String> {
        if self.machine == EM_AARCH64 {
            let (bytes, len) = encode_aarch64_trampoline(at, target).ok_or("AArch64 trampoline out of range")?;
            if slot < len as u64 {
                return Err(format!("{} is too small for a trampoline", String::from_utf8_lossy(name)));
            }
            patch.push_write(at, &bytes[..len]);
            patch.trampolines.push(at);
            return Ok(());
        }
        if slot < TRAMPOLINE_BYTES {
            return Err(format!("{} is too small for a trampoline", String::from_utf8_lossy(name)));
        }
        let displacement = target as i64 - (at as i64 + TRAMPOLINE_BYTES as i64);
        let mut bytes = [OPCODE_JUMP, 0, 0, 0, 0];
        write_i32(&mut bytes, 1, displacement).ok_or("trampoline out of range")?;
        patch.push_write(at, &bytes);
        patch.trampolines.push(at);
        Ok(())
    }

    fn trampolines(&self, changed: &[Changed], patch: &mut Patch) -> Result<(), String> {
        if nanorust_sim_core::armed(nanorust_sim_core::Canary::LinkPatchSkipsTrampolines) {
            return Ok(());
        }
        for entry in changed {
            let object = &entry.object;
            let has_local_unkept = entry.record.functions_count > 0
                && (1..object.symbol_count()).any(|index| {
                    let sym = object.symbol(index);
                    sym.kind() == elf::STT_FUNC
                        && sym.regular()
                        && (index < object.first_global || sym.binding() == elf::STB_LOCAL)
                        && entry.addresses[sym.shndx as usize] != UNPLACED
                        && !entry.kept.contains(sym.shndx as usize)
                        && object.sections[sym.shndx as usize].flags & elf::SHF_EXECINSTR != 0
                });
            let old: FastMap<u64, (u64, u32)> = if has_local_unkept {
                entry
                    .old_functions
                    .iter()
                    .map(|&(_, address, slot)| (address, (address, slot)))
                    .collect()
            } else {
                FastMap::default()
            };
            let mut by_key: FastMap<(u64, u64), (u64, u32)> = if has_local_unkept {
                FastMap::with_capacity_and_hasher(entry.record.functions_count as usize, Default::default())
            } else {
                FastMap::default()
            };
            if has_local_unkept {
                for index in entry.record.functions_first..entry.record.functions_first + entry.record.functions_count {
                    if let Some(record) = self.state.function(index as usize) {
                        by_key.insert((record.hash, record.check), (record.address, record.symtab));
                    }
                }
            }
            for index in 1..object.symbol_count() {
                let sym = object.symbol(index);
                if !sym.regular() || entry.addresses[sym.shndx as usize] == UNPLACED || entry.kept.contains(sym.shndx as usize) {
                    continue;
                }
                if object.sections[sym.shndx as usize].flags & elf::SHF_EXECINSTR == 0 {
                    continue;
                }
                let name = object.symbol_name(&sym);
                let target = entry.addresses[sym.shndx as usize].wrapping_add(sym.value);
                let global = index >= object.first_global && sym.binding() != elf::STB_LOCAL;
                if global
                    && let Some(record) = self.record(name, b"")
                    && record.kind == state::SYMBOL_DEFINED
                {
                    self.trampoline(record.value, record.slot as u64, target, name, patch)?;
                    if record.symtab != state::NONE {
                        patch.symtab_updates.push((record.symtab, target, sym.size));
                    }
                    continue;
                }
                if global
                    && let Some((_, address, _, symtab)) = self
                        .state
                        .address_by_hash(state::symbol_key(name, b""), state::symbol_check(name, b""))
                {
                    let fallback_slot = if self.machine == EM_AARCH64 {
                        AARCH64_LONG_TRAMPOLINE_BYTES
                    } else {
                        TRAMPOLINE_BYTES
                    };
                    self.trampoline(address, fallback_slot, target, name, patch)?;
                    if symtab != state::NONE {
                        patch.symtab_updates.push((symtab, target, sym.size));
                    }
                    continue;
                }
                if sym.kind() == elf::STT_FUNC {
                    let hash = state::symbol_key(name, b"");
                    let check = state::symbol_check(name, b"");
                    if let Some(&(address, symtab)) = by_key.get(&(hash, check))
                        && let Some(&(_, slot)) = old.get(&address)
                    {
                        self.trampoline(address, slot as u64, target, name, patch)?;
                        if symtab != state::NONE {
                            patch.symtab_updates.push((symtab, target, sym.size));
                        }
                    } else if entry.record.functions_count == 0 {
                        if let Some(record) = self.record(name, b"")
                            && record.kind == state::SYMBOL_DEFINED
                        {
                            self.trampoline(record.value, record.slot as u64, target, name, patch)?;
                            if record.symtab != state::NONE {
                                patch.symtab_updates.push((record.symtab, target, sym.size));
                            }
                        } else if let Some((_, address, _, symtab)) = self.state.address_by_hash(hash, check) {
                            let fallback_slot = if self.machine == EM_AARCH64 {
                                AARCH64_LONG_TRAMPOLINE_BYTES
                            } else {
                                TRAMPOLINE_BYTES
                            };
                            self.trampoline(address, fallback_slot, target, name, patch)?;
                            if symtab != state::NONE {
                                patch.symtab_updates.push((symtab, target, sym.size));
                            }
                        }
                    }
                }
            }
        }
        Ok(())
    }
}

pub fn state_path(output: &str) -> String {
    format!("{output}.nanorust-link")
}

fn read_patchable_object(kind: u8, raw: &[u8]) -> Option<&[u8]> {
    match kind {
        state::INPUT_OBJECT => Some(raw),
        state::INPUT_ARCHIVE_OBJ => crate::archive::single_elf_member(raw),
        _ => None,
    }
}

fn changed_inputs(old: &State, linker: &Linker, files: &dyn Files, identities: &[Option<state::Identity>]) -> Result<InputChanges, String> {
    assert_eq!(identities.len(), linker.resolved.len());
    let mut suspects = Vec::new();
    for (index, identity) in identities.iter().enumerate() {
        let input = &linker.resolved[index];
        let record = old.input(index);
        if input.kind == record.kind
            && state::is_patchable_input(input.kind)
            && identity.is_some_and(|identity| identity != record.identity)
        {
            suspects.push(index);
        }
    }
    let mut blobs: Vec<&[u8]> = Vec::with_capacity(suspects.len());
    for &index in &suspects {
        let input = &linker.resolved[index];
        let raw = files.read(&input.path).ok_or_else(|| format!("{} is unreadable", input.path))?;
        let obj =
            read_patchable_object(input.kind, raw).ok_or_else(|| format!("{} changed and is not a single-object archive", input.path))?;
        blobs.push(obj);
    }
    let rehashed: u64 = blobs.iter().map(|blob| blob.len() as u64).sum();
    let mut fresh = suspects.iter().copied().zip(state::content_hashes(&blobs)).peekable();
    let mut changed = Vec::new();
    let mut result_identities = Vec::with_capacity(identities.len());
    for (index, identity) in identities.iter().enumerate() {
        let input = &linker.resolved[index];
        let record = old.input(index);
        let identity = (*identity).ok_or_else(|| format!("{} changed and is not an object of this link", linker.resolved[index].path))?;
        if input.kind != record.kind {
            return Err(format!("{} changed and is not an object of this link", linker.resolved[index].path));
        }
        let (hash, differs) = if identity == record.identity {
            (record.hash, false)
        } else if !state::is_patchable_input(input.kind) {
            return Err(format!("{} changed and is not an object of this link", linker.resolved[index].path));
        } else {
            let (suspect, hash) = fresh
                .next_if(|&(suspect, _)| suspect == index)
                .ok_or_else(|| format!("{} changed and is not an object of this link", linker.resolved[index].path))?;
            assert_eq!(suspect, index);
            (hash, hash != record.hash)
        };
        result_identities.push((identity, hash));
        if differs {
            let object = record.object;
            if object == state::NONE || object as usize >= old.object_count() {
                return Err(format!("{} is new to this link", linker.resolved[index].path));
            }
            changed.push((index, object));
        }
    }
    Ok((result_identities, changed, rehashed))
}

fn propagate_cross_changed_live(changed: &mut [Changed]) -> Result<(), String> {
    if changed.len() <= 1 {
        return Ok(());
    }
    let mut def_sec: FastMap<Vec<u8>, (usize, u32)> = FastMap::default();
    for (owner, entry) in changed.iter().enumerate() {
        let object = &entry.object;
        for index in object.first_global..object.symbol_count() {
            let sym = object.symbol(index);
            if sym.regular() && object.sections[sym.shndx as usize].flags & elf::SHF_ALLOC != 0 {
                def_sec.entry(object.symbol_name(&sym).to_vec()).or_insert((owner, sym.shndx));
            }
        }
    }
    let mut work: Vec<(usize, u32)> = Vec::new();
    for (owner, entry) in changed.iter().enumerate() {
        work.extend(entry.live.iter().map(|sec| (owner, sec as u32)));
    }
    while let Some((owner, section)) = work.pop() {
        let targets: Vec<(usize, u32)> = {
            let object = &changed[owner].object;
            let table = object.relocations(section);
            let mut found = Vec::new();
            for index in 0..table.len() / elf::RELA_BYTES {
                let rela = elf::rela_at(table, index);
                if rela.symbol >= object.symbol_count() {
                    return Err(format!("{}: relocation symbol out of range", changed[owner].path));
                }
                let sym = object.symbol(rela.symbol);
                let local = rela.symbol < object.first_global || sym.binding() == elf::STB_LOCAL;
                if local {
                    if sym.regular() {
                        found.push((owner, sym.shndx));
                    }
                } else if sym.regular() {
                    found.push((owner, sym.shndx));
                } else if let Some(&dest) = def_sec.get(object.symbol_name(&sym)) {
                    found.push(dest);
                }
            }
            found
        };
        for (dest_owner, dest_sec) in targets {
            let s = dest_sec as usize;
            if s < changed[dest_owner].live.domain_size() && changed[dest_owner].live.insert(s) {
                work.push((dest_owner, dest_sec));
            }
        }
    }
    Ok(())
}

const X86_BRANCH_OPCODE_BYTES: usize = 2;
const ELF_SECTION_TABLE_OFFSET: usize = 40;

pub(crate) fn text_interface(object: &Object, functions: usize) -> Option<u64> {
    if object.machine != elf::EM_X86_64 || functions == 0 {
        return None;
    }
    let table = elf::u64_at(object.bytes, ELF_SECTION_TABLE_OFFSET) as usize;
    let headers = object.bytes.get(table..table + object.sections.len() * elf::SHDR_BYTES)?;
    let mut parts = vec![&object.bytes[..elf::EHDR_BYTES], headers];
    let mut text_count = 0;
    for (index, header) in object.sections.iter().enumerate() {
        let section = index as u32;
        if object.name_is(section, crate::fnid::SECTION) {
            return None;
        }
        let data = object.data(section);
        if header.flags & elf::SHF_EXECINSTR == 0 || data.is_empty() {
            parts.push(data);
            continue;
        }
        if header.kind != elf::SHT_PROGBITS || header.flags != (elf::SHF_ALLOC | elf::SHF_EXECINSTR) {
            return None;
        }
        text_count += 1;
        let relocs = object.relocations(section);
        for i in 0..relocs.len() / elf::RELA_BYTES {
            let rela = elf::rela_at(relocs, i);
            if !matches!(rela.kind, R_X86_64_PC32 | R_X86_64_PLT32 | R_X86_64_GOTPCREL) {
                return None;
            }
            let at = usize::try_from(rela.offset).ok()?;
            let end = at.checked_add(relocation_bytes(rela.kind))?;
            parts.push(data.get(at.saturating_sub(X86_BRANCH_OPCODE_BYTES)..end)?);
        }
    }
    (text_count == functions).then(|| state::hash_bytes(&parts))
}

fn text_patch(old: &State, changed: &[Changed]) -> Option<Patch> {
    if old.header.flags & state::FLAG_LAYOUT_CHANGED != 0 {
        return None;
    }
    let mut patch = Patch::default();
    for entry in changed {
        let object = &entry.object;
        let record = entry.record;
        if record.interface == 0 || text_interface(object, record.functions_count as usize)? != record.interface {
            return None;
        }
        let mut next = record.functions_first as usize;
        let end = next + record.functions_count as usize;
        for index in 1..object.symbol_count() {
            let sym = object.symbol(index);
            if sym.kind() != elf::STT_FUNC || !sym.regular() || object.sections[sym.shndx as usize].flags & elf::SHF_EXECINSTR == 0 {
                continue;
            }
            let name = object.symbol_name(&sym);
            let function = old.function(next)?;
            let data = object.data(sym.shndx);
            if next >= end
                || data.is_empty()
                || sym.value != 0
                || function.hash != state::symbol_key(name, b"")
                || function.check != state::symbol_check(name, b"")
                || data.len() > function.slot as usize
                || function.link == [0; 16]
            {
                return None;
            }
            let link = crate::fnid::section_fingerprint(object, sym.shndx);
            let offset = old.function_link_offset(next);
            next += 1;
            if link == function.link || nanorust_sim_core::armed(nanorust_sim_core::Canary::LinkPatchKeepsChangedFunction) {
                continue;
            }
            let relocs = object.relocations(sym.shndx);
            let mut cursor = 0;
            for i in 0..relocs.len() / elf::RELA_BYTES {
                let rela = elf::rela_at(relocs, i);
                let at = rela.offset as usize;
                let span = data.get(cursor..at)?;
                if !span.is_empty() {
                    patch.push_write(function.address.checked_add(cursor as u64)?, span);
                }
                cursor = at + relocation_bytes(rela.kind);
            }
            if cursor < data.len() {
                patch.push_write(function.address.checked_add(cursor as u64)?, &data[cursor..]);
            }
            patch.state_edits.push((offset, link.to_vec()));
        }
        if next != end {
            return None;
        }
    }
    Some(patch)
}

fn build(patcher: &mut Patcher, changed: &mut [Changed]) -> Result<Patch, String> {
    patcher.header.flags |= state::FLAG_LAYOUT_CHANGED;
    for entry in changed.iter_mut() {
        patcher.decide(entry)?;
    }
    propagate_cross_changed_live(changed)?;
    for entry in changed.iter_mut() {
        patcher.place(entry)?;
    }
    let global_cap: usize = changed
        .iter()
        .map(|entry| (entry.object.symbol_count() - entry.object.first_global) as usize)
        .sum();
    let mut definitions: FastMap<&[u8], (usize, u32)> = FastMap::with_capacity_and_hasher(global_cap, Default::default());
    for (owner, entry) in changed.iter().enumerate() {
        let object = &entry.object;
        for index in object.first_global..object.symbol_count() {
            let sym = object.symbol(index);
            if sym.shndx != elf::SHN_UNDEF && sym.binding() != elf::STB_LOCAL && (sym.shndx == elf::SHN_ABS || sym.regular()) {
                definitions.entry(object.symbol_name(&sym)).or_insert((owner, index));
            }
        }
    }
    let estimated_bytes: usize = changed
        .iter()
        .flat_map(|entry| {
            entry
                .object
                .sections
                .iter()
                .enumerate()
                .filter(|&(index, header)| entry.live.contains(index) && !entry.kept.contains(index) && header.kind != elf::SHT_NOBITS)
                .map(|(_, header)| header.size as usize)
        })
        .sum();
    let mut patch = Patch {
        data: Vec::with_capacity(estimated_bytes + 4096),
        ..Patch::default()
    };
    for owner in 0..changed.len() {
        let globals = (changed[owner].object.symbol_count() - changed[owner].object.first_global) as usize;
        let mut cache: Vec<Option<Target>> = vec![None; globals];
        let mut any_unkept_exec = false;
        let mut has_eh = false;
        for section in 0..changed[owner].object.sections.len() as u32 {
            let s = section as usize;
            let header = changed[owner].object.sections[s];
            if !has_eh && changed[owner].object.name_is(section, b".eh_frame") {
                has_eh = true;
            }
            if changed[owner].live.contains(s) && !changed[owner].kept.contains(s) {
                if header.flags & elf::SHF_EXECINSTR != 0 {
                    any_unkept_exec = true;
                }
                if header.kind != elf::SHT_NOBITS {
                    patcher.relocate_section(changed, &definitions, &mut cache, owner, section, &mut patch)?;
                }
            }
        }
        if has_eh && any_unkept_exec {
            patcher.frames(changed, &definitions, &mut cache, owner, &mut patch)?;
        }
    }
    patcher.trampolines(changed, &mut patch)?;
    patcher.header.grow_text[2] = patcher.text_used.get();
    let is_aarch64 = patcher.machine == EM_AARCH64;
    for (stub_addr, got_addr) in patcher.new_plts.borrow().iter().copied() {
        if is_aarch64 {
            let page_delta = ((got_addr as i64) & !0xfff).wrapping_sub((stub_addr as i64) & !0xfff);
            let imm21 = page_delta >> 12;
            if !(-AARCH64_ADRP_PAGE_RANGE..AARCH64_ADRP_PAGE_RANGE).contains(&imm21) || got_addr & 7 != 0 {
                return Err("synthetic AArch64 PLT stub displacement out of range".to_string());
            }
            let immlo = ((imm21 as u32) & 0x3) << 29;
            let immhi = (((imm21 as u32) >> 2) & 0x7_ffff) << 5;
            let lo12 = (got_addr as u32) & 0xfff;
            let mut stub = [0u8; PLT_STUB_BYTES as usize];
            put_u32(&mut stub, 0, 0x9000_0000u32 | immlo | immhi | 16);
            put_u32(&mut stub, 4, 0xf940_0000u32 | ((lo12 >> 3) << 10) | (16 << 5) | 17);
            put_u32(&mut stub, 8, 0x9100_0000u32 | (lo12 << 10) | (16 << 5) | 16);
            put_u32(&mut stub, 12, 0xd61f_0220u32);
            patch.push_write(stub_addr, &stub);
        } else {
            let disp = got_addr as i64 - (stub_addr as i64 + 6);
            if !fits_i32(disp) {
                return Err("synthetic PLT stub displacement out of range".to_string());
            }
            let mut stub = [0xccu8; PLT_STUB_BYTES as usize];
            stub[0] = 0xff;
            stub[1] = 0x25;
            put_u32(&mut stub, 2, disp as i32 as u32);
            patch.push_write(stub_addr, &stub);
        }
    }
    let rel_kind = if is_aarch64 { R_AARCH64_RELATIVE } else { R_X86_64_RELATIVE };
    let glob_dat_kind = if is_aarch64 { R_AARCH64_GLOB_DAT } else { R_X86_64_GLOB_DAT };
    for (slot, resolved, offset) in patcher.new_slots.borrow().iter().copied() {
        let at = patcher.header.got_start + slot as u64 * GOT_ENTRY_BYTES;
        let value = match resolved {
            Resolved::Address(value) => {
                if patcher.header.base_vaddr == 0 {
                    patch.dynamics.0.push((at, rel_kind as u64, value as i64));
                }
                value
            }
            Resolved::Shared { dynsym, .. } => {
                patch.dynamics.1.push((at, ((dynsym as u64) << 32) | glob_dat_kind as u64, 0));
                0
            }
            Resolved::Absolute(value) => value,
            Resolved::Zero => 0,
        };
        patch.push_write(at, &value.to_le_bytes());
        if offset != 0 {
            patch.state_edits.push((offset, slot.to_le_bytes().to_vec()));
        }
    }
    let is_shared = patcher.header.is_shared();
    for (slot, resolved, gd) in patcher.new_tls_slots.borrow().iter().copied() {
        let at = patcher.header.got_start + slot as u64 * GOT_ENTRY_BYTES;
        if gd {
            match resolved {
                Resolved::Shared { dynsym, .. } => {
                    patch.dynamics.1.push((at, ((dynsym as u64) << 32) | R_X86_64_DTPMOD64 as u64, 0));
                    patch
                        .dynamics
                        .1
                        .push((at + GOT_ENTRY_BYTES, ((dynsym as u64) << 32) | R_X86_64_DTPOFF64 as u64, 0));
                    patch.push_write(at, &[0u8; 16]);
                }
                Resolved::Address(value) => {
                    let offset = value.wrapping_sub(patcher.header.tls_start);
                    let mut pair = [0u8; 16];
                    if is_shared {
                        patch.dynamics.1.push((at, R_X86_64_DTPMOD64 as u64, 0));
                    } else {
                        pair[..8].copy_from_slice(&1u64.to_le_bytes());
                    }
                    pair[8..16].copy_from_slice(&offset.to_le_bytes());
                    patch.push_write(at, &pair);
                }
                _ => patch.push_write(at, &[0u8; 16]),
            }
        } else {
            match resolved {
                Resolved::Shared { dynsym, .. } => {
                    patch.dynamics.1.push((at, ((dynsym as u64) << 32) | R_X86_64_TPOFF64 as u64, 0));
                    patch.push_write(at, &0u64.to_le_bytes());
                }
                Resolved::Address(value) => {
                    if is_shared {
                        let offset = value.wrapping_sub(patcher.header.tls_start) as i64;
                        patch.dynamics.1.push((at, R_X86_64_TPOFF64 as u64, offset));
                        patch.push_write(at, &0u64.to_le_bytes());
                    } else {
                        let offset = value.wrapping_sub(patcher.header.tp_base);
                        patch.push_write(at, &offset.to_le_bytes());
                    }
                }
                _ => patch.push_write(at, &0u64.to_le_bytes()),
            }
        }
    }
    if let Some(slot) = patcher.new_tls_ld.get() {
        let at = patcher.header.got_start + slot as u64 * GOT_ENTRY_BYTES;
        let mut pair = [0u8; 16];
        if is_shared {
            patch.dynamics.1.push((at, R_X86_64_DTPMOD64 as u64, 0));
        } else {
            pair[..8].copy_from_slice(&1u64.to_le_bytes());
        }
        patch.push_write(at, &pair);
        patcher.header.tls_ld = slot;
    }
    patcher.header.got_slots = patcher.got_used.get();
    patch.reused = changed.iter().flat_map(|entry| entry.reused.iter().copied()).collect();
    patch.reused.sort_unstable();
    if !patch.reused.is_empty() {
        patch.scratch = patcher.grow(2, SCRATCH_BYTES, SCRATCH_BYTES)?;
    }
    Ok(patch)
}

fn file_off(base_vaddr: u64, vaddr: u64) -> Result<usize, String> {
    vaddr
        .checked_sub(base_vaddr)
        .and_then(|off| usize::try_from(off).ok())
        .ok_or_else(|| "a patch falls outside the output".to_string())
}

fn apply_patch(patcher: &mut Patcher, patch: &mut Patch, out: &mut [u8]) -> Result<(), String> {
    let header = &mut patcher.header;
    let base_vaddr = header.base_vaddr;
    let mut touched: Vec<(usize, usize)> = Vec::new();
    let new_entries = patch.dynamics.0.len() + patch.dynamics.1.len();
    if header.rela_used + new_entries as u64 > header.rela_capacity {
        return Err("no room for new dynamic relocations".to_string());
    }
    patch.fdes.sort_unstable();
    let eh_hdr_plan = if header.eh_hdr != 0 && !patch.fdes.is_empty() {
        let hdr = file_off(base_vaddr, header.eh_hdr)?;
        let count = header.eh_count as usize;
        let table_base = hdr + EH_HDR_HEADER_BYTES as usize;
        let last_pc_rel = if count > 0 {
            elf::u32_at(out, table_base + (count - 1) * EH_HDR_ENTRY_BYTES as usize) as i32 as i64
        } else {
            i64::MIN
        };
        let first_new_rel = patch.fdes[0].0 as i64 - header.eh_hdr as i64;
        if first_new_rel > last_pc_rel {
            if header.eh_count + patch.fdes.len() as u64 > header.eh_capacity {
                return Err("no room for new unwind entries".to_string());
            }
            Some((hdr, None))
        } else {
            let mut entries: Vec<(i32, u32)> = Vec::with_capacity(count + patch.fdes.len());
            for i in 0..count {
                let at = table_base + i * EH_HDR_ENTRY_BYTES as usize;
                entries.push((elf::u32_at(out, at) as i32, elf::u32_at(out, at + 4)));
            }
            for &(pc, fde) in &patch.fdes {
                let pc_rel = (pc as i64 - header.eh_hdr as i64) as i32;
                let fde_rel = (fde as i64 - header.eh_hdr as i64) as i32 as u32;
                match entries.binary_search_by_key(&pc_rel, |&(k, _)| k) {
                    Ok(idx) => entries[idx].1 = fde_rel,
                    Err(idx) => entries.insert(idx, (pc_rel, fde_rel)),
                }
            }
            if entries.len() as u64 > header.eh_capacity {
                return Err("no room for new unwind entries".to_string());
            }
            Some((hdr, Some(entries)))
        }
    } else {
        if header.eh_count + patch.fdes.len() as u64 > header.eh_capacity {
            return Err("no room for new unwind entries".to_string());
        }
        None
    };
    if !patch.reused.is_empty()
        && header.rela_dyn != 0
        && header.rela_used > 0
        && !nanorust_sim_core::armed(nanorust_sim_core::Canary::LinkPatchKeepsStaleRelocations)
    {
        let reused = &patch.reused;
        let min_addr = reused[0].0;
        let max_end = reused.iter().map(|&(start, len)| start + len).max().unwrap_or(min_addr);
        let rela_dyn = file_off(base_vaddr, header.rela_dyn)?;
        let used = header.rela_used as usize;
        if used <= STALE_SCAN_ENTRIES {
            for index in 0..used {
                let at = rela_dyn + index * elf::RELA_BYTES;
                let offset = elf::u64_at(out, at);
                if offset < min_addr || offset >= max_end {
                    continue;
                }
                let position = reused.partition_point(|&(start, _)| start <= offset);
                if position > 0 && offset < reused[position - 1].0 + reused[position - 1].1 {
                    put_u64(out, at, patch.scratch);
                    touched.push((at, 8));
                }
            }
        } else {
            let view: &[u8] = out;
            let stale = crate::par::map_limited(used.div_ceil(STALE_SCAN_ENTRIES), 8, |chunk| {
                (chunk * STALE_SCAN_ENTRIES..((chunk + 1) * STALE_SCAN_ENTRIES).min(used))
                    .map(|index| rela_dyn + index * elf::RELA_BYTES)
                    .filter(|&at| {
                        let offset = elf::u64_at(view, at);
                        if offset < min_addr || offset >= max_end {
                            return false;
                        }
                        let position = reused.partition_point(|&(start, _)| start <= offset);
                        position > 0 && offset < reused[position - 1].0 + reused[position - 1].1
                    })
                    .collect::<Vec<usize>>()
            });
            for at in stale.into_iter().flatten() {
                put_u64(out, at, patch.scratch);
                touched.push((at, 8));
            }
        }
    }
    for &(address, _, len) in &patch.writes {
        let start = file_off(base_vaddr, address)?;
        if start.checked_add(len).is_none_or(|end| end > out.len()) {
            return Err("a patch falls outside the output".to_string());
        }
    }
    let stale_build_id = nanorust_sim_core::armed(nanorust_sim_core::Canary::LinkPatchStaleBuildId);
    for &(address, offset, len) in &patch.writes {
        let start = file_off(base_vaddr, address)?;
        out[start..start + len].copy_from_slice(&patch.data[offset..offset + len]);
        if !stale_build_id {
            touched.push((start, len));
        }
    }
    if header.symtab_offset != 0 && !patch.symtab_updates.is_empty() {
        let symtab_base = header.symtab_offset as usize;
        for &(sym_index, value, size) in &patch.symtab_updates {
            if (sym_index as u64) < header.symtab_count {
                let at = symtab_base + sym_index as usize * elf::SYM_BYTES;
                if at + elf::SYM_BYTES <= out.len() {
                    put_u64(out, at + 8, value);
                    put_u64(out, at + 16, size);
                    if !stale_build_id {
                        touched.push((at + 8, 16));
                    }
                }
            }
        }
    }
    let mut index = header.rela_used as usize;
    if new_entries > 0 {
        if header.rela_dyn == 0 {
            return Err("no .rela.dyn for dynamic relocations".to_string());
        }
        let rela_dyn = file_off(base_vaddr, header.rela_dyn)?;
        touched.push((rela_dyn + index * elf::RELA_BYTES, new_entries * elf::RELA_BYTES));
        for &(offset, info, addend) in patch.dynamics.0.iter().chain(patch.dynamics.1.iter()) {
            let at = rela_dyn + index * elf::RELA_BYTES;
            put_u64(out, at, offset);
            put_u64(out, at + 8, info);
            put_u64(out, at + 16, addend as u64);
            index += 1;
        }
    }
    header.rela_used = index as u64;
    if header.relasz_address != 0 {
        let relasz = file_off(base_vaddr, header.relasz_address)?;
        put_u64(out, relasz, header.rela_used * elf::RELA_BYTES as u64);
        touched.push((relasz, 8));
    }
    if let Some((hdr, merged_entries)) = eh_hdr_plan {
        let table_base = hdr + EH_HDR_HEADER_BYTES as usize;
        touched.push((hdr + EH_HDR_COUNT_OFFSET, 4));
        match merged_entries {
            None => {
                touched.push((
                    table_base + header.eh_count as usize * EH_HDR_ENTRY_BYTES as usize,
                    patch.fdes.len() * EH_HDR_ENTRY_BYTES as usize,
                ));
                for &(pc, fde) in &patch.fdes {
                    let at = table_base + header.eh_count as usize * EH_HDR_ENTRY_BYTES as usize;
                    put_u32(out, at, (pc as i64 - header.eh_hdr as i64) as i32 as u32);
                    put_u32(out, at + 4, (fde as i64 - header.eh_hdr as i64) as i32 as u32);
                    header.eh_count += 1;
                }
            }
            Some(entries) => {
                let count = entries.len();
                touched.push((table_base, count * EH_HDR_ENTRY_BYTES as usize));
                for (i, &(pc_rel, fde_rel)) in entries.iter().enumerate() {
                    let at = table_base + i * EH_HDR_ENTRY_BYTES as usize;
                    put_u32(out, at, pc_rel as u32);
                    put_u32(out, at + 4, fde_rel);
                }
                header.eh_count = count as u64;
            }
        }
        put_u32(out, hdr + EH_HDR_COUNT_OFFSET, header.eh_count as u32);
    }
    if header.build_id != 0 {
        let at = file_off(base_vaddr, header.build_id)? + NOTE_DESC_OFFSET;
        out[at..at + BUILD_ID_BYTES].fill(0);
        touched.push((at, BUILD_ID_BYTES));
        let id = rehash(patcher.state, out, &touched, &mut patch.state_edits);
        out[at..at + BUILD_ID_BYTES].copy_from_slice(&id);
    }
    Ok(())
}

fn rehash(state: &State, out: &[u8], touched: &[(usize, usize)], edits: &mut Vec<(u64, Vec<u8>)>) -> [u8; BUILD_ID_BYTES] {
    let chunk = crate::image::DIGEST_CHUNK_BYTES;
    let count = out.len().div_ceil(chunk);
    if state.digest_count() != count {
        return crate::image::combine_digests(&crate::image::chunk_digests(out));
    }
    let mut dirty: Vec<usize> = touched
        .iter()
        .filter(|&&(_, bytes)| bytes > 0)
        .flat_map(|&(start, bytes)| start / chunk..=(start + bytes - 1) / chunk)
        .collect();
    dirty.sort_unstable();
    dirty.dedup();
    let fresh: Vec<[u8; BUILD_ID_BYTES]> = if dirty.len() <= 8 {
        dirty
            .iter()
            .map(|&index| crate::image::digest(crate::image::digest_chunk(out, index)))
            .collect()
    } else {
        crate::par::map_limited(dirty.len(), 8, |index| {
            crate::image::digest(crate::image::digest_chunk(out, dirty[index]))
        })
    };
    let mut parts: Vec<[u8; BUILD_ID_BYTES]> = (0..count).map(|index| state.digest(index)).collect();
    for (&index, part) in dirty.iter().zip(fresh) {
        parts[index] = part;
        edits.push((state.digest_offset(index), part.to_vec()));
    }
    crate::image::combine_digests(&parts)
}

pub fn try_patch(
    arguments: &[String],
    options: &Options,
    files: &dyn Files,
    output: &mut dyn OutputFile,
    mark: &mut dyn FnMut(&'static str),
) -> Result<Outcome, String> {
    let bytes = files
        .read(&output.state_path(&options.output))
        .ok_or("no state from a previous link")?;
    let old = State::parse(bytes).ok_or("state from a previous link is unreadable")?;
    if old.header.fingerprint != state::fingerprint(arguments) {
        return Err("link arguments changed".to_string());
    }
    let expected_base = if !options.pie && !options.shared { 0x40_0000 } else { 0 };
    if old.header.flags & state::FLAG_DELTA_PATCHED != 0 {
        return Err("previous delta patches require full relink".to_string());
    }
    if old.header.is_shared() != options.shared || old.header.base_vaddr != expected_base {
        return Err("output mode changed".to_string());
    }
    let version_script_hash = options
        .version_script
        .as_deref()
        .and_then(|path| files.read(path))
        .map_or(0, |bytes| state::hash_bytes(&[bytes]));
    if old.header.version_script_hash != version_script_hash {
        return Err("version script changed".to_string());
    }
    if output.identity(&options.output) != Some(old.output_identity) || old.output_identity[0] != old.header.output_bytes {
        return Err("the output changed since the last link".to_string());
    }
    mark("patch_state");
    let mut linker = Linker::new(options, files);
    let pre_identities = linker.expand_for_patch(&old).map_err(|error| error.to_string())?;
    if linker.resolved.len() != old.input_count() {
        return Err("the input list changed".to_string());
    }
    mark("patch_expand");
    let (identities, changed, rehashed) = changed_inputs(&old, &linker, files, &pre_identities)?;
    mark("patch_inputs");
    let mut written = 0u64;
    let mut retired: Vec<u32> = Vec::new();
    let mut slot_edits: Vec<(u64, Vec<u8>)> = Vec::new();
    let mut patcher = Patcher {
        state: &old,
        header: old.header,
        machine: elf::EM_X86_64,
        got_used: std::cell::Cell::new(old.header.got_slots),
        assigned: std::cell::RefCell::new(FastMap::default()),
        new_slots: std::cell::RefCell::new(Vec::new()),
        tls_assigned: std::cell::RefCell::new(FastMap::default()),
        new_tls_slots: std::cell::RefCell::new(Vec::new()),
        tls_ld_slot: std::cell::Cell::new(old.header.tls_ld),
        new_tls_ld: std::cell::Cell::new(None),
        text_used: std::cell::Cell::new(old.header.grow_text[2]),
        plt_assigned: std::cell::RefCell::new(FastMap::default()),
        new_plts: std::cell::RefCell::new(Vec::new()),
    };
    if !changed.is_empty() {
        let object_bytes = |index: usize| identities[index].0[0];
        let total: u64 = (0..linker.resolved.len())
            .filter(|&index| state::is_patchable_input(linker.resolved[index].kind))
            .map(object_bytes)
            .sum();
        let moved: u64 = changed.iter().map(|&(index, _)| object_bytes(index)).sum();
        if moved > PATCH_ALWAYS_BYTES && moved * PATCH_SHARE_MAX_DIVISOR > total {
            return Err(format!(
                "{} objects changed ({moved} of {total} bytes): a full link is cheaper",
                changed.len()
            ));
        }
        let parsed_entries: Vec<Result<Changed, String>> = if changed.len() > 1 {
            crate::par::map_limited(changed.len(), 8, |position| {
                let (index, object) = changed[position];
                let kind = linker.resolved[index].kind;
                let path = linker.resolved[index].path.clone();
                let raw = files.read(&path).ok_or_else(|| format!("{path} is unreadable"))?;
                let bytes = read_patchable_object(kind, raw).ok_or_else(|| format!("{path} changed and is not a single-object archive"))?;
                let parsed = Object::parse(0, bytes).map_err(|what| format!("{path}: {what}"))?;
                Ok(Changed {
                    object: parsed,
                    record: old.object(object as usize),
                    path,
                    live: DenseBitSet::new_empty(0),
                    addresses: Vec::new(),
                    kept: DenseBitSet::new_empty(0),
                    old_functions: Vec::new(),
                    reused: Vec::new(),
                })
            })
        } else {
            changed
                .iter()
                .map(|&(index, object)| {
                    let kind = linker.resolved[index].kind;
                    let path = linker.resolved[index].path.clone();
                    let raw = files.read(&path).ok_or_else(|| format!("{path} is unreadable"))?;
                    let bytes =
                        read_patchable_object(kind, raw).ok_or_else(|| format!("{path} changed and is not a single-object archive"))?;
                    let parsed = Object::parse(0, bytes).map_err(|what| format!("{path}: {what}"))?;
                    Ok(Changed {
                        object: parsed,
                        record: old.object(object as usize),
                        path,
                        live: DenseBitSet::new_empty(0),
                        addresses: Vec::new(),
                        kept: DenseBitSet::new_empty(0),
                        old_functions: Vec::new(),
                        reused: Vec::new(),
                    })
                })
                .collect()
        };
        let mut entries = Vec::with_capacity(changed.len());
        for entry in parsed_entries {
            entries.push(entry?);
        }
        if let Some(first) = entries.first() {
            patcher.machine = first.object.machine;
        }
        mark("patch_parse");
        let mut patch = if let Some(patch) = text_patch(&old, &entries) {
            mark("patch_text");
            patch
        } else {
            build(&mut patcher, &mut entries).map_err(|why| format!("{why} ({} objects changed)", changed.len()))?
        };
        mark("patch_build");
        let out = output
            .existing(&options.output, old.header.output_bytes)
            .ok_or("the output cannot be opened for patching")?;
        apply_patch(&mut patcher, &mut patch, out)?;
        mark("patch_apply");
        slot_edits = std::mem::take(&mut patch.state_edits);
        let trampolined: crate::FastSet<u64> = patch.trampolines.iter().copied().collect();
        for entry in &entries {
            retired.extend(
                entry
                    .old_functions
                    .iter()
                    .filter(|(_, address, _)| trampolined.contains(address))
                    .map(|&(index, _, _)| index),
            );
        }
        written = patch.writes.iter().map(|&(_, _, len)| len as u64).sum::<u64>()
            + ((patch.dynamics.0.len() + patch.dynamics.1.len()) * elf::RELA_BYTES) as u64
            + patch.fdes.len() as u64 * EH_HDR_ENTRY_BYTES;
    }
    let inputs: Vec<InputRecord> = identities
        .into_iter()
        .enumerate()
        .map(|(index, (identity, hash))| {
            let record = old.input(index);
            InputRecord {
                kind: record.kind,
                identity,
                hash,
                object: record.object,
            }
        })
        .collect();
    let mut edits = old.edits(&patcher.header, &inputs, &retired);
    edits.extend(slot_edits);
    Ok(Outcome::Patched {
        path: options.output.clone(),
        changed: changed.len(),
        written,
        rehashed,
        state: edits,
    })
}

pub struct DeltaPatch {
    pub written: u64,
    pub trampolines: usize,
    pub state_edits: Vec<(u64, Vec<u8>)>,
}

pub fn patch_delta(image: &mut [u8], state_bytes: &[u8], delta_object: &[u8]) -> Result<DeltaPatch, String> {
    let old = State::parse(state_bytes).ok_or("state from a previous link is unreadable")?;
    if image.len() as u64 != old.header.output_bytes {
        return Err("image size does not match state".to_string());
    }
    let parsed = Object::parse(0, delta_object).map_err(|what| format!("delta object: {what}"))?;
    let sections = parsed.sections.len() as u32;
    let mut patcher = Patcher {
        state: &old,
        header: old.header,
        machine: parsed.machine,
        got_used: std::cell::Cell::new(old.header.got_slots),
        assigned: std::cell::RefCell::new(FastMap::default()),
        new_slots: std::cell::RefCell::new(Vec::new()),
        tls_assigned: std::cell::RefCell::new(FastMap::default()),
        new_tls_slots: std::cell::RefCell::new(Vec::new()),
        tls_ld_slot: std::cell::Cell::new(old.header.tls_ld),
        new_tls_ld: std::cell::Cell::new(None),
        text_used: std::cell::Cell::new(old.header.grow_text[2]),
        plt_assigned: std::cell::RefCell::new(FastMap::default()),
        new_plts: std::cell::RefCell::new(Vec::new()),
    };
    let mut entries = vec![Changed {
        object: parsed,
        record: state::ObjectRecord {
            interface: 0,
            sections,
            eh_start: 0,
            eh_layout: 0,
            placed_first: 0,
            placed_count: 0,
            groups_first: 0,
            groups_count: 0,
            functions_first: 0,
            functions_count: 0,
        },
        path: "<delta>".to_string(),
        live: DenseBitSet::new_empty(0),
        addresses: Vec::new(),
        kept: DenseBitSet::new_empty(0),
        old_functions: Vec::new(),
        reused: Vec::new(),
    }];
    let mut patch = build(&mut patcher, &mut entries)?;
    patcher.header.flags |= state::FLAG_DELTA_PATCHED;
    apply_patch(&mut patcher, &mut patch, image)?;
    let written = patch.writes.iter().map(|&(_, _, len)| len as u64).sum::<u64>()
        + ((patch.dynamics.0.len() + patch.dynamics.1.len()) * elf::RELA_BYTES) as u64
        + patch.fdes.len() as u64 * EH_HDR_ENTRY_BYTES;
    let trampolines = patch.trampolines.len();
    let mut state_edits = vec![old.header_edit(&patcher.header)];
    state_edits.extend(patch.state_edits);
    Ok(DeltaPatch {
        written,
        trampolines,
        state_edits,
    })
}

pub fn patch_delta_archive(image: &mut [u8], state_bytes: &[u8], delta_archive: &[u8]) -> Result<DeltaPatch, String> {
    let member = crate::archive::single_elf_member(delta_archive).ok_or("delta archive does not contain a single ELF object")?;
    patch_delta(image, state_bytes, member)
}

pub fn apply_state_edits(state: &mut [u8], edits: &[(u64, Vec<u8>)]) -> Result<(), String> {
    for (offset, bytes) in edits {
        let start = usize::try_from(*offset).map_err(|_| "state edit offset overflow".to_string())?;
        let end = start.checked_add(bytes.len()).ok_or("state edit range overflow")?;
        if end > state.len() {
            return Err("state edit out of bounds".to_string());
        }
        state[start..end].copy_from_slice(bytes);
    }
    Ok(())
}

const SHA256_K: [u32; 64] = [
    0x428a_2f98,
    0x7137_4491,
    0xb5c0_fbcf,
    0xe9b5_dba5,
    0x3956_c25b,
    0x59f1_11f1,
    0x923f_82a4,
    0xab1c_5ed5,
    0xd807_aa98,
    0x1283_5b01,
    0x2431_85be,
    0x550c_7dc3,
    0x72be_5d74,
    0x80de_b1fe,
    0x9bdc_06a7,
    0xc19b_f174,
    0xe49b_69c1,
    0xefbe_4786,
    0x0fc1_9dc6,
    0x240c_a1cc,
    0x2de9_2c6f,
    0x4a74_84aa,
    0x5cb0_a9dc,
    0x76f9_88da,
    0x983e_5152,
    0xa831_c66d,
    0xb003_27c8,
    0xbf59_7fc7,
    0xc6e0_0bf3,
    0xd5a7_9147,
    0x06ca_6351,
    0x1429_2967,
    0x27b7_0a85,
    0x2e1b_2138,
    0x4d2c_6dfc,
    0x5338_0d13,
    0x650a_7354,
    0x766a_0abb,
    0x81c2_c92e,
    0x9272_2c85,
    0xa2bf_e8a1,
    0xa81a_664b,
    0xc24b_8b70,
    0xc76c_51a3,
    0xd192_e819,
    0xd699_0624,
    0xf40e_3585,
    0x106a_a070,
    0x19a4_c116,
    0x1e37_6c08,
    0x2748_774c,
    0x34b0_bcb5,
    0x391c_0cb3,
    0x4ed8_aa4a,
    0x5b9c_ca4f,
    0x682e_6ff3,
    0x748f_82ee,
    0x78a5_636f,
    0x84c8_7814,
    0x8cc7_0208,
    0x90be_fffa,
    0xa450_6ceb,
    0xbef9_a3f7,
    0xc671_78f2,
];

const SHA256_IV: [u32; 8] = [
    0x6a09_e667,
    0xbb67_ae85,
    0x3c6e_f372,
    0xa54f_f53a,
    0x510e_527f,
    0x9b05_688c,
    0x1f83_d9ab,
    0x5be0_cd19,
];

fn sha256_compress(state: &mut [u32; 8], block: &[u8; 64]) {
    let mut w = [0u32; 64];
    for (i, slot) in w.iter_mut().enumerate().take(16) {
        let at = i * 4;
        *slot = u32::from_be_bytes([block[at], block[at + 1], block[at + 2], block[at + 3]]);
    }
    for i in 16..64 {
        let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
        let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
        w[i] = w[i - 16].wrapping_add(s0).wrapping_add(w[i - 7]).wrapping_add(s1);
    }
    let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut h] = *state;
    for i in 0..64 {
        let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
        let ch = (e & f) ^ ((!e) & g);
        let temp1 = h.wrapping_add(s1).wrapping_add(ch).wrapping_add(SHA256_K[i]).wrapping_add(w[i]);
        let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
        let maj = (a & b) ^ (a & c) ^ (b & c);
        let temp2 = s0.wrapping_add(maj);
        h = g;
        g = f;
        f = e;
        e = d.wrapping_add(temp1);
        d = c;
        c = b;
        b = a;
        a = temp1.wrapping_add(temp2);
    }
    state[0] = state[0].wrapping_add(a);
    state[1] = state[1].wrapping_add(b);
    state[2] = state[2].wrapping_add(c);
    state[3] = state[3].wrapping_add(d);
    state[4] = state[4].wrapping_add(e);
    state[5] = state[5].wrapping_add(f);
    state[6] = state[6].wrapping_add(g);
    state[7] = state[7].wrapping_add(h);
}

fn sha256(bytes: &[u8]) -> [u8; 32] {
    let mut state = SHA256_IV;
    let (blocks, rest) = bytes.as_chunks::<64>();
    for block in blocks {
        sha256_compress(&mut state, block);
    }
    let bit_len = (bytes.len() as u64).wrapping_mul(8);
    let mut tail = [0u8; 128];
    tail[..rest.len()].copy_from_slice(rest);
    tail[rest.len()] = 0x80;
    let total = if rest.len() + 9 <= 64 { 64 } else { 128 };
    tail[total - 8..total].copy_from_slice(&bit_len.to_be_bytes());
    let first: &[u8; 64] = tail[..64].try_into().expect("sixty-four bytes");
    sha256_compress(&mut state, first);
    if total == 128 {
        let second: &[u8; 64] = tail[64..128].try_into().expect("sixty-four bytes");
        sha256_compress(&mut state, second);
    }
    let mut out = [0u8; 32];
    for (i, word) in state.iter().enumerate() {
        out[i * 4..i * 4 + 4].copy_from_slice(&word.to_be_bytes());
    }
    out
}

fn put_be_u32(out: &mut Vec<u8>, value: u32) {
    out.extend_from_slice(&value.to_be_bytes());
}

fn put_be_u64(out: &mut Vec<u8>, value: u64) {
    out.extend_from_slice(&value.to_be_bytes());
}

fn be_u32_at(bytes: &[u8], at: usize) -> u32 {
    u32::from_be_bytes([bytes[at], bytes[at + 1], bytes[at + 2], bytes[at + 3]])
}

fn be_u64_at(bytes: &[u8], at: usize) -> u64 {
    u64::from_be_bytes([
        bytes[at],
        bytes[at + 1],
        bytes[at + 2],
        bytes[at + 3],
        bytes[at + 4],
        bytes[at + 5],
        bytes[at + 6],
        bytes[at + 7],
    ])
}

fn macho_name16(bytes: &[u8]) -> &[u8] {
    let end = bytes.iter().position(|&b| b == 0).unwrap_or(bytes.len());
    &bytes[..end]
}

fn write_name16(dst: &mut [u8], name: &[u8]) {
    assert_eq!(dst.len(), 16);
    dst.fill(0);
    let len = name.len().min(16);
    dst[..len].copy_from_slice(&name[..len]);
}

#[derive(Clone, Copy)]
struct MachoSegment {
    cmd_offset: usize,
    vmaddr: u64,
    fileoff: u64,
    filesize: u64,
    is_text: bool,
    is_linkedit: bool,
}

#[derive(Clone, Copy)]
struct MachoCmdInfo {
    cmd: u32,
    offset: usize,
    size: usize,
}

struct ParsedMacho {
    filetype: u32,
    ncmds: u32,
    sizeofcmds: u32,
    cmds: Vec<MachoCmdInfo>,
    segments: Vec<MachoSegment>,
    first_section_fileoff: u64,
    symtab_cmd: Option<usize>,
    code_sig_cmd: Option<usize>,
}

fn parse_macho_arm64(bytes: &[u8]) -> Result<ParsedMacho, String> {
    if bytes.len() < MACHO_HEADER_BYTES {
        return Err("Mach-O image shorter than header".to_string());
    }
    let magic = elf::u32_at(bytes, 0);
    if magic != MH_MAGIC_64 {
        return Err(format!("expected 64-bit Mach-O magic, got {magic:#x}"));
    }
    let cputype = elf::u32_at(bytes, 4);
    if cputype != CPU_TYPE_ARM64 {
        return Err(format!("expected arm64 Mach-O cputype, got {cputype:#x}"));
    }
    let filetype = elf::u32_at(bytes, 12);
    let ncmds = elf::u32_at(bytes, 16);
    let sizeofcmds = elf::u32_at(bytes, 20);
    let cmds_end = MACHO_HEADER_BYTES
        .checked_add(sizeofcmds as usize)
        .filter(|&end| end <= bytes.len())
        .ok_or("Mach-O load commands exceed image bounds")?;
    let mut cmds = Vec::with_capacity(ncmds as usize);
    let mut segments = Vec::new();
    let mut first_section_fileoff = u64::MAX;
    let mut symtab_cmd = None;
    let mut code_sig_cmd = None;
    let mut cursor = MACHO_HEADER_BYTES;
    for _ in 0..ncmds {
        if cursor + 8 > cmds_end {
            return Err("truncated Mach-O load command header".to_string());
        }
        let cmd = elf::u32_at(bytes, cursor);
        let cmdsize = elf::u32_at(bytes, cursor + 4) as usize;
        if cmdsize < 8 || cursor + cmdsize > cmds_end {
            return Err("invalid Mach-O load command size".to_string());
        }
        cmds.push(MachoCmdInfo {
            cmd,
            offset: cursor,
            size: cmdsize,
        });
        match cmd {
            LC_SEGMENT_64 => {
                if cmdsize < MACHO_SEGMENT_64_BYTES {
                    return Err("truncated LC_SEGMENT_64".to_string());
                }
                let segname = macho_name16(&bytes[cursor + 8..cursor + 24]);
                let vmaddr = elf::u64_at(bytes, cursor + 24);
                let fileoff = elf::u64_at(bytes, cursor + 40);
                let filesize = elf::u64_at(bytes, cursor + 48);
                let nsects = elf::u32_at(bytes, cursor + 64) as usize;
                if MACHO_SEGMENT_64_BYTES + nsects.saturating_mul(MACHO_SECTION_64_BYTES) > cmdsize {
                    return Err("LC_SEGMENT_64 section count exceeds cmdsize".to_string());
                }
                for s in 0..nsects {
                    let s_off = cursor + MACHO_SEGMENT_64_BYTES + s * MACHO_SECTION_64_BYTES;
                    let sect_fileoff = elf::u32_at(bytes, s_off + 48) as u64;
                    if sect_fileoff != 0 && sect_fileoff < first_section_fileoff {
                        first_section_fileoff = sect_fileoff;
                    }
                }
                segments.push(MachoSegment {
                    cmd_offset: cursor,
                    vmaddr,
                    fileoff,
                    filesize,
                    is_text: segname == b"__TEXT",
                    is_linkedit: segname == b"__LINKEDIT",
                });
            }
            LC_SYMTAB => {
                if cmdsize < 24 {
                    return Err("truncated LC_SYMTAB".to_string());
                }
                symtab_cmd = Some(cursor);
            }
            LC_CODE_SIGNATURE => {
                if cmdsize < MACHO_LINKEDIT_DATA_BYTES {
                    return Err("truncated LC_CODE_SIGNATURE".to_string());
                }
                code_sig_cmd = Some(cursor);
            }
            _ => {}
        }
        cursor += cmdsize;
    }
    Ok(ParsedMacho {
        filetype,
        ncmds,
        sizeofcmds,
        cmds,
        segments,
        first_section_fileoff,
        symtab_cmd,
        code_sig_cmd,
    })
}

fn find_macho_symbol_vmaddr(bytes: &[u8], symtab_cmd: usize, name: &str) -> Result<u64, String> {
    let symoff = elf::u32_at(bytes, symtab_cmd + 8) as usize;
    let nsyms = elf::u32_at(bytes, symtab_cmd + 12) as usize;
    let stroff = elf::u32_at(bytes, symtab_cmd + 16) as usize;
    let strsize = elf::u32_at(bytes, symtab_cmd + 20) as usize;
    let sym_end = symoff
        .checked_add(nsyms.saturating_mul(MACHO_NLIST_64_BYTES))
        .filter(|&e| e <= bytes.len())
        .ok_or("Mach-O symtab out of bounds")?;
    let str_end = stroff
        .checked_add(strsize)
        .filter(|&e| e <= bytes.len())
        .ok_or("Mach-O strtab out of bounds")?;
    let symtab = &bytes[symoff..sym_end];
    let strtab = &bytes[stroff..str_end];
    let target = name.as_bytes();
    let prefixed = if name.starts_with('_') { None } else { Some(format!("_{name}")) };
    for i in 0..nsyms {
        let at = i * MACHO_NLIST_64_BYTES;
        let strx = elf::u32_at(symtab, at) as usize;
        let n_type = symtab[at + 4];
        if (n_type & 0x0e) != 0x0e {
            continue;
        }
        let Some(sym_name) = elf::cstr(strtab, strx) else {
            continue;
        };
        if sym_name == target || prefixed.as_deref().is_some_and(|p| sym_name == p.as_bytes()) {
            return Ok(elf::u64_at(symtab, at + 8));
        }
    }
    Err(format!("symbol {name} not found in Mach-O symtab"))
}

struct MachoPatchSegmentSpec<'a> {
    segname: &'a [u8],
    sectname: &'a [u8],
    vmaddr: u64,
    fileoff: u64,
    size_bytes: u64,
    prot: u32,
    sect_flags: u32,
    align_log2: u32,
}

fn build_macho_patch_segment_cmd(spec: &MachoPatchSegmentSpec<'_>) -> Vec<u8> {
    let cmdsize = (MACHO_SEGMENT_64_BYTES + MACHO_SECTION_64_BYTES) as u32;
    let mut buf = vec![0u8; cmdsize as usize];
    put_u32(&mut buf, 0, LC_SEGMENT_64);
    put_u32(&mut buf, 4, cmdsize);
    write_name16(&mut buf[8..24], spec.segname);
    put_u64(&mut buf, 24, spec.vmaddr);
    put_u64(&mut buf, 32, spec.size_bytes);
    put_u64(&mut buf, 40, spec.fileoff);
    put_u64(&mut buf, 48, spec.size_bytes);
    put_u32(&mut buf, 56, spec.prot);
    put_u32(&mut buf, 60, spec.prot);
    put_u32(&mut buf, 64, 1);
    put_u32(&mut buf, 68, 0);
    let s = MACHO_SEGMENT_64_BYTES;
    write_name16(&mut buf[s..s + 16], spec.sectname);
    write_name16(&mut buf[s + 16..s + 32], spec.segname);
    put_u64(&mut buf, s + 32, spec.vmaddr);
    put_u64(&mut buf, s + 40, spec.size_bytes);
    put_u32(&mut buf, s + 48, spec.fileoff as u32);
    put_u32(&mut buf, s + 52, spec.align_log2);
    put_u32(&mut buf, s + 56, 0);
    put_u32(&mut buf, s + 60, 0);
    put_u32(&mut buf, s + 64, spec.sect_flags);
    buf
}

fn shift_u32_field(buf: &mut [u8], at: usize, min_off: u64, delta: u64) -> Result<(), String> {
    let val = elf::u32_at(buf, at) as u64;
    if val != 0 && val >= min_off {
        let shifted = val.checked_add(delta).ok_or("Mach-O load command offset overflow")?;
        let narrow = u32::try_from(shifted).map_err(|_| "Mach-O load command offset exceeds u32".to_string())?;
        put_u32(buf, at, narrow);
    }
    Ok(())
}

fn sign_macho_adhoc(image: &mut Vec<u8>, ident: &str) -> Result<usize, String> {
    let parsed = parse_macho_arm64(image)?;
    let linkedit = parsed
        .segments
        .iter()
        .copied()
        .find(|seg| seg.is_linkedit)
        .ok_or("Mach-O missing __LINKEDIT segment")?;
    let text_seg = parsed
        .segments
        .iter()
        .copied()
        .find(|seg| seg.is_text)
        .ok_or("Mach-O missing __TEXT segment")?;
    let pre_sig_end = if let Some(sig_cmd) = parsed.code_sig_cmd {
        let old_off = elf::u32_at(image, sig_cmd + 8) as u64;
        let old_size = elf::u32_at(image, sig_cmd + 12) as u64;
        if old_off >= linkedit.fileoff && old_off + old_size == linkedit.fileoff + linkedit.filesize {
            old_off as usize
        } else {
            (linkedit.fileoff + linkedit.filesize) as usize
        }
    } else {
        (linkedit.fileoff + linkedit.filesize) as usize
    };
    if pre_sig_end > image.len() {
        return Err("__LINKEDIT exceeds Mach-O image length".to_string());
    }
    image.truncate(pre_sig_end);

    let sig_cmd_offset = match parsed.code_sig_cmd {
        Some(at) => at,
        None => {
            let insert_at = MACHO_HEADER_BYTES + parsed.sizeofcmds as usize;
            let needed_end = insert_at + MACHO_LINKEDIT_DATA_BYTES;
            if needed_end as u64 > parsed.first_section_fileoff || needed_end > image.len() {
                return Err("insufficient Mach-O header padding for LC_CODE_SIGNATURE".to_string());
            }
            put_u32(image, insert_at, LC_CODE_SIGNATURE);
            put_u32(image, insert_at + 4, MACHO_LINKEDIT_DATA_BYTES as u32);
            put_u32(image, 16, parsed.ncmds + 1);
            put_u32(image, 20, parsed.sizeofcmds + MACHO_LINKEDIT_DATA_BYTES as u32);
            insert_at
        }
    };

    let code_limit = align_up(image.len() as u64, CS_SIGN_ALIGN_BYTES) as usize;
    image.resize(code_limit, 0);

    let ident_bytes = ident.as_bytes();
    let ident_offset = CS_CD_HEADER_BYTES;
    let hash_offset = ident_offset + ident_bytes.len() + 1;
    let n_code_slots = code_limit.div_ceil(CS_PAGE_BYTES);
    let cd_len = hash_offset + n_code_slots * (CS_HASH_SIZE_SHA256 as usize);
    let superblob_len = CS_SUPERBLOB_HEADER_BYTES + cd_len;

    let sig_off_u32 = u32::try_from(code_limit).map_err(|_| "signature offset exceeds u32".to_string())?;
    let sig_len_u32 = u32::try_from(superblob_len).map_err(|_| "signature length exceeds u32".to_string())?;
    put_u32(image, sig_cmd_offset + 8, sig_off_u32);
    put_u32(image, sig_cmd_offset + 12, sig_len_u32);

    let new_linkedit_filesize = (code_limit as u64 + superblob_len as u64) - linkedit.fileoff;
    let new_linkedit_vmsize = align_up(new_linkedit_filesize, MACHO_PAGE_BYTES);
    put_u64(image, linkedit.cmd_offset + 32, new_linkedit_vmsize);
    put_u64(image, linkedit.cmd_offset + 48, new_linkedit_filesize);

    let mut sig = Vec::with_capacity(superblob_len);
    put_be_u32(&mut sig, CSMAGIC_EMBEDDED_SIGNATURE);
    put_be_u32(&mut sig, sig_len_u32);
    put_be_u32(&mut sig, 1);
    put_be_u32(&mut sig, CSSLOT_CODEDIRECTORY);
    put_be_u32(&mut sig, CS_SUPERBLOB_HEADER_BYTES as u32);
    assert_eq!(sig.len(), CS_SUPERBLOB_HEADER_BYTES);

    put_be_u32(&mut sig, CSMAGIC_CODEDIRECTORY);
    put_be_u32(&mut sig, cd_len as u32);
    put_be_u32(&mut sig, CS_CD_VERSION);
    put_be_u32(&mut sig, CS_ADHOC);
    put_be_u32(&mut sig, hash_offset as u32);
    put_be_u32(&mut sig, ident_offset as u32);
    put_be_u32(&mut sig, 0);
    put_be_u32(&mut sig, n_code_slots as u32);
    put_be_u32(&mut sig, sig_off_u32);
    sig.push(CS_HASH_SIZE_SHA256);
    sig.push(CS_HASHTYPE_SHA256);
    sig.push(0);
    sig.push(CS_PAGE_SHIFT);
    put_be_u32(&mut sig, 0);
    put_be_u32(&mut sig, 0);
    put_be_u32(&mut sig, 0);
    put_be_u32(&mut sig, 0);
    put_be_u64(&mut sig, 0);
    put_be_u64(&mut sig, text_seg.fileoff);
    put_be_u64(&mut sig, text_seg.filesize);
    put_be_u64(&mut sig, if parsed.filetype == MH_EXECUTE { CS_EXECSEG_MAIN_BINARY } else { 0 });
    assert_eq!(sig.len(), CS_SUPERBLOB_HEADER_BYTES + CS_CD_HEADER_BYTES);

    sig.extend_from_slice(ident_bytes);
    sig.push(0);
    assert_eq!(sig.len(), CS_SUPERBLOB_HEADER_BYTES + hash_offset);

    for slot in 0..n_code_slots {
        let start = slot * CS_PAGE_BYTES;
        let end = (start + CS_PAGE_BYTES).min(code_limit);
        let digest = sha256(&image[start..end]);
        sig.extend_from_slice(&digest);
    }
    assert_eq!(sig.len(), superblob_len);
    image.extend_from_slice(&sig);
    Ok(n_code_slots)
}

fn verify_macho_adhoc(image: &[u8]) -> Result<usize, String> {
    let parsed = parse_macho_arm64(image)?;
    let sig_cmd = parsed.code_sig_cmd.ok_or("Mach-O missing LC_CODE_SIGNATURE")?;
    let dataoff = elf::u32_at(image, sig_cmd + 8) as usize;
    let datasize = elf::u32_at(image, sig_cmd + 12) as usize;
    let sig_end = dataoff
        .checked_add(datasize)
        .filter(|&e| e <= image.len())
        .ok_or("LC_CODE_SIGNATURE out of bounds")?;
    let blob = &image[dataoff..sig_end];
    if blob.len() < CS_SUPERBLOB_HEADER_BYTES {
        return Err("truncated CS_SuperBlob".to_string());
    }
    if be_u32_at(blob, 0) != CSMAGIC_EMBEDDED_SIGNATURE {
        return Err("bad CS_SuperBlob magic".to_string());
    }
    if be_u32_at(blob, 4) as usize != blob.len() {
        return Err("CS_SuperBlob length mismatch".to_string());
    }
    let count = be_u32_at(blob, 8) as usize;
    if count < 1 || 12 + count * 8 > blob.len() {
        return Err("invalid CS_SuperBlob index count".to_string());
    }
    let mut cd_offset = None;
    for i in 0..count {
        let idx_at = 12 + i * 8;
        if be_u32_at(blob, idx_at) == CSSLOT_CODEDIRECTORY {
            cd_offset = Some(be_u32_at(blob, idx_at + 4) as usize);
            break;
        }
    }
    let cd_off = cd_offset.ok_or("CS_SuperBlob missing CodeDirectory slot")?;
    if cd_off + CS_CD_HEADER_BYTES > blob.len() {
        return Err("truncated CS_CodeDirectory".to_string());
    }
    let cd = &blob[cd_off..];
    if be_u32_at(cd, 0) != CSMAGIC_CODEDIRECTORY {
        return Err("bad CS_CodeDirectory magic".to_string());
    }
    let cd_len = be_u32_at(cd, 4) as usize;
    if cd_len > cd.len() || cd_len < CS_CD_HEADER_BYTES {
        return Err("invalid CS_CodeDirectory length".to_string());
    }
    let flags = be_u32_at(cd, 12);
    if flags & CS_ADHOC == 0 {
        return Err("CS_CodeDirectory missing CS_ADHOC flag".to_string());
    }
    let hash_offset = be_u32_at(cd, 16) as usize;
    let n_code_slots = be_u32_at(cd, 28) as usize;
    let code_limit = be_u32_at(cd, 32) as usize;
    let hash_size = cd[36];
    let hash_type = cd[37];
    let page_shift = cd[39];
    if hash_size != CS_HASH_SIZE_SHA256 || hash_type != CS_HASHTYPE_SHA256 || page_shift != CS_PAGE_SHIFT {
        return Err("unexpected CodeDirectory hash or page parameters".to_string());
    }
    if code_limit != dataoff {
        return Err("CodeDirectory codeLimit does not match signature offset".to_string());
    }
    let expected_slots = code_limit.div_ceil(CS_PAGE_BYTES);
    if n_code_slots != expected_slots {
        return Err("CodeDirectory slot count mismatch".to_string());
    }
    let slots_end = hash_offset
        .checked_add(n_code_slots.saturating_mul(CS_HASH_SIZE_SHA256 as usize))
        .filter(|&e| e <= cd_len)
        .ok_or("CodeDirectory code slots out of bounds")?;
    let _ = slots_end;
    let _exec_flags = be_u64_at(cd, 80);
    for slot in 0..n_code_slots {
        let start = slot * CS_PAGE_BYTES;
        let end = (start + CS_PAGE_BYTES).min(code_limit);
        let expected = sha256(&image[start..end]);
        let stored_at = hash_offset + slot * (CS_HASH_SIZE_SHA256 as usize);
        if &cd[stored_at..stored_at + 32] != expected.as_slice() {
            return Err(format!("CodeDirectory SHA-256 mismatch on page {slot}"));
        }
    }
    Ok(n_code_slots)
}

pub fn splice_macho_arm64(image: &[u8], symbol_name: &str, patch_text: &[u8], patch_data: &[u8], ident: &str) -> Result<Vec<u8>, String> {
    if patch_text.is_empty() {
        return Err("patch_text must not be empty".to_string());
    }
    let parsed = parse_macho_arm64(image)?;
    let linkedit = parsed
        .segments
        .iter()
        .copied()
        .find(|seg| seg.is_linkedit)
        .ok_or("Mach-O missing __LINKEDIT segment")?;
    let symtab_cmd = parsed.symtab_cmd.ok_or("Mach-O missing LC_SYMTAB")?;
    let old_sym_vmaddr = find_macho_symbol_vmaddr(image, symtab_cmd, symbol_name)?;
    let sym_seg = parsed
        .segments
        .iter()
        .copied()
        .find(|seg| old_sym_vmaddr >= seg.vmaddr && old_sym_vmaddr < seg.vmaddr.saturating_add(seg.filesize))
        .ok_or("patched symbol does not fall inside a file-backed Mach-O segment")?;
    let old_sym_fileoff = (sym_seg.fileoff + (old_sym_vmaddr - sym_seg.vmaddr)) as usize;

    let patch_text_aligned = align_up(patch_text.len() as u64, MACHO_PAGE_BYTES);
    let patch_data_aligned = if patch_data.is_empty() {
        0
    } else {
        align_up(patch_data.len() as u64, MACHO_PAGE_BYTES)
    };
    let total_patch_bytes = patch_text_aligned + patch_data_aligned;
    let new_seg_cmds_count = if patch_data_aligned > 0 { 2usize } else { 1usize };
    let need_sig_cmd = parsed.code_sig_cmd.is_none();
    let added_cmd_bytes =
        new_seg_cmds_count * (MACHO_SEGMENT_64_BYTES + MACHO_SECTION_64_BYTES) + if need_sig_cmd { MACHO_LINKEDIT_DATA_BYTES } else { 0 };
    let new_cmds_end = MACHO_HEADER_BYTES + parsed.sizeofcmds as usize + added_cmd_bytes;
    if new_cmds_end as u64 > parsed.first_section_fileoff || linkedit.fileoff as usize > image.len() {
        return Err("insufficient Mach-O header padding for spliced segments".to_string());
    }

    let old_linkedit_end = (linkedit.fileoff + linkedit.filesize) as usize;
    if old_linkedit_end > image.len() {
        return Err("__LINKEDIT exceeds Mach-O image length".to_string());
    }
    let old_linkedit_payload_end = if let Some(sig_cmd) = parsed.code_sig_cmd {
        let sig_off = elf::u32_at(image, sig_cmd + 8) as usize;
        let sig_size = elf::u32_at(image, sig_cmd + 12) as usize;
        if sig_off >= linkedit.fileoff as usize && sig_off + sig_size == old_linkedit_end {
            sig_off
        } else {
            old_linkedit_end
        }
    } else {
        old_linkedit_end
    };
    let linkedit_payload = &image[linkedit.fileoff as usize..old_linkedit_payload_end];

    let patch_text_vmaddr = align_up(linkedit.vmaddr, MACHO_PAGE_BYTES);
    let patch_text_fileoff = linkedit.fileoff;
    let patch_data_vmaddr = patch_text_vmaddr + patch_text_aligned;
    let patch_data_fileoff = patch_text_fileoff + patch_text_aligned;
    let new_linkedit_vmaddr = align_up(patch_data_vmaddr + patch_data_aligned, MACHO_PAGE_BYTES);
    let new_linkedit_fileoff = linkedit.fileoff + total_patch_bytes;

    let text_seg_cmd = build_macho_patch_segment_cmd(&MachoPatchSegmentSpec {
        segname: b"__TEXT_PATCH",
        sectname: b"__text",
        vmaddr: patch_text_vmaddr,
        fileoff: patch_text_fileoff,
        size_bytes: patch_text_aligned,
        prot: VM_PROT_READ | VM_PROT_EXEC,
        sect_flags: S_ATTR_PURE_INSTRUCTIONS | S_ATTR_SOME_INSTRUCTIONS,
        align_log2: 2,
    });
    let data_seg_cmd = (patch_data_aligned > 0).then(|| {
        build_macho_patch_segment_cmd(&MachoPatchSegmentSpec {
            segname: b"__DATA_PATCH",
            sectname: b"__data",
            vmaddr: patch_data_vmaddr,
            fileoff: patch_data_fileoff,
            size_bytes: patch_data_aligned,
            prot: VM_PROT_READ | VM_PROT_WRITE,
            sect_flags: 0,
            align_log2: 3,
        })
    });

    let mut new_cmds = Vec::with_capacity(parsed.sizeofcmds as usize + added_cmd_bytes);
    let mut new_ncmds = parsed.ncmds + new_seg_cmds_count as u32;
    let old_le_off = linkedit.fileoff;
    for info in &parsed.cmds {
        if info.offset == linkedit.cmd_offset {
            new_cmds.extend_from_slice(&text_seg_cmd);
            if let Some(ref data_cmd) = data_seg_cmd {
                new_cmds.extend_from_slice(data_cmd);
            }
        }
        let mut cmd_buf = image[info.offset..info.offset + info.size].to_vec();
        match info.cmd {
            LC_SEGMENT_64 if info.offset == linkedit.cmd_offset => {
                put_u64(&mut cmd_buf, 24, new_linkedit_vmaddr);
                put_u64(&mut cmd_buf, 32, align_up(linkedit_payload.len() as u64, MACHO_PAGE_BYTES));
                put_u64(&mut cmd_buf, 40, new_linkedit_fileoff);
                put_u64(&mut cmd_buf, 48, linkedit_payload.len() as u64);
            }
            LC_SYMTAB => {
                shift_u32_field(&mut cmd_buf, 8, old_le_off, total_patch_bytes)?;
                shift_u32_field(&mut cmd_buf, 16, old_le_off, total_patch_bytes)?;
            }
            LC_DYSYMTAB => {
                for field in [32, 40, 48, 56, 64, 72] {
                    if field + 4 <= cmd_buf.len() {
                        shift_u32_field(&mut cmd_buf, field, old_le_off, total_patch_bytes)?;
                    }
                }
            }
            LC_DYLD_INFO | LC_DYLD_INFO_ONLY => {
                for field in [8, 16, 24, 32, 40] {
                    if field + 4 <= cmd_buf.len() {
                        shift_u32_field(&mut cmd_buf, field, old_le_off, total_patch_bytes)?;
                    }
                }
            }
            LC_FUNCTION_STARTS | LC_DATA_IN_CODE | LC_DYLD_EXPORTS_TRIE | LC_DYLD_CHAINED_FIXUPS | LC_CODE_SIGNATURE => {
                shift_u32_field(&mut cmd_buf, 8, old_le_off, total_patch_bytes)?;
            }
            _ => {}
        }
        new_cmds.extend_from_slice(&cmd_buf);
    }
    if need_sig_cmd {
        let mut sig_cmd = [0u8; MACHO_LINKEDIT_DATA_BYTES];
        put_u32(&mut sig_cmd, 0, LC_CODE_SIGNATURE);
        put_u32(&mut sig_cmd, 4, MACHO_LINKEDIT_DATA_BYTES as u32);
        new_cmds.extend_from_slice(&sig_cmd);
        new_ncmds += 1;
    }
    assert_eq!(new_cmds.len(), parsed.sizeofcmds as usize + added_cmd_bytes);

    let mut out = Vec::with_capacity(linkedit.fileoff as usize + total_patch_bytes as usize + linkedit_payload.len() + 4096);
    out.extend_from_slice(&image[..linkedit.fileoff as usize]);
    put_u32(&mut out, 16, new_ncmds);
    put_u32(&mut out, 20, new_cmds.len() as u32);
    out[MACHO_HEADER_BYTES..MACHO_HEADER_BYTES + new_cmds.len()].copy_from_slice(&new_cmds);

    let (tramp_bytes, tramp_len) =
        encode_aarch64_trampoline(old_sym_vmaddr, patch_text_vmaddr).ok_or("Mach-O arm64 trampoline out of range")?;
    let seg_file_end = (sym_seg.fileoff + sym_seg.filesize) as usize;
    if old_sym_fileoff + tramp_len > seg_file_end || old_sym_fileoff + tramp_len > out.len() {
        return Err("Mach-O arm64 trampoline falls outside symbol segment".to_string());
    }
    out[old_sym_fileoff..old_sym_fileoff + tramp_len].copy_from_slice(&tramp_bytes[..tramp_len]);

    out.extend_from_slice(patch_text);
    out.resize((patch_text_fileoff + patch_text_aligned) as usize, 0);
    if patch_data_aligned > 0 {
        out.extend_from_slice(patch_data);
        out.resize((patch_data_fileoff + patch_data_aligned) as usize, 0);
    }
    assert_eq!(out.len(), new_linkedit_fileoff as usize);
    out.extend_from_slice(linkedit_payload);

    sign_macho_adhoc(&mut out, ident)?;
    Ok(out)
}

impl DeltaPatch {
    pub fn encode_aarch64_trampoline(at: u64, target: u64) -> Option<([u8; 12], usize)> {
        encode_aarch64_trampoline(at, target)
    }

    pub fn patch_aarch64_reloc(kind: u32, bytes: &mut [u8], at: usize, place: u64, target: u64, addend: i64) -> Option<()> {
        patch_aarch64_reloc(kind, bytes, at, place, target, addend)
    }

    pub fn splice_macho_arm64(
        image: &[u8],
        symbol_name: &str,
        patch_text: &[u8],
        patch_data: &[u8],
        ident: &str,
    ) -> Result<Vec<u8>, String> {
        splice_macho_arm64(image, symbol_name, patch_text, patch_data, ident)
    }

    pub fn sign_macho_adhoc(image: &mut Vec<u8>, ident: &str) -> Result<usize, String> {
        sign_macho_adhoc(image, ident)
    }

    pub fn verify_macho_adhoc(image: &[u8]) -> Result<usize, String> {
        verify_macho_adhoc(image)
    }

    pub fn sha256(bytes: &[u8]) -> [u8; 32] {
        sha256(bytes)
    }
}
