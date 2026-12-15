// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/deps"
// RUN: python3 -c "import os, subprocess, sys; rustc, backend, src, out_dir = sys.argv[1:5]; rel = os.path.dirname(backend.split('=',1)[1]); repo = os.path.dirname(os.path.dirname(rel)); deps = os.path.join(out_dir, 'deps'); sim_rlib = os.path.join(deps, 'libnanorust_sim_core.rlib'); link_rlib = os.path.join(deps, 'libnanorust_link.rlib'); subprocess.check_call([rustc, '--edition=2024', '--crate-type=rlib', '--crate-name=nanorust_sim_core', '-O', os.path.join(repo, 'crates/sim-core/src/lib.rs'), '-o', sim_rlib]); subprocess.check_call([rustc, '--edition=2024', '--crate-type=rlib', '--crate-name=nanorust_link', '-O', '-L', f'dependency={deps}', '--extern', f'nanorust_sim_core={sim_rlib}', os.path.join(repo, 'crates/link/src/lib.rs'), '-o', link_rlib]); subprocess.check_call([rustc, '--edition=2024', '-O', '-L', f'dependency={deps}', '--extern', f'nanorust_link={link_rlib}', src, '-o', os.path.join(out_dir, 'harness')])" %rustc %backend "%s" "%t.dir"
// RUN: "%t.dir/harness" "%t.dir/short.o" "%t.dir/long.o" "%t.dir/relocs.o" "%t.dir/spliced.macho" > "%t.dir/out.txt"
// RUN: echo "=== SHORT_TRAMPOLINE ===" >> "%t.dir/out.txt"
// RUN: %llvm-objdump -d "%t.dir/short.o" >> "%t.dir/out.txt"
// RUN: echo "=== LONG_TRAMPOLINE ===" >> "%t.dir/out.txt"
// RUN: %llvm-objdump -d "%t.dir/long.o" >> "%t.dir/out.txt"
// RUN: echo "=== RELOCS ===" >> "%t.dir/out.txt"
// RUN: %llvm-objdump -d "%t.dir/relocs.o" >> "%t.dir/out.txt"
// RUN: python3 -c "import hashlib, struct, sys; b=open(sys.argv[1],'rb').read(); magic,cpu,sub,ftype,ncmds,szcmds,flags,res=struct.unpack_from('<8I',b,0); assert magic==0xfeedfacf and cpu==0x0100000c, (hex(magic),hex(cpu)); segs={}; sig=None; sym=None; cur=32; exec('for _ in range(ncmds):\n c,s=struct.unpack_from(\"<2I\",b,cur)\n if c==0x19: segs[b[cur+8:cur+24].split(bytes([0]),1)[0].decode()]=struct.unpack_from(\"<4Q\",b,cur+24)\n elif c==0x1d: sig=struct.unpack_from(\"<2I\",b,cur+8)\n elif c==0x02: sym=struct.unpack_from(\"<4I\",b,cur+8)\n cur+=s'); assert '__TEXT_PATCH' in segs and '__DATA_PATCH' in segs and '__LINKEDIT' in segs, segs; assert segs['__TEXT_PATCH'][2] < segs['__DATA_PATCH'][2] < segs['__LINKEDIT'][2], segs; assert sym[0] >= segs['__LINKEDIT'][2] and sym[2] >= segs['__LINKEDIT'][2], (sym, segs['__LINKEDIT']); dataoff, datasize = sig; blob=b[dataoff:dataoff+datasize]; sm,sl,sc=struct.unpack_from('>3I',blob,0); assert sm==0xfade0cc0 and sl==datasize and sc==1; stype,soff=struct.unpack_from('>2I',blob,12); assert stype==0; cd=blob[soff:]; cm,cl,cv,cf,hoff,ioff,nspec,ncode,climit=struct.unpack_from('>9I',cd,0); hsize,htype,plat,pshift=cd[36:40]; assert cm==0xfade0c02 and (cf&2)!=0 and hsize==32 and htype==2 and pshift==12 and climit==dataoff; assert ncode==(dataoff+4095)//4096; assert all(hashlib.sha256(b[s*4096:min((s+1)*4096,dataoff)]).digest()==cd[hoff+s*32:hoff+(s+1)*32] for s in range(ncode)); print(f'py_macho_verified slots={ncode} linkedit_off={segs[\"__LINKEDIT\"][2]}')" "%t.dir/spliced.macho" >> "%t.dir/out.txt"
// RUN: %FileCheck "%s" < "%t.dir/out.txt"

// CHECK: sha256_abc_ok=true
// CHECK: short_len=4 long_len=12
// CHECK: relocs_ok=true abs64=0x1122334455667788
// CHECK: macho_splice_verified slots={{[0-9]+}} tamper_rejected=true
// CHECK: === SHORT_TRAMPOLINE ===
// CHECK: 10000: {{.*}} b {{.*}}0x10040
// CHECK: === LONG_TRAMPOLINE ===
// CHECK: 10000: {{.*}} adrp x16, 0x10010000
// CHECK: 10004: {{.*}} add x16, x16, #0x34
// CHECK: 10008: {{.*}} br x16
// CHECK: === RELOCS ===
// CHECK: 10000: {{.*}} bl {{.*}}0x10020
// CHECK: 10004: {{.*}} b {{.*}}0x10104
// CHECK: 10008: {{.*}} adrp x0, 0x15000
// CHECK: 1000c: {{.*}} add x0, x0, #0x123
// CHECK: 10010: {{.*}} ldrb w1, [x0, #0x123]
// CHECK: 10014: {{.*}} ldrh w2, [x0, #0x124]
// CHECK: 10018: {{.*}} ldr w3, [x0, #0x128]
// CHECK: 1001c: {{.*}} ldr x4, [x0, #0x130]
// CHECK: 10020: {{.*}} ldr q5, [x0, #0x140]
// CHECK: py_macho_verified slots={{[0-9]+}}

use nanorust_link::DeltaPatch;
use std::fs;

fn put_u16(buf: &mut [u8], at: usize, val: u16) {
    buf[at..at + 2].copy_from_slice(&val.to_le_bytes());
}

fn put_u32(buf: &mut [u8], at: usize, val: u32) {
    buf[at..at + 4].copy_from_slice(&val.to_le_bytes());
}

fn put_u64(buf: &mut [u8], at: usize, val: u64) {
    buf[at..at + 8].copy_from_slice(&val.to_le_bytes());
}

fn write_name16(dst: &mut [u8], name: &[u8]) {
    dst.fill(0);
    dst[..name.len()].copy_from_slice(name);
}

fn wrap_aarch64_elf(vaddr: u64, text: &[u8]) -> Vec<u8> {
    let shstrtab: &[u8] = b"\0.text\0.shstrtab\0";
    let text_off = 64usize;
    let shstr_off = text_off + text.len();
    let shdr_off = (shstr_off + shstrtab.len() + 7) & !7;
    let total = shdr_off + 3 * 64;
    let mut out = vec![0u8; total];
    out[0..4].copy_from_slice(b"\x7fELF");
    out[4] = 2;
    out[5] = 1;
    out[6] = 1;
    put_u16(&mut out, 16, 1);
    put_u16(&mut out, 18, 183);
    put_u32(&mut out, 20, 1);
    put_u64(&mut out, 40, shdr_off as u64);
    put_u16(&mut out, 52, 64);
    put_u16(&mut out, 58, 64);
    put_u16(&mut out, 60, 3);
    put_u16(&mut out, 62, 2);
    out[text_off..text_off + text.len()].copy_from_slice(text);
    out[shstr_off..shstr_off + shstrtab.len()].copy_from_slice(shstrtab);
    let s1 = shdr_off + 64;
    put_u32(&mut out, s1, 1);
    put_u32(&mut out, s1 + 4, 1);
    put_u64(&mut out, s1 + 8, 6);
    put_u64(&mut out, s1 + 16, vaddr);
    put_u64(&mut out, s1 + 24, text_off as u64);
    put_u64(&mut out, s1 + 32, text.len() as u64);
    put_u64(&mut out, s1 + 48, 4);
    let s2 = shdr_off + 128;
    put_u32(&mut out, s2, 7);
    put_u32(&mut out, s2 + 4, 3);
    put_u64(&mut out, s2 + 24, shstr_off as u64);
    put_u64(&mut out, s2 + 32, shstrtab.len() as u64);
    put_u64(&mut out, s2 + 48, 1);
    out
}

fn build_synthetic_macho_arm64() -> Vec<u8> {
    let page: usize = 0x4000;
    let text_fileoff = 0usize;
    let text_filesize = page;
    let data_fileoff = page;
    let data_filesize = page;
    let linkedit_fileoff = 2 * page;

    let mut strtab = Vec::new();
    strtab.push(0);
    let sym_strx = strtab.len() as u32;
    strtab.extend_from_slice(b"_target_fn\0");
    while strtab.len() % 8 != 0 {
        strtab.push(0);
    }

    let symoff = linkedit_fileoff as u32;
    let nsyms = 1u32;
    let stroff = symoff + 16;
    let strsize = strtab.len() as u32;
    let linkedit_filesize = 16 + strtab.len();

    let mut img = vec![0u8; linkedit_fileoff + linkedit_filesize];

    let text_vmaddr: u64 = 0x1_0000_0000;
    let target_fn_off: usize = 0x2000;
    let target_fn_vmaddr: u64 = text_vmaddr + target_fn_off as u64;
    let data_vmaddr: u64 = text_vmaddr + page as u64;
    let linkedit_vmaddr: u64 = text_vmaddr + (2 * page) as u64;

    let mut cmds = Vec::new();

    let mut pz = vec![0u8; 72];
    put_u32(&mut pz, 0, 0x19);
    put_u32(&mut pz, 4, 72);
    write_name16(&mut pz[8..24], b"__PAGEZERO");
    put_u64(&mut pz, 24, 0);
    put_u64(&mut pz, 32, text_vmaddr);
    cmds.extend_from_slice(&pz);

    let mut tx = vec![0u8; 72 + 80];
    put_u32(&mut tx, 0, 0x19);
    put_u32(&mut tx, 4, (72 + 80) as u32);
    write_name16(&mut tx[8..24], b"__TEXT");
    put_u64(&mut tx, 24, text_vmaddr);
    put_u64(&mut tx, 32, text_filesize as u64);
    put_u64(&mut tx, 40, text_fileoff as u64);
    put_u64(&mut tx, 48, text_filesize as u64);
    put_u32(&mut tx, 56, 5);
    put_u32(&mut tx, 60, 5);
    put_u32(&mut tx, 64, 1);
    write_name16(&mut tx[72..88], b"__text");
    write_name16(&mut tx[88..104], b"__TEXT");
    put_u64(&mut tx, 72 + 32, target_fn_vmaddr);
    put_u64(&mut tx, 72 + 40, (page - target_fn_off) as u64);
    put_u32(&mut tx, 72 + 48, target_fn_off as u32);
    put_u32(&mut tx, 72 + 52, 2);
    put_u32(&mut tx, 72 + 64, 0x8000_0400);
    cmds.extend_from_slice(&tx);

    let mut dt = vec![0u8; 72 + 80];
    put_u32(&mut dt, 0, 0x19);
    put_u32(&mut dt, 4, (72 + 80) as u32);
    write_name16(&mut dt[8..24], b"__DATA");
    put_u64(&mut dt, 24, data_vmaddr);
    put_u64(&mut dt, 32, data_filesize as u64);
    put_u64(&mut dt, 40, data_fileoff as u64);
    put_u64(&mut dt, 48, data_filesize as u64);
    put_u32(&mut dt, 56, 3);
    put_u32(&mut dt, 60, 3);
    put_u32(&mut dt, 64, 1);
    write_name16(&mut dt[72..88], b"__data");
    write_name16(&mut dt[88..104], b"__DATA");
    put_u64(&mut dt, 72 + 32, data_vmaddr);
    put_u64(&mut dt, 72 + 40, data_filesize as u64);
    put_u32(&mut dt, 72 + 48, data_fileoff as u32);
    put_u32(&mut dt, 72 + 52, 3);
    cmds.extend_from_slice(&dt);

    let mut le = vec![0u8; 72];
    put_u32(&mut le, 0, 0x19);
    put_u32(&mut le, 4, 72);
    write_name16(&mut le[8..24], b"__LINKEDIT");
    put_u64(&mut le, 24, linkedit_vmaddr);
    put_u64(&mut le, 32, page as u64);
    put_u64(&mut le, 40, linkedit_fileoff as u64);
    put_u64(&mut le, 48, linkedit_filesize as u64);
    put_u32(&mut le, 56, 1);
    put_u32(&mut le, 60, 1);
    cmds.extend_from_slice(&le);

    let mut st = vec![0u8; 24];
    put_u32(&mut st, 0, 0x02);
    put_u32(&mut st, 4, 24);
    put_u32(&mut st, 8, symoff);
    put_u32(&mut st, 12, nsyms);
    put_u32(&mut st, 16, stroff);
    put_u32(&mut st, 20, strsize);
    cmds.extend_from_slice(&st);

    put_u32(&mut img, 0, 0xfeed_facf);
    put_u32(&mut img, 4, 0x0100_000c);
    put_u32(&mut img, 8, 0);
    put_u32(&mut img, 12, 2);
    put_u32(&mut img, 16, 5);
    put_u32(&mut img, 20, cmds.len() as u32);
    put_u32(&mut img, 24, 0x0020_0085);
    put_u32(&mut img, 28, 0);
    img[32..32 + cmds.len()].copy_from_slice(&cmds);

    put_u32(&mut img, target_fn_off, 0x5280_0020);
    put_u32(&mut img, target_fn_off + 4, 0xd503_201f);
    put_u32(&mut img, target_fn_off + 8, 0xd503_201f);
    put_u32(&mut img, target_fn_off + 12, 0xd65f_03c0);

    put_u32(&mut img, symoff as usize, sym_strx);
    img[symoff as usize + 4] = 0x0f;
    img[symoff as usize + 5] = 1;
    put_u64(&mut img, symoff as usize + 8, target_fn_vmaddr);
    img[stroff as usize..stroff as usize + strtab.len()].copy_from_slice(&strtab);

    DeltaPatch::sign_macho_adhoc(&mut img, "com.nanorust.c38.base").expect("initial sign");
    img
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let digest = DeltaPatch::sha256(b"abc");
    let expected: [u8; 32] = [
        0xba, 0x78, 0x16, 0xbf, 0x8f, 0x01, 0xcf, 0xea, 0x41, 0x41, 0x40, 0xde, 0x5d, 0xae, 0x22, 0x23,
        0xb0, 0x03, 0x61, 0xa3, 0x96, 0x17, 0x7a, 0x9c, 0xb4, 0x10, 0xff, 0x61, 0xf2, 0x00, 0x15, 0xad,
    ];
    println!("sha256_abc_ok={}", digest == expected);

    let (short_buf, short_len) = DeltaPatch::encode_aarch64_trampoline(0x10000, 0x10040).expect("short tramp");
    let (long_buf, long_len) = DeltaPatch::encode_aarch64_trampoline(0x10000, 0x1001_0034).expect("long tramp");
    println!("short_len={short_len} long_len={long_len}");
    fs::write(&args[1], wrap_aarch64_elf(0x10000, &short_buf[..short_len])).unwrap();
    fs::write(&args[2], wrap_aarch64_elf(0x10000, &long_buf[..long_len])).unwrap();

    let mut code = vec![0u8; 36];
    put_u32(&mut code, 0, 0x9400_0000);
    put_u32(&mut code, 4, 0x1400_0000);
    put_u32(&mut code, 8, 0x9000_0000);
    put_u32(&mut code, 12, 0x9100_0000);
    put_u32(&mut code, 16, 0x3940_0001);
    put_u32(&mut code, 20, 0x7940_0002);
    put_u32(&mut code, 24, 0xb940_0003);
    put_u32(&mut code, 28, 0xf940_0004);
    put_u32(&mut code, 32, 0x3dc0_0005);

    let base: u64 = 0x10000;
    let ok = DeltaPatch::patch_aarch64_reloc(283, &mut code, 0, base, base + 0x20, 0).is_some()
        && DeltaPatch::patch_aarch64_reloc(282, &mut code, 4, base + 4, base + 0x104, 0).is_some()
        && DeltaPatch::patch_aarch64_reloc(275, &mut code, 8, base + 8, base + 0x5123, 0).is_some()
        && DeltaPatch::patch_aarch64_reloc(277, &mut code, 12, base + 12, base + 0x5123, 0).is_some()
        && DeltaPatch::patch_aarch64_reloc(278, &mut code, 16, base + 16, base + 0x5123, 0).is_some()
        && DeltaPatch::patch_aarch64_reloc(284, &mut code, 20, base + 20, base + 0x5124, 0).is_some()
        && DeltaPatch::patch_aarch64_reloc(285, &mut code, 24, base + 24, base + 0x5128, 0).is_some()
        && DeltaPatch::patch_aarch64_reloc(286, &mut code, 28, base + 28, base + 0x5130, 0).is_some()
        && DeltaPatch::patch_aarch64_reloc(299, &mut code, 32, base + 32, base + 0x5140, 0).is_some();
    let mut abs_buf = [0u8; 8];
    let abs_ok = DeltaPatch::patch_aarch64_reloc(257, &mut abs_buf, 0, 0x20000, 0x1122_3344_5566_7780, 8).is_some();
    let abs64 = u64::from_le_bytes(abs_buf);
    println!("relocs_ok={} abs64={abs64:#x}", ok && abs_ok);
    fs::write(&args[3], wrap_aarch64_elf(0x10000, &code)).unwrap();

    let base_macho = build_synthetic_macho_arm64();
    DeltaPatch::verify_macho_adhoc(&base_macho).expect("base macho adhoc verify");
    let mut patch_text = [0u8; 8];
    put_u32(&mut patch_text, 0, 0x5280_0540);
    put_u32(&mut patch_text, 4, 0xd65f_03c0);
    let patch_data = 0xcafe_babe_dead_beefu64.to_le_bytes();
    let spliced = DeltaPatch::splice_macho_arm64(&base_macho, "target_fn", &patch_text, &patch_data, "com.nanorust.c38.spliced")
        .expect("splice macho arm64");
    let slots = DeltaPatch::verify_macho_adhoc(&spliced).expect("spliced verify");
    let mut tampered = spliced.clone();
    tampered[0x2000] ^= 0xff;
    let tamper_rejected = DeltaPatch::verify_macho_adhoc(&tampered).is_err();
    println!("macho_splice_verified slots={slots} tamper_rejected={tamper_rejected}");
    fs::write(&args[4], &spliced).unwrap();
}
