use crate::sha256::Digest;
use std::path::{Path, PathBuf};

pub const LAYOUT_VERSION: &str = "1";

#[derive(Clone, Debug)]
pub struct Layout {
    pub root: PathBuf,
}

const HEX_LOWER: &[u8; 16] = b"0123456789abcdef";

fn write_hex64(digest: &Digest, out: &mut [u8; 64]) {
    for (i, &b) in digest.0.iter().enumerate() {
        out[i * 2] = HEX_LOWER[(b >> 4) as usize];
        out[i * 2 + 1] = HEX_LOWER[(b & 0x0f) as usize];
    }
}

fn push_u64_hex(mut v: u64, out: &mut Vec<u8>) {
    let mut tmp = [0u8; 16];
    let mut n = 0usize;
    loop {
        tmp[n] = HEX_LOWER[(v & 0x0f) as usize];
        n += 1;
        v >>= 4;
        if v == 0 {
            break;
        }
    }
    while n > 0 {
        n -= 1;
        out.push(tmp[n]);
    }
}

fn fanned_root(root: &Path, sub: &str, digest: &Digest) -> PathBuf {
    use std::ffi::OsString;
    use std::os::unix::ffi::{OsStrExt, OsStringExt};
    let root_bytes = root.as_os_str().as_bytes();
    let sep = usize::from(!root_bytes.ends_with(b"/"));
    let mut buf = Vec::with_capacity(root_bytes.len() + sep + sub.len() + 68);
    buf.extend_from_slice(root_bytes);
    if sep == 1 {
        buf.push(b'/');
    }
    buf.extend_from_slice(sub.as_bytes());
    buf.push(b'/');
    let mut hex = [0u8; 64];
    write_hex64(digest, &mut hex);
    buf.extend_from_slice(&hex[..2]);
    buf.push(b'/');
    buf.extend_from_slice(&hex);
    PathBuf::from(OsString::from_vec(buf))
}

fn stat_under(root: &Path, sub: &str, device: u64, inode: u64) -> PathBuf {
    use std::ffi::OsString;
    use std::os::unix::ffi::{OsStrExt, OsStringExt};
    let root_bytes = root.as_os_str().as_bytes();
    let sep = usize::from(!root_bytes.ends_with(b"/"));
    let mut buf = Vec::with_capacity(root_bytes.len() + sep + sub.len() + 40);
    buf.extend_from_slice(root_bytes);
    if sep == 1 {
        buf.push(b'/');
    }
    buf.extend_from_slice(sub.as_bytes());
    buf.push(b'/');
    let low = (inode & 0xff) as usize;
    buf.push(HEX_LOWER[low >> 4]);
    buf.push(HEX_LOWER[low & 0x0f]);
    buf.push(b'/');
    push_u64_hex(device, &mut buf);
    buf.push(b'-');
    push_u64_hex(inode, &mut buf);
    PathBuf::from(OsString::from_vec(buf))
}

impl Layout {
    pub fn new(root: &Path) -> Layout {
        Layout { root: root.to_path_buf() }
    }

    pub fn version_file(&self) -> PathBuf {
        self.root.join("version")
    }

    pub fn blobs(&self) -> PathBuf {
        self.root.join("blobs")
    }

    pub fn blob(&self, digest: &Digest) -> PathBuf {
        fanned_root(&self.root, "blobs", digest)
    }

    pub fn actions(&self) -> PathBuf {
        self.root.join("actions")
    }

    pub fn action(&self, key: &Digest) -> PathBuf {
        fanned_root(&self.root, "actions", key)
    }

    pub fn manifests(&self) -> PathBuf {
        self.root.join("manifests")
    }

    pub fn manifest_dir(&self, pre_key: &Digest) -> PathBuf {
        fanned_root(&self.root, "manifests", pre_key)
    }

    pub fn manifest(&self, pre_key: &Digest, manifest: &Digest) -> PathBuf {
        use std::ffi::OsString;
        use std::os::unix::ffi::{OsStrExt, OsStringExt};
        let root_bytes = self.root.as_os_str().as_bytes();
        let sep = usize::from(!root_bytes.ends_with(b"/"));
        let mut buf = Vec::with_capacity(root_bytes.len() + sep + 9 + 68 + 65);
        buf.extend_from_slice(root_bytes);
        if sep == 1 {
            buf.push(b'/');
        }
        buf.extend_from_slice(b"manifests/");
        let mut hex = [0u8; 64];
        write_hex64(pre_key, &mut hex);
        buf.extend_from_slice(&hex[..2]);
        buf.push(b'/');
        buf.extend_from_slice(&hex);
        buf.push(b'/');
        write_hex64(manifest, &mut hex);
        buf.extend_from_slice(&hex);
        PathBuf::from(OsString::from_vec(buf))
    }

    pub fn identities(&self) -> PathBuf {
        self.root.join("identities")
    }

    pub fn identity(&self, digest: &Digest) -> PathBuf {
        fanned_root(&self.root, "identities", digest)
    }

    pub fn programs(&self) -> PathBuf {
        self.root.join("programs")
    }

    pub fn program(&self, action_key: &Digest) -> PathBuf {
        fanned_root(&self.root, "programs", action_key)
    }

    pub fn fallbacks(&self) -> PathBuf {
        self.root.join("fallbacks")
    }

    pub fn fallback(&self, key: &Digest) -> PathBuf {
        fanned_root(&self.root, "fallbacks", key)
    }

    pub fn stats(&self) -> PathBuf {
        self.root.join("stat")
    }

    pub fn stat(&self, device: u64, inode: u64) -> PathBuf {
        stat_under(&self.root, "stat", device, inode)
    }

    pub fn stat_relocated(&self, device: u64, inode: u64) -> PathBuf {
        stat_under(&self.root, "stat-rel", device, inode)
    }

    pub fn links(&self) -> PathBuf {
        self.root.join("links")
    }

    pub fn offsets(&self, digest: &Digest) -> PathBuf {
        fanned_root(&self.root, "offsets", digest)
    }

    pub fn bundles(&self) -> PathBuf {
        self.root.join("bundles")
    }

    pub fn bundle(&self, key: &Digest) -> PathBuf {
        fanned_root(&self.root, "bundles", key)
    }

    pub fn stat_table(&self) -> PathBuf {
        self.root.join("stat-v2.bin")
    }

    pub fn stat_rel_table(&self) -> PathBuf {
        self.root.join("stat-rel-v2.bin")
    }

    pub fn worktree_clean_table(&self) -> PathBuf {
        self.root.join("worktrees").join("clean-v3.bin")
    }

    pub fn tmp(&self) -> PathBuf {
        self.root.join("tmp")
    }

    pub fn events(&self) -> PathBuf {
        self.root.join("events.log")
    }
}

pub fn relocation_parent(target: &Path, relative: &Path, is_dir: impl Fn(&Path) -> bool) -> PathBuf {
    if nanorust_sim_core::armed(nanorust_sim_core::Canary::WorktreeStagesAtRoot) {
        return target.to_path_buf();
    }
    let mut parent = target.join(relative);
    while parent.pop() {
        if parent == target || is_dir(&parent) {
            return parent;
        }
    }
    target.to_path_buf()
}
