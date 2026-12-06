use crate::sha256::Digest;
use std::path::{Path, PathBuf};

pub const LAYOUT_VERSION: &str = "1";

#[derive(Clone, Debug)]
pub struct Layout {
    pub root: PathBuf,
}

fn fanned(base: PathBuf, digest: &Digest) -> PathBuf {
    let hex = digest.hex();
    base.join(&hex[..2]).join(hex)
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
        fanned(self.blobs(), digest)
    }

    pub fn actions(&self) -> PathBuf {
        self.root.join("actions")
    }

    pub fn action(&self, key: &Digest) -> PathBuf {
        fanned(self.actions(), key)
    }

    pub fn manifests(&self) -> PathBuf {
        self.root.join("manifests")
    }

    pub fn manifest_dir(&self, pre_key: &Digest) -> PathBuf {
        fanned(self.manifests(), pre_key)
    }

    pub fn manifest(&self, pre_key: &Digest, manifest: &Digest) -> PathBuf {
        self.manifest_dir(pre_key).join(manifest.hex())
    }

    pub fn identities(&self) -> PathBuf {
        self.root.join("identities")
    }

    pub fn identity(&self, digest: &Digest) -> PathBuf {
        fanned(self.identities(), digest)
    }

    pub fn programs(&self) -> PathBuf {
        self.root.join("programs")
    }

    pub fn program(&self, action_key: &Digest) -> PathBuf {
        fanned(self.programs(), action_key)
    }

    pub fn fallbacks(&self) -> PathBuf {
        self.root.join("fallbacks")
    }

    pub fn fallback(&self, key: &Digest) -> PathBuf {
        fanned(self.fallbacks(), key)
    }

    pub fn stats(&self) -> PathBuf {
        self.root.join("stat")
    }

    pub fn stat(&self, device: u64, inode: u64) -> PathBuf {
        self.stats()
            .join(format!("{:02x}", inode & 0xff))
            .join(format!("{device:x}-{inode:x}"))
    }

    pub fn stat_relocated(&self, device: u64, inode: u64) -> PathBuf {
        self.root
            .join("stat-rel")
            .join(format!("{:02x}", inode & 0xff))
            .join(format!("{device:x}-{inode:x}"))
    }

    pub fn links(&self) -> PathBuf {
        self.root.join("links")
    }

    pub fn offsets(&self, digest: &Digest) -> PathBuf {
        fanned(self.root.join("offsets"), digest)
    }

    pub fn tmp(&self) -> PathBuf {
        self.root.join("tmp")
    }

    pub fn events(&self) -> PathBuf {
        self.root.join("events.log")
    }
}
