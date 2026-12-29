# nanorust

Pure-native Rust compiler driver with zero `rustc`, zero `cargo`, and zero LLVM dependencies.

## Commands

- `nanorust build [args]` — compile and link workspace targets natively
- `nanorust check [args]` — type-check and compile workspace crates natively
- `nanorust run [args]` — compile, link, and run a workspace binary natively
- `nanorust test [args]` — compile and run workspace tests natively
- `nanorust bootstrap [--verify] [--jobs N]` — self-host workspace and verify `T=1 == T=N` SHA-256 fixed point
- `nanorust doctor` — check native tools and content-addressed store
- `nanorust setup` — install `nanorust` and sibling native tools into `~/.nanorust/bin`
- `nanorust store <stats|gc|verify|serve|push|warm>` — manage and serve the content-addressed store

## Store leases

Only a claim can create a build lease in the store server. A renewal returns `lost` (410) unless the same holder still has a live lease.
