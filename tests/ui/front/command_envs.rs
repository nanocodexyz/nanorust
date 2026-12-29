// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src"
// RUN: printf '[package]\nname="command_envs"\nversion="0.1.0"\nedition="2021"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/good.rs" && cp "%t.dir/good.rs" "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: sed 's/(String, String)/(String, u8)/' "%t.dir/good.rs" > "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && not env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1 2>&1 | %FileCheck "%s"
// CHECK: Command::envs

use std::process::Command;

pub fn configure<'a>(cmd: &'a mut Command, vars: [(&str, &str); 2]) -> &'a mut Command {
    cmd.envs(vars)
}

pub fn owned(cmd: &mut Command, vars: [(String, String); 3]) {
    cmd.envs(vars);
}

pub fn empty(cmd: &mut Command, vars: [(&str, &str); 0]) {
    cmd.envs(vars);
}
