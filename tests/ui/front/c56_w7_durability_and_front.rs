// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src"
// RUN: printf '[package]\nname="c56_w7_durability_and_front"\nversion="0.1.0"\nedition="2021"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/good.rs" && cp "%t.dir/good.rs" "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: sed 's/text.len()/text/' "%t.dir/good.rs" > "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && not env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1 2>&1 | %FileCheck "%s"
// CHECK: mismatched types

use core::fmt;

pub fn collect_into(value: &dyn fmt::Display) -> Result<String, fmt::Error> {
    use fmt::Write;
    struct Adapter {
        output: String,
    }
    impl Write for Adapter {
        fn write_str(&mut self, s: &str) -> fmt::Result {
            self.output.push_str(s);
            Ok(())
        }
    }
    let mut adapter = Adapter { output: String::new() };
    write!(adapter, "{value}")?;
    Ok(adapter.output)
}

pub struct Source {
    items: Vec<String>,
}

impl Source {
    pub async fn read_item(&self, key: &str) -> Option<String> {
        self.items.iter().find(|s| s.starts_with(key)).cloned()
    }

    pub async fn process_all(&self) -> Vec<usize> {
        let keys = self.list_keys().await;
        let mut results = Vec::new();
        for key in keys {
            let Some(text) = self.read_item(&key).await else {
                continue;
            };
            results.push(text.len());
        }
        results
    }

    async fn list_keys(&self) -> Vec<String> {
        self.items.iter().map(|s| s.split('=').next().unwrap().to_string()).collect()
    }
}
