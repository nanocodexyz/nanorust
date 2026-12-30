// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src" "%t.dir/empty"
// RUN: printf '[package]\nname="c56_w11_workspace_fs_schema_tls"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH="%t.dir/empty" NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: "%t.dir/target/debug/c56_w11_workspace_fs_schema_tls" | FileCheck "%s"
// CHECK: const_bool_array_ok
// CHECK: err_question_ok
// CHECK: nested_err_question_ok
use std::error::Error;

const TABLE_SIZE: usize = 128;

#[derive(Clone, Copy)]
struct Table {
    ascii: [bool; TABLE_SIZE],
    flag: bool,
}

impl Table {
    const fn new(bytes: &[u8]) -> Self {
        let mut ascii = [false; TABLE_SIZE];
        let mut index = 0;
        while index < bytes.len() {
            ascii[bytes[index] as usize] = true;
            index += 1;
        }
        Self { ascii, flag: false }
    }

    const fn or(mut self, other: &Self) -> Self {
        let mut index = 0;
        while index < TABLE_SIZE {
            self.ascii[index] |= other.ascii[index];
            index += 1;
        }
        self.flag |= other.flag;
        self
    }

    const fn set_flag(mut self) -> Self {
        self.flag = true;
        self
    }

    const fn allows(&self, byte: u8) -> bool {
        (byte as usize) < TABLE_SIZE && self.ascii[byte as usize]
    }
}

const ALPHA: Table = Table::new(b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz");
const DIGIT: Table = Table::new(b"0123456789");
const HEXDIG: Table = DIGIT.or(&Table::new(b"ABCDEFabcdef")).set_flag();

fn check_hex(s: &str) -> bool {
    s.bytes().all(|b| HEXDIG.allows(b))
}

fn check_date(s: &str) -> Result<(), Box<dyn Error>> {
    if s.len() != 10 {
        Err("must be 10 characters long")?;
    }
    let idx4 = s.as_bytes().get(4).copied();
    let idx7 = s.as_bytes().get(7).copied();
    if idx4 != Some(b'-') || idx7 != Some(b'-') {
        Err("missing hyphen in correct place")?;
    }
    Ok(())
}

fn check_time(s: &str) -> Result<(), Box<dyn Error>> {
    if s.len() < 8 {
        Err("time too short")?;
    }
    let colon1 = s.as_bytes().get(2).copied();
    let colon2 = s.as_bytes().get(5).copied();
    if colon1 != Some(b':') || colon2 != Some(b':') {
        Err("missing colon")?;
    }
    Ok(())
}

fn number<T: std::str::FromStr>(s: &str) -> Result<T, Box<dyn Error>>
where
    T::Err: Error + 'static,
{
    Ok(s.parse::<T>()?)
}

fn parse_row(fields: &[&str]) -> Result<Option<(String, u64)>, Box<dyn Error>> {
    let Some(&name) = fields.first() else {
        return Ok(None);
    };
    let val: u64 = number(fields.get(1).unwrap_or(&"0"))?;
    let extra: Option<u64> = if fields.len() > 2 {
        Some(number(fields[2])?)
    } else {
        None
    };
    let total = val + extra.unwrap_or(0);
    Ok(Some((name.to_owned(), total)))
}

fn main() {
    assert!(check_hex("1a2B3c"));
    assert!(!check_hex("xyz"));
    assert!(HEXDIG.flag);
    assert!(ALPHA.allows(b'Z'));
    assert!(!ALPHA.allows(b'0'));
    println!("const_bool_array_ok");

    assert!(check_date("2024-01-15").is_ok());
    assert!(check_date("short").is_err());
    assert!(check_date("2024x01x15").is_err());
    assert!(check_time("12:30:00").is_ok());
    assert!(check_time("short").is_err());
    println!("err_question_ok");

    let fields = vec!["item", "10", "5"];
    let result = parse_row(&fields).unwrap();
    assert_eq!(result, Some(("item".to_owned(), 15)));
    let empty: Vec<&str> = vec![];
    assert_eq!(parse_row(&empty).unwrap(), None);
    println!("nested_err_question_ok");
}
