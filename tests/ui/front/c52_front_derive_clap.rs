// RUN: rm -rf "%t" && mkdir -p "%t/seed/src" "%t/app/src" "%t/home"
// RUN: printf '[package]\nname = "seed_c52_front_derive_clap_bin"\nversion = "0.1.0"\nedition = "2024"\n' > "%t/seed/Cargo.toml"
// RUN: printf 'fn main() { println!("seed"); }\n' > "%t/seed/src/main.rs"
// RUN: sh -c 'set -eu; bd=$(dirname "$1"); env NANORUST_HOME="$2/home" NANORUST_BACKEND="$bd/librustc_codegen_nanorust.so" NANORUST_BACKEND_BY_PATH=1 NANORUST_COLD_FRONT=0 CARGO_TARGET_DIR="$2/seed/target" NANORUST_STORE="$2/seed/store" "$1" build --manifest-path "$2/seed/Cargo.toml"' _ "%nanorust" "%t"
// RUN: printf '[package]\nname = "c52_front_derive_clap_bin"\nversion = "0.1.0"\nedition = "2024"\n' > "%t/app/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t/app/src/main.rs"
// RUN: sh -c 'set -eu; bd=$(dirname "$1"); env NANORUST_HOME="$2/home" NANORUST_BACKEND="$bd/librustc_codegen_nanorust.so" NANORUST_BACKEND_BY_PATH=1 NANORUST_COLD_FRONT=1 NANORUST_NO_RUSTC=1 NANORUST_MAX_THREADS=1 CARGO_TARGET_DIR="$2/btarget" NANORUST_STORE="$2/bstore" "$1" build --manifest-path "$2/app/Cargo.toml"' _ "%nanorust" "%t"
// RUN: "%t/btarget/debug/c52_front_derive_clap_bin" | FileCheck "%s"
// CHECK: c52-derive-clap-ok

pub mod clap {
    use std::collections::BTreeMap;

    pub mod error {
        #[derive(Debug, PartialEq, Eq)]
        pub enum ErrorKind {
            MissingRequiredArgument,
            MissingSubcommand,
            InvalidSubcommand,
            InvalidValue,
        }
    }

    #[derive(Debug, PartialEq, Eq)]
    pub struct Error {
        pub kind: error::ErrorKind,
        pub msg: String,
    }

    impl Error {
        pub fn raw(kind: error::ErrorKind, msg: &str) -> Self {
            Self { kind, msg: msg.to_string() }
        }
    }

    pub trait DecodeArg: Sized {
        fn decode_arg(s: &str) -> Option<Self>;
    }

    impl DecodeArg for String {
        fn decode_arg(s: &str) -> Option<Self> { Some(s.to_string()) }
    }

    impl DecodeArg for u16 {
        fn decode_arg(s: &str) -> Option<Self> { s.parse::<u16>().ok() }
    }

    pub mod builder {
        #[derive(Clone)]
        pub struct PossibleValue {
            pub name: String,
            pub aliases: Vec<String>,
        }

        impl PossibleValue {
            pub fn new(name: &str) -> Self {
                Self { name: name.to_string(), aliases: Vec::new() }
            }
            pub fn alias(mut self, a: &str) -> Self {
                self.aliases.push(a.to_string());
                self
            }
            pub fn matches(&self, input: &str, ignore_case: bool) -> bool {
                let eq = |a: &str, b: &str| if ignore_case { a.eq_ignore_ascii_case(b) } else { a == b };
                eq(&self.name, input) || self.aliases.iter().any(|al| eq(al, input))
            }
        }

        pub struct ValueParser {
            pub validate: fn(&str) -> bool,
        }

        impl ValueParser {
            pub fn new<T, E>(_f: fn(&str) -> Result<T, E>) -> Self {
                Self { validate: |_| true }
            }
        }

        pub struct EnumValueParser<E>(core::marker::PhantomData<E>);

        impl<E: super::ValueEnum> EnumValueParser<E> {
            pub fn new() -> ValueParser {
                ValueParser { validate: |s| E::from_str(s, false).is_ok() }
            }
        }
    }

    #[derive(Clone, Copy, PartialEq, Eq)]
    pub enum ArgAction {
        Set,
        SetTrue,
        Append,
    }

    pub struct Arg {
        pub id: String,
        pub long: Option<String>,
        pub short: Option<char>,
        pub default_value: Option<String>,
        pub required: bool,
        pub action: ArgAction,
        pub parser: Option<builder::ValueParser>,
    }

    impl Arg {
        pub fn new(id: &str) -> Self {
            Self {
                id: id.to_string(),
                long: None,
                short: None,
                default_value: None,
                required: false,
                action: ArgAction::Set,
                parser: None,
            }
        }
        pub fn long(mut self, s: &str) -> Self { self.long = Some(s.to_string()); self }
        pub fn short(mut self, c: char) -> Self { self.short = Some(c); self }
        pub fn help(self, _h: &str) -> Self { self }
        pub fn default_value(mut self, v: &str) -> Self { self.default_value = Some(v.to_string()); self }
        pub fn required(mut self, r: bool) -> Self { self.required = r; self }
        pub fn action(mut self, a: ArgAction) -> Self { self.action = a; self }
        pub fn value_parser(mut self, p: builder::ValueParser) -> Self { self.parser = Some(p); self }
    }

    pub struct ArgMatches {
        flags: BTreeMap<String, bool>,
        singles: BTreeMap<String, String>,
        manys: BTreeMap<String, Vec<String>>,
        sub: Option<(String, Box<ArgMatches>)>,
    }

    impl ArgMatches {
        pub fn get_flag(&self, id: &str) -> bool {
            self.flags.get(id).copied().unwrap_or(false)
        }
        pub fn get_one<T: DecodeArg + 'static>(&self, id: &str) -> Option<&'static T> {
            self.singles
                .get(id)
                .and_then(|s| T::decode_arg(s))
                .map(|v| &*Box::leak(Box::new(v)))
        }
        pub fn get_many<T: DecodeArg + 'static>(&self, id: &str) -> Option<std::vec::IntoIter<&'static T>> {
            self.manys.get(id).map(|v| {
                let mut out: Vec<&'static T> = Vec::new();
                for s in v {
                    if let Some(val) = T::decode_arg(s) {
                        out.push(&*Box::leak(Box::new(val)));
                    }
                }
                out.into_iter()
            })
        }
        pub fn subcommand(&self) -> Option<(&str, &ArgMatches)> {
            self.sub.as_ref().map(|(n, m)| (n.as_str(), m.as_ref()))
        }
    }

    pub struct Command {
        pub name: String,
        pub args: Vec<Arg>,
        pub subcommands: Vec<Command>,
        pub sub_required: bool,
    }

    impl Command {
        pub fn new(name: &str) -> Self {
            Self { name: name.to_string(), args: Vec::new(), subcommands: Vec::new(), sub_required: false }
        }
        pub fn about(self, _a: &str) -> Self { self }
        pub fn version(self, _v: &str) -> Self { self }
        pub fn arg(mut self, a: Arg) -> Self { self.args.push(a); self }
        pub fn subcommand(mut self, c: Command) -> Self { self.subcommands.push(c); self }
        pub fn subcommand_required(mut self, r: bool) -> Self { self.sub_required = r; self }

        pub fn try_get_matches_from(&self, tokens: &[&str]) -> Result<ArgMatches, Error> {
            let mut flags: BTreeMap<String, bool> = BTreeMap::new();
            let mut singles: BTreeMap<String, String> = BTreeMap::new();
            let mut manys: BTreeMap<String, Vec<String>> = BTreeMap::new();
            let mut sub: Option<(String, Box<ArgMatches>)> = None;
            let mut pos_idx = 0usize;
            let mut i = 1usize;
            while i < tokens.len() {
                let tok = tokens[i];
                if let Some(long_name) = tok.strip_prefix("--") {
                    if let Some(arg) = self.args.iter().find(|a| a.long.as_deref() == Some(long_name)) {
                        if arg.action == ArgAction::SetTrue {
                            flags.insert(arg.id.clone(), true);
                            i += 1;
                            continue;
                        }
                        if i + 1 >= tokens.len() {
                            return Err(Error::raw(error::ErrorKind::InvalidValue, "missing value"));
                        }
                        let val_str = tokens[i + 1];
                        validate_val(arg, val_str)?;
                        if arg.action == ArgAction::Append {
                            manys.entry(arg.id.clone()).or_default().push(val_str.to_string());
                        } else {
                            singles.insert(arg.id.clone(), val_str.to_string());
                        }
                        i += 2;
                        continue;
                    }
                } else if tok.starts_with('-') && tok.len() == 2 {
                    let ch = tok.chars().nth(1).unwrap();
                    if let Some(arg) = self.args.iter().find(|a| a.short == Some(ch)) {
                        if arg.action == ArgAction::SetTrue {
                            flags.insert(arg.id.clone(), true);
                            i += 1;
                            continue;
                        }
                        if i + 1 >= tokens.len() {
                            return Err(Error::raw(error::ErrorKind::InvalidValue, "missing value"));
                        }
                        let val_str = tokens[i + 1];
                        validate_val(arg, val_str)?;
                        if arg.action == ArgAction::Append {
                            manys.entry(arg.id.clone()).or_default().push(val_str.to_string());
                        } else {
                            singles.insert(arg.id.clone(), val_str.to_string());
                        }
                        i += 2;
                        continue;
                    }
                } else if let Some(sc) = self.subcommands.iter().find(|c| c.name == tok) {
                    let sm = sc.try_get_matches_from(&tokens[i..])?;
                    sub = Some((sc.name.clone(), Box::new(sm)));
                    break;
                } else {
                    let positionals: Vec<&Arg> = self.args.iter().filter(|a| a.long.is_none() && a.short.is_none()).collect();
                    if let Some(arg) = positionals.get(pos_idx) {
                        validate_val(arg, tok)?;
                        if arg.action == ArgAction::Append {
                            manys.entry(arg.id.clone()).or_default().push(tok.to_string());
                        } else {
                            singles.insert(arg.id.clone(), tok.to_string());
                            pos_idx += 1;
                        }
                    }
                }
                i += 1;
            }
            for arg in &self.args {
                if !singles.contains_key(&arg.id)
                    && let Some(dv) = &arg.default_value
                {
                    validate_val(arg, dv)?;
                    singles.insert(arg.id.clone(), dv.clone());
                }
            }
            Ok(ArgMatches { flags, singles, manys, sub })
        }
    }

    fn validate_val(arg: &Arg, s: &str) -> Result<(), Error> {
        if let Some(p) = &arg.parser
            && !(p.validate)(s)
        {
            return Err(Error::raw(error::ErrorKind::InvalidValue, "bad value"));
        }
        Ok(())
    }

    pub trait ValueEnum: Sized + Clone {
        fn value_variants<'a>() -> &'a [Self];
        fn to_possible_value(&self) -> Option<builder::PossibleValue>;
        fn from_str(input: &str, ignore_case: bool) -> Result<Self, String> {
            for v in Self::value_variants() {
                if let Some(pv) = v.to_possible_value()
                    && pv.matches(input, ignore_case)
                {
                    return Ok(v.clone());
                }
            }
            Err(String::from("invalid variant"))
        }
    }

    pub trait CommandFactory: Sized {
        fn command() -> Command;
        fn command_for_update() -> Command;
    }

    pub trait FromArgMatches: Sized {
        fn from_arg_matches(matches: &ArgMatches) -> Result<Self, Error>;
        fn update_from_arg_matches(&mut self, matches: &ArgMatches) -> Result<(), Error>;
    }

    pub trait Args: FromArgMatches + Sized {
        fn augment_args(cmd: Command) -> Command;
        fn augment_args_for_update(cmd: Command) -> Command;
    }

    pub trait Subcommand: FromArgMatches + Sized {
        fn augment_subcommands(cmd: Command) -> Command;
        fn augment_subcommands_for_update(cmd: Command) -> Command;
        fn has_subcommand(name: &str) -> bool;
    }

    pub trait Parser: FromArgMatches + CommandFactory + Sized {
        fn try_parse_from(tokens: &[&str]) -> Result<Self, Error> {
            let matches = Self::command().try_get_matches_from(tokens)?;
            Self::from_arg_matches(&matches)
        }
    }


}

use clap::{Parser, Subcommand, ValueEnum};

#[derive(Debug, Clone, PartialEq, Eq, clap::ValueEnum)]
enum Mode {
    FastSync,
    #[value(name = "full", alias = "archive")]
    FullNode,
}

impl clap::DecodeArg for Mode {
    fn decode_arg(s: &str) -> Option<Self> {
        <Self as ValueEnum>::from_str(s, false).ok()
    }
}

#[derive(Debug, PartialEq, Eq, clap::Args)]
struct NetArgs {
    #[arg(long, short = 'p', default_value_t = 30303u16)]
    port: u16,
    #[arg(long, value_enum, default_value = "fast-sync")]
    mode: Mode,
}

#[derive(Debug, PartialEq, Eq, clap::Subcommand)]
enum Cmd {
    Status,
    Start(NetArgs),
    Import {
        #[arg(long)]
        path: String,
        #[arg(long)]
        tag: Vec<String>,
    },
}

#[derive(Debug, PartialEq, Eq, clap::Parser)]
#[command(name = "tempo-node", version = "1.0")]
struct Cli {
    #[arg(short, long)]
    verbose: bool,
    #[arg(long)]
    datadir: Option<String>,
    #[command(subcommand)]
    cmd: Cmd,
}

fn main() {
    assert_eq!(Mode::value_variants().len(), 2);
    assert_eq!(Mode::from_str("archive", false), Ok(Mode::FullNode));
    assert!(Cmd::has_subcommand("status"));
    assert!(Cmd::has_subcommand("start"));
    assert!(Cmd::has_subcommand("import"));

    let c1 = Cli::try_parse_from(&["tempo-node", "-v", "start", "-p", "8545", "--mode", "full"]).unwrap();
    assert!(c1.verbose);
    assert_eq!(c1.datadir, None);
    assert_eq!(c1.cmd, Cmd::Start(NetArgs { port: 8545, mode: Mode::FullNode }));

    let c2 = Cli::try_parse_from(&["tempo-node", "--datadir", "/data", "start"]).unwrap();
    assert!(!c2.verbose);
    assert_eq!(c2.datadir, Some(String::from("/data")));
    assert_eq!(c2.cmd, Cmd::Start(NetArgs { port: 30303, mode: Mode::FastSync }));

    let c3 = Cli::try_parse_from(&["tempo-node", "import", "--path", "a.rlp", "--tag", "x", "--tag", "y"]).unwrap();
    assert_eq!(c3.cmd, Cmd::Import { path: String::from("a.rlp"), tag: vec![String::from("x"), String::from("y")] });

    let c4 = Cli::try_parse_from(&["tempo-node", "status"]).unwrap();
    assert_eq!(c4.cmd, Cmd::Status);

    println!("c52-derive-clap-ok");
}
