use crate::{Files, LinkError};

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Machine {
    X86_64,
    Aarch64,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Icf {
    None,
    Safe,
    All,
}

#[derive(Clone, Debug)]
pub enum InputKind {
    Path(String),
    Library(String),
}

#[derive(Clone, Debug)]
pub struct Input {
    pub kind: InputKind,
    pub as_needed: bool,
    pub static_only: bool,
    pub whole_archive: bool,
}

#[derive(Clone, Debug)]
pub struct Options {
    pub output: String,
    pub inputs: Vec<Input>,
    pub search: Vec<String>,
    pub machine: Option<Machine>,
    pub pie: bool,
    pub shared: bool,
    pub symbolic: bool,
    pub no_undefined: bool,
    pub version_script: Option<String>,
    pub soname: Option<String>,
    pub dynamic_linker: Option<String>,
    pub entry: String,
    pub gc_sections: bool,
    pub eh_frame_hdr: bool,
    pub build_id: bool,
    pub bind_now: bool,
    pub relro: bool,
    pub execstack: bool,
    pub strip_all: bool,
    pub strip_debug: bool,
    pub discard_locals: bool,
    pub discard_all: bool,
    pub icf: Icf,
    pub icf_explicit: bool,
    pub optimize: u32,
    pub export_dynamic: bool,
    pub export_dynamic_symbols: Vec<String>,
    pub undefined: Vec<String>,
    pub runpath: Vec<String>,
    pub print_version: bool,
    pub threads: Option<usize>,
}

#[derive(Clone, Copy)]
struct Mode {
    as_needed: bool,
    static_only: bool,
    whole_archive: bool,
}

impl Mode {
    fn input(self, kind: InputKind) -> Input {
        Input {
            kind,
            as_needed: self.as_needed,
            static_only: self.static_only,
            whole_archive: self.whole_archive,
        }
    }
}

const RESPONSE_DEPTH_MAX: u32 = 8;
const STATE_STACK_MAX: usize = 64;

pub fn parse(arguments: &[String], files: &dyn Files) -> Result<Options, LinkError> {
    let mut expanded = Vec::with_capacity(arguments.len());
    expand(arguments, files, 0, &mut expanded)?;
    let mut options = Options {
        output: "a.out".to_string(),
        inputs: Vec::new(),
        search: Vec::new(),
        machine: None,
        pie: false,
        shared: false,
        symbolic: false,
        no_undefined: false,
        version_script: None,
        soname: None,
        dynamic_linker: None,
        entry: "_start".to_string(),
        gc_sections: false,
        eh_frame_hdr: false,
        build_id: false,
        bind_now: false,
        relro: false,
        execstack: false,
        strip_all: false,
        strip_debug: false,
        discard_locals: false,
        discard_all: false,
        icf: Icf::None,
        icf_explicit: false,
        optimize: 0,
        export_dynamic: false,
        export_dynamic_symbols: Vec::new(),
        undefined: Vec::new(),
        runpath: Vec::new(),
        print_version: false,
        threads: None,
    };
    let mut icf_explicit = false;
    let mut mode = Mode {
        as_needed: false,
        static_only: false,
        whole_archive: false,
    };
    let mut stack: Vec<Mode> = Vec::new();
    let mut index = 0;
    while index < expanded.len() {
        let argument = expanded[index].clone();
        index += 1;
        if !argument.starts_with('-') || argument == "-" {
            options.inputs.push(mode.input(InputKind::Path(argument)));
            continue;
        }
        let flag = if argument.starts_with("--") {
            &argument[1..]
        } else {
            argument.as_str()
        };
        let (name, inline) = match flag.split_once('=') {
            Some((name, value)) => (name, Some(value.to_string())),
            None => (flag, None),
        };
        let mut take = |inline: Option<String>| -> Result<String, LinkError> {
            if let Some(value) = inline {
                return Ok(value);
            }
            let value = expanded
                .get(index)
                .cloned()
                .ok_or_else(|| LinkError::Usage(format!("{argument} needs a value")))?;
            index += 1;
            Ok(value)
        };
        match name {
            "-o" | "-output" => options.output = take(inline)?,
            "-L" | "-library-path" => options.search.push(take(inline)?),
            "-l" | "-library" => {
                let library = take(inline)?;
                options.inputs.push(mode.input(InputKind::Library(library)));
            }
            "-m" => options.machine = Some(emulation(&take(inline)?)?),
            "-z" => zflag(&take(inline)?, &mut options)?,
            "-e" | "-entry" => options.entry = take(inline)?,
            "-u" | "-undefined" => options.undefined.push(take(inline)?),
            "-dynamic-linker" | "-I" => options.dynamic_linker = Some(take(inline)?),
            "-rpath" | "-R" => options.runpath.push(take(inline)?),
            "-threads" => {
                let value = take(inline)?;
                let parsed = value
                    .parse::<usize>()
                    .map_err(|_| LinkError::Usage(format!("invalid --threads value {value}")))?;
                options.threads = Some(parsed.max(1));
            }
            "-icf" => {
                let value = take(inline)?;
                options.icf = match value.as_str() {
                    "none" => Icf::None,
                    "safe" => Icf::Safe,
                    "all" => Icf::All,
                    _ => return Err(LinkError::Usage(format!("invalid --icf value {value}"))),
                };
                icf_explicit = true;
            }
            "-rpath-link"
            | "-hash-style"
            | "-plugin"
            | "-plugin-opt"
            | "-sysroot"
            | "-build-id-style"
            | "-exclude-libs"
            | "-compress-debug-sections"
            | "-unresolved-symbols" => {
                take(inline)?;
            }
            "-pie" | "-pic-executable" => options.pie = true,
            "-shared" | "-Bshareable" | "-G" => options.shared = true,
            "-Bsymbolic" | "-Bsymbolic-functions" | "-Bsymbolic-non-weak-functions" => options.symbolic = true,
            "-no-undefined" => options.no_undefined = true,
            "-allow-shlib-undefined" => options.no_undefined = false,
            "-version-script" => options.version_script = Some(take(inline)?),
            "-export-dynamic-symbol" => options.export_dynamic_symbols.push(take(inline)?),
            "-soname" | "-h" => options.soname = Some(take(inline)?),
            "-no-pie" => options.pie = false,
            "-as-needed" => mode.as_needed = true,
            "-no-as-needed" => mode.as_needed = false,
            "-Bstatic" | "-dn" | "-non_shared" => mode.static_only = true,
            "-Bdynamic" | "-dy" | "-call_shared" => mode.static_only = false,
            "-whole-archive" => mode.whole_archive = true,
            "-no-whole-archive" => mode.whole_archive = false,
            "-push-state" => {
                if stack.len() == STATE_STACK_MAX {
                    return Err(LinkError::Usage(format!("--push-state nested deeper than {STATE_STACK_MAX}")));
                }
                stack.push(mode);
            }
            "-pop-state" => {
                mode = stack
                    .pop()
                    .ok_or_else(|| LinkError::Usage("--pop-state without --push-state".to_string()))?
            }
            "-gc-sections" => options.gc_sections = true,
            "-no-gc-sections" => options.gc_sections = false,
            "-eh-frame-hdr" => options.eh_frame_hdr = true,
            "-no-eh-frame-hdr" => options.eh_frame_hdr = false,
            "-build-id" => options.build_id = inline.as_deref() != Some("none"),
            "-s" | "-strip-all" => options.strip_all = true,
            "-S" | "-strip-debug" => options.strip_debug = true,
            "-X" | "-discard-locals" => options.discard_locals = true,
            "-x" | "-discard-all" => options.discard_all = true,
            "-no-icf" => {
                options.icf = Icf::None;
                icf_explicit = true;
            }
            "-E" | "-export-dynamic" => options.export_dynamic = true,
            "-no-export-dynamic" => options.export_dynamic = false,
            "-v" | "-version" | "-V" => options.print_version = true,
            "-start-group"
            | "-("
            | "-end-group"
            | "-)"
            | "-nostdlib"
            | "-fatal-warnings"
            | "-no-fatal-warnings"
            | "-color-diagnostics"
            | "-sort-common"
            | "-no-allow-shlib-undefined"
            | "-warn-common"
            | "-no-undefined-version"
            | "-undefined-version"
            | "-enable-new-dtags"
            | "-disable-new-dtags"
            | "-relax"
            | "-no-relax"
            | "-warn-shared-textrel"
            | "-no-copy-dt-needed-entries"
            | "-no-demangle"
            | "-demangle"
            | "-gdb-index"
            | "-no-gdb-index" => {}
            "-O0" => options.optimize = 0,
            "-O1" | "-Os" | "-Oz" => options.optimize = 1,
            "-O2" => options.optimize = 2,
            "-O3" => options.optimize = 3,
            _ => short(name, &argument, &mut options, mode)?,
        }
    }
    options.icf_explicit = icf_explicit;
    if !icf_explicit && options.gc_sections && (options.optimize > 0 || options.strip_all || options.strip_debug) {
        options.icf = Icf::Safe;
    }
    Ok(options)
}

fn short(name: &str, argument: &str, options: &mut Options, mode: Mode) -> Result<(), LinkError> {
    if let Some(library) = name.strip_prefix("-l") {
        options.inputs.push(mode.input(InputKind::Library(library.to_string())));
    } else if let Some(directory) = name.strip_prefix("-L") {
        options.search.push(directory.to_string());
    } else if let Some(keyword) = name.strip_prefix("-z") {
        zflag(keyword, options)?;
    } else if let Some(output) = name.strip_prefix("-o") {
        options.output = output.to_string();
    } else if let Some(emulation_name) = name.strip_prefix("-m") {
        options.machine = Some(emulation(emulation_name)?);
    } else if name.starts_with("-O") || name.starts_with("-plugin-opt") || name.starts_with("-flto") {
    } else {
        return Err(LinkError::Unsupported(format!("option {argument}")));
    }
    Ok(())
}

fn emulation(name: &str) -> Result<Machine, LinkError> {
    match name {
        "elf_x86_64" => Ok(Machine::X86_64),
        "aarch64linux" | "aarch64elf" => Ok(Machine::Aarch64),
        _ => Err(LinkError::Unsupported(format!("emulation {name}"))),
    }
}

fn zflag(keyword: &str, options: &mut Options) -> Result<(), LinkError> {
    match keyword {
        "now" => options.bind_now = true,
        "lazy" => options.bind_now = false,
        "relro" => options.relro = true,
        "norelro" => options.relro = false,
        "noexecstack" => options.execstack = false,
        "execstack" => options.execstack = true,
        "text"
        | "notext"
        | "nodlopen"
        | "nodump"
        | "nocopyreloc"
        | "initfirst"
        | "interpose"
        | "global"
        | "muldefs"
        | "origin"
        | "separate-code"
        | "noseparate-code"
        | "start-stop-gc"
        | "nostart-stop-gc"
        | "pack-relative-relocs"
        | "nopack-relative-relocs"
        | "ibt"
        | "shstk"
        | "noexecheap"
        | "combreloc"
        | "nocombreloc" => {}
        "defs" => options.no_undefined = true,
        "nodefs" => options.no_undefined = false,
        _ if keyword.starts_with("max-page-size=") || keyword.starts_with("common-page-size=") || keyword.starts_with("cet-report=") => {}
        _ => return Err(LinkError::Unsupported(format!("-z {keyword}"))),
    }
    Ok(())
}

fn expand(arguments: &[String], files: &dyn Files, depth: u32, out: &mut Vec<String>) -> Result<(), LinkError> {
    for argument in arguments {
        let Some(path) = argument.strip_prefix('@') else {
            out.push(argument.clone());
            continue;
        };
        if depth == RESPONSE_DEPTH_MAX {
            return Err(LinkError::Usage(format!("response files nested deeper than {RESPONSE_DEPTH_MAX}")));
        }
        let bytes = files.read(path).ok_or_else(|| LinkError::Missing(path.to_string()))?;
        let words = response_words(bytes);
        expand(&words, files, depth + 1, out)?;
    }
    Ok(())
}

fn response_words(bytes: &[u8]) -> Vec<String> {
    let mut words = Vec::new();
    let mut word: Vec<u8> = Vec::new();
    let mut in_word = false;
    let mut quote = 0u8;
    let mut index = 0;
    while index < bytes.len() {
        let byte = bytes[index];
        index += 1;
        if byte == b'\\' && index < bytes.len() {
            word.push(bytes[index]);
            index += 1;
            in_word = true;
        } else if quote != 0 {
            if byte == quote {
                quote = 0;
            } else {
                word.push(byte);
            }
        } else if byte == b'\'' || byte == b'"' {
            quote = byte;
            in_word = true;
        } else if byte.is_ascii_whitespace() {
            if in_word {
                words.push(String::from_utf8_lossy(&word).into_owned());
                word.clear();
                in_word = false;
            }
        } else {
            word.push(byte);
            in_word = true;
        }
    }
    if in_word {
        words.push(String::from_utf8_lossy(&word).into_owned());
    }
    words
}
