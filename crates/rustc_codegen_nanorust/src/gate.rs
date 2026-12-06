use std::path::PathBuf;
use std::sync::OnceLock;

pub struct Settings {
    pub report: Option<PathBuf>,
}

static SETTINGS: OnceLock<Option<Settings>> = OnceLock::new();

fn parse(text: &str) -> (nanorust_opt::Gate, Option<PathBuf>) {
    let mut gate = nanorust_opt::Gate {
        below: 0,
        only: None,
        steps: u64::MAX,
    };
    let mut report = None;
    for field in text.split(',') {
        let Some((name, value)) = field.split_once('=') else { continue };
        match name {
            "below" => gate.below = value.parse().unwrap_or(0),
            "only" => gate.only = Some(value.to_string()),
            "steps" => gate.steps = value.parse().unwrap_or(u64::MAX),
            "report" => report = Some(PathBuf::from(value)),
            _ => {}
        }
    }
    (gate, report)
}

pub fn install() -> Option<&'static Settings> {
    SETTINGS
        .get_or_init(|| {
            let text = std::env::var("NANORUST_OPT_GATE").ok().filter(|text| !text.is_empty())?;
            let (gate, report) = parse(&text);
            nanorust_opt::set_gate(gate);
            Some(Settings { report })
        })
        .as_ref()
}

pub fn active() -> bool {
    install().is_some()
}

pub fn report_names(crate_name: &str, module: &nanorust_ir::Module) {
    let Some(directory) = install().and_then(|settings| settings.report.as_ref()) else {
        return;
    };
    let mut text = String::new();
    for function in &module.funcs {
        if function.body.is_some() {
            text.push_str(&format!("{:016x} {}\n", nanorust_opt::name_hash(&function.name), function.name));
        }
    }
    let _ = std::fs::create_dir_all(directory);
    if let Ok(mut file) = std::fs::File::options()
        .create(true)
        .append(true)
        .open(directory.join(format!("{crate_name}.names")))
    {
        use std::io::Write;
        let _ = file.write_all(text.as_bytes());
    }
}

pub fn report_steps(crate_name: &str) {
    let Some(directory) = install().and_then(|settings| settings.report.as_ref()) else {
        return;
    };
    let steps: Vec<&str> = nanorust_opt::gated_steps().iter().map(|pass| pass.name()).collect();
    let _ = std::fs::create_dir_all(directory);
    let _ = std::fs::write(directory.join(format!("{crate_name}.steps")), steps.join("\n"));
}
