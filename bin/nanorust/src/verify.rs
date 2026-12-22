pub fn run(args: &[String]) -> i32 {
    let mut forwarded = vec!["--verify".to_string()];
    forwarded.extend_from_slice(args);
    crate::native_build::run_bootstrap(&forwarded)
}
