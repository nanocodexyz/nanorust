// RUN: rm -rf "%t" && mkdir -p "%t/src"
// RUN: printf '[package]\nname="rebind"\nversion="0.1.0"\nedition="2024"\n' > "%t/Cargo.toml"
// RUN: cp "%s" "%t/src/main.rs"
// RUN: env PATH=/usr/bin:/bin "%nanorust" build --bin rebind --manifest-path "%t/Cargo.toml" --target-dir "%t/out" -j 2
// RUN: "%t/out/debug/rebind" | %FileCheck "%s"
// CHECK: rebound: 9 12 17

macro_rules! rebind {
    ($($name:ident),*) => {
        $(
            let mut $name = $name;
            let mut $name = unsafe { core::pin::Pin::new_unchecked(&mut $name) };
        )*
    };
}

macro_rules! private_binding {
    ($value:expr) => {{
        let ref mut index = 5u32;
        *index += $value;
        *index
    }};
}

fn run(value: u32) -> u32 {
    rebind!(value);
    let mut change = || *value.as_mut().get_mut() += 2;
    change();
    *value.as_ref().get_ref()
}

fn main() {
    let first = 7u32;
    let second = 11u32;
    rebind!(first, second);
    *first.as_mut().get_mut() += 2;
    *second.as_mut().get_mut() += 1;
    let index = 12u32;
    let result = private_binding!(index);
    assert_eq!(run(5), 7);
    println!("rebound: {} {} {}", *first.as_ref().get_ref(), *second.as_ref().get_ref(), result);
}
