// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src" "%t.dir/empty"
// RUN: printf '[package]\nname="for_iterator_temporary"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH="%t.dir/empty" NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: timeout 5 "%t.dir/target/debug/for_iterator_temporary"
use std::sync::Mutex;

fn early_return(values: &Mutex<Vec<u32>>) -> u32 {
    for value in values.lock().unwrap().drain(..) {
        assert!(values.try_lock().is_err());
        return value;
    }
    0
}

fn main() {
    let values = Mutex::new(Vec::<u32>::new());
    for _ in values.lock().unwrap().drain(..) {
        panic!("empty drain yielded an item");
    }
    assert!(values.try_lock().is_ok());
    values.try_lock().unwrap().extend([1, 2, 3]);
    let mut sum = 0;
    for value in values.lock().unwrap().drain(..) {
        sum += value;
        assert!(values.try_lock().is_err());
        if value == 1 {
            continue;
        }
        break;
    }
    assert_eq!(sum, 3);
    assert!(values.try_lock().unwrap().is_empty());
    values.try_lock().unwrap().extend([4, 5]);
    assert_eq!(early_return(&values), 4);
    assert!(values.try_lock().unwrap().is_empty());

    values.try_lock().unwrap().extend([6, 7]);
    for value in values.lock().unwrap().iter() {
        sum += *value;
        assert!(values.try_lock().is_err());
    }
    assert_eq!(sum, 16);
    assert!(values.try_lock().is_ok());
    for (index, value) in values.lock().unwrap().iter().enumerate().take(2) {
        assert_eq!(*value as usize, 6 + index);
        assert!(values.try_lock().is_err());
    }
    assert!(values.try_lock().is_ok());
}
