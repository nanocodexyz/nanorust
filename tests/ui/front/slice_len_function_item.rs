// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src" "%t.dir/empty"
// RUN: printf '[package]\nname="slice_len_function_item"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH="%t.dir/empty" NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: "%t.dir/target/debug/slice_len_function_item"

pub struct Data(pub u32);

pub fn size<T>(array: Option<&[T]>) -> usize {
    array.map_or(0, <[T]>::len)
}

pub fn data(array: Option<&[Data]>) -> usize {
    size(array)
}

impl Data {
    fn len(&self) -> usize {
        self.0 as usize
    }
}

fn main() {
    let values = [Data(17), Data(18), Data(19)];
    let slice: &[Data] = &values;
    assert_eq!(data(Some(slice)), 3);
    assert_eq!(data(None), 0);
    assert_eq!(Some(&values[0]).map_or(0, Data::len), 17);
    let units: &[()] = &[(), (), (), ()];
    assert_eq!(size(Some(units)), 4);
    let empty: &[u16] = &[];
    assert_eq!(Some(empty).map_or(7, <[u16]>::len), 0);
    let missing: Option<&[u16]> = None;
    assert_eq!(missing.map_or(7, <[u16]>::len), 7);
    let length: fn(&[Data]) -> usize = <[Data]>::len;
    assert_eq!(length(slice), 3);
    assert_eq!(Some("aé").map_or(0, str::len), 3);
}
