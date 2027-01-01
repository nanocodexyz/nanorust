// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/dep/src" "%t.dir/src"
// RUN: printf '[package]\nname="schema_test"\nversion="0.1.0"\nedition="2024"\n[dependencies]\ncontract={path="dep"}\n' > "%t.dir/Cargo.toml"
// RUN: printf '[package]\nname="contract"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/dep/Cargo.toml"
// RUN: sed -n '/^\/\/ LIB-BEGIN/,/^\/\/ LIB-END/p' "%s" | grep -v '^//' > "%t.dir/dep/src/lib.rs"
// RUN: sed '/^\/\/ LIB-BEGIN/,/^\/\/ LIB-END/d' "%s" | grep -v '^//' > "%t.dir/src/main.rs"
// RUN: env PATH=/usr/bin:/bin NANORUST_STORE="%t.dir/store" NANORUST_LD_STRICT=1 %nanorust build --manifest-path "%t.dir/Cargo.toml" --target-dir "%t.dir/out" -j 2
// RUN: cp "%t.dir/src/main.rs" "%t.dir/src/lib.rs"
// RUN: env PATH=/usr/bin:/bin NANORUST_STORE="%t.dir/store" %nanorust build --manifest-path "%t.dir/Cargo.toml" --lib --target-dir "%t.dir/out" -j 2
// RUN: "%t.dir/out/debug/schema_test" | %FileCheck "%s"
// CHECK: schema-ok

// LIB-BEGIN
pub use __private::json_schema::{JsonSchema, Schema, SchemaGenerator};

pub mod __private {
    pub mod json_schema {
        pub enum Schema {
            Object(String),
            Leaf(String),
        }

        pub struct SchemaGenerator;
        pub trait JsonSchema {
            fn schema_name() -> String;
            fn schema_id() -> std::borrow::Cow<'static, str>;
            fn json_schema(generator: &mut SchemaGenerator) -> Schema;
        }
        impl SchemaGenerator {
            pub fn subschema_for<T: JsonSchema>(&mut self) -> Schema {
                T::json_schema(self)
            }
        }
        pub fn struct_object(deny: bool) -> String {
            if deny { "closed".to_owned() } else { "open".to_owned() }
        }
        pub fn string_enum(names: &[&str]) -> Schema {
            Schema::Leaf(names.join("|"))
        }
        pub fn insert_property<T: JsonSchema>(obj: &mut String, key: &str, default: bool, value: Schema) {
            obj.push_str(if default { "?" } else { "!" });
            obj.push_str(key);
            obj.push_str("=");
            if let Schema::Leaf(s) = value {
                obj.push_str(&s);
            }
        }
        pub fn default_value<T: JsonSchema>(_: &T) -> String {
            T::schema_name()
        }
        pub fn with_default(schema: Schema, default: Option<String>) -> Schema {
            match schema {
                Schema::Leaf(s) => Schema::Leaf(s + ":" + &default.unwrap()),
                other => other,
            }
        }
    }
}

pub fn describe<T: JsonSchema>() -> Schema {
    SchemaGenerator.subschema_for::<T>()
}
pub struct History(pub usize);
impl Iterator for History {
    type Item = usize;
    fn next(&mut self) -> Option<usize> {
        if self.0 == 0 {
            return None;
        }
        self.0 -= 1;
        Some(self.0)
    }
    fn size_hint(&self) -> (usize, Option<usize>) {
        (self.0, Some(self.0))
    }
}
impl ExactSizeIterator for History {}
pub fn history(n: usize) -> impl ExactSizeIterator<Item = usize> {
    History(n)
}

pub struct Ordered<F: Future>(Vec<F>);

impl<F: Future> FromIterator<F> for Ordered<F> {
    fn from_iter<I: IntoIterator<Item = F>>(futures: I) -> Self {
        Self(futures.into_iter().collect())
    }
}

pub trait Stream {
    type Item;
}

impl<F: Future> Stream for Ordered<F> {
    type Item = F::Output;
}

pub trait StreamExt: Stream {
    async fn next(&mut self) -> Option<Self::Item>;
}

impl<F: Future> StreamExt for Ordered<F> {
    async fn next(&mut self) -> Option<Self::Item> {
        Some(self.0.pop()?.await)
    }
}

// LIB-END

use contract::{JsonSchema, Schema, describe};

#[derive(Default, JsonSchema)]
#[serde(rename_all = "lowercase")]
enum Mode {
    #[default]
    Read,
    Write,
}

#[derive(JsonSchema)]
#[serde(deny_unknown_fields, rename_all = "camelCase")]
struct Settings {
    active_mode: Mode,
    #[serde(default, rename = "backup")]
    fallback: Mode,
    #[serde(skip)]
    unused: usize,
}

mod scope {
    #[derive(Clone, Copy, Eq, PartialEq)]
    enum Choice {
        Open,
        Closed,
    }
    #[derive(Clone)]
    struct Pair {
        pub(in crate::scope) first: String,
        pub(in crate::scope) second: Choice,
    }
    pub fn verify() {
        let value = Pair { first: "x".to_string(), second: Choice::Open };
        let copy = value.clone();
        assert_eq!(copy.first, "x");
        assert!(copy.second == Choice::Open);
        assert!(copy.second != Choice::Closed);
    }
}

struct Counter(u32);
impl Clone for Counter {
    fn clone(&self) -> Self {
        Self(self.0)
    }
    fn clone_from(&mut self, other: &Self) {
        self.0 += other.0;
    }
}

fn deque() {
    let mut q = std::collections::VecDeque::with_capacity(4);
    for value in 0..4u32 {
        q.push_back(value);
    }
    assert_eq!(q.pop_front(), Some(0));
    assert_eq!(q.pop_front(), Some(1));
    q.push_back(4);
    assert_eq!(q.get(2), Some(&4));
    assert!(q.get(3).is_none());
    *q.get_mut(1).unwrap() = 30;
    q.shrink_to_fit();
    assert_eq!(q.capacity(), 3);
    assert_eq!(q.pop_front(), Some(2));
    assert_eq!(q.pop_front(), Some(30));
    assert_eq!(q.pop_front(), Some(4));
    q.shrink_to_fit();
    assert_eq!(q.capacity(), 0);
    q.push_back(5);
    assert_eq!(q.pop_front(), Some(5));
}
fn copy_of<T: Copy>(value: &T) -> T {
    *value
}

fn iterators() {
    let blocks = vec![copy_of(&{ let n = 2u32; n + 1 }), 4];
    assert_eq!(blocks[0], 3);
    let fragments: Vec<Box<str>> = vec!["ab".into(), "".into(), "é".into()];
    let joined: String = fragments.into_iter().filter_map(|s| (!s.is_empty()).then_some(s)).collect();
    assert_eq!(joined, "abé");
    let values = [1, 2, 3];
    let mut chain = values.iter().chain([&values[1]]);
    assert_eq!(chain.next(), Some(&1));
    let copy = chain.clone();
    assert_eq!(copy.count(), 3);
    assert_eq!(chain.next(), Some(&2));
    let source = Some(&values[..]);
    let reversed: Vec<_> = source
        .into_iter()
        .flatten()
        .rev()
        .filter_map(|v| if *v > 1 { Some(*v) } else { None })
        .collect();
    assert_eq!(reversed, vec![3, 2]);
    let mut flat = [vec![1, 2], vec![], vec![3, 4]].into_iter().flatten();
    assert_eq!(flat.next_back(), Some(4));
    assert_eq!(flat.next(), Some(1));
    assert_eq!(flat.next_back(), Some(3));
    assert_eq!(flat.next_back(), Some(2));
    assert_eq!(flat.next(), None);
    let mut matches = "xéyéz".rmatch_indices('é');
    assert_eq!(matches.next(), Some((4, "é")));
    assert_eq!(matches.next(), Some((1, "é")));
    assert_eq!(matches.next(), None);
    assert_eq!("a\nb\nc".rmatch_indices('\n').nth(1).unwrap().0, 1);
}

struct State {
    id: Option<String>,
    input: String,
}
struct Steer {
    state: State,
}
fn bind(steer: Option<Steer>) -> Option<(String, String)> {
    steer.and_then(|steer| steer.state.id.map(|id| (id, steer.state.input)))
}
fn captures() {
    let x = bind(Some(Steer {
        state: State {
            id: Some("a".to_owned()),
            input: "b".to_owned(),
        },
    }));
    let (id, input) = x.unwrap();
    assert_eq!(id, "a");
    assert_eq!(input, "b");
}

use std::borrow::Borrow;
struct Fact<T>(T);
trait Folder {
    type Decision;
}
struct Sample;
impl Folder for Sample {
    type Decision = u32;
}
fn commit<F, D, P>(f: F, d: D) -> bool
where
    F: Folder,
    D: FnOnce(&F) -> Result<Option<P>, String>,
    P: Borrow<Fact<F::Decision>>,
{
    d(&f).unwrap().is_none()
}
fn borrowed() {
    assert!(commit(Sample, |_| Ok(None::<Fact<_>>)));
}

pub async fn process() -> Result<(), String> {
    use contract::{Ordered, StreamExt};
    let mut tasks = vec![1u32, 2]
        .into_iter()
        .map(|x| async move { Ok::<u32, String>(x) })
        .collect::<Ordered<_>>();
    while let Some(value) = tasks.next().await {
        let n = value?;
        assert!(n > 0);
    }
    Ok(())
}

pub fn lengths() {
    let mut it = contract::history(3);
    assert_eq!(it.len(), 3);
    assert_eq!(it.next(), Some(2));
    assert_eq!(it.len(), 2);
}

const fn increment(n: usize) -> usize {
    n + 1
}
const fn nested() -> usize {
    struct Count(usize);
    Count(increment(6)).0
}
const VALUE: usize = nested();

fn main() {
    assert_eq!(VALUE, 7);
    scope::verify();
    lengths();
    borrowed();
    captures();
    deque();
    iterators();
    assert_eq!(Settings::schema_name(), "Settings");
    assert!(Settings::schema_id().ends_with("::Settings"));
    let Schema::Object(text) = describe::<Settings>() else { panic!() };
    assert_eq!(text, "closed!activeMode=read|write?backup=read|write:Mode");
    let mut target = Box::new(Counter(4));
    let before = &*target as *const Counter;
    target.clone_from(&Box::new(Counter(3)));
    assert_eq!(target.0, 7);
    assert!(before == &*target as *const Counter);
    let mut pending = std::collections::VecDeque::new();
    pending.extend(vec![String::from("one"), String::from("two")]);
    assert_eq!(pending.pop_front().unwrap(), "one");
    pending.extend([String::from("three")]);
    assert_eq!(pending.pop_front().unwrap(), "two");
    assert_eq!(pending.pop_front().unwrap(), "three");
    assert!(pending.is_empty());
    println!("schema-ok");
}
