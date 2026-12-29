// RUN: rm -rf "%t" && mkdir -p "%t/app/src"
// RUN: printf '[package]\nname = "c55_check_lower_serde_derive_bin"\nversion = "0.1.0"\nedition = "2024"\n' > "%t/app/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t/app/src/main.rs"
// RUN: sh -c 'set -eu; env -i HOME="$HOME" NANORUST_SYSROOT_EXPORT="${NANORUST_SYSROOT_EXPORT:-}" PATH=/usr/bin:/bin NANORUST_COLD_FRONT=1 NANORUST_NO_RUSTC=1 NANORUST_MAX_THREADS=1 CARGO_TARGET_DIR="$2/btarget" NANORUST_STORE="$2/bstore" "$1" build --manifest-path "$2/app/Cargo.toml"' _ "%nanorust" "%t"
// RUN: "%t/btarget/debug/c55_check_lower_serde_derive_bin" | FileCheck "%s"
// CHECK: c55-serde-derive-ok

pub mod serde {
    pub mod ser {
        pub trait Error: Sized {
            fn custom<T: core::fmt::Display>(msg: T) -> Self;
        }
        pub trait SerializeStruct {
            type Ok;
            type Error: Error;
            fn serialize_field<T: ?Sized + super::Serialize>(&mut self, key: &'static str, value: &T) -> Result<(), Self::Error>;
            fn end(self) -> Result<Self::Ok, Self::Error>;
        }
        pub trait SerializeStructVariant {
            type Ok;
            type Error: Error;
            fn serialize_field<T: ?Sized + super::Serialize>(&mut self, key: &'static str, value: &T) -> Result<(), Self::Error>;
            fn end(self) -> Result<Self::Ok, Self::Error>;
        }
        pub trait SerializeTupleVariant {
            type Ok;
            type Error: Error;
            fn serialize_field<T: ?Sized + super::Serialize>(&mut self, value: &T) -> Result<(), Self::Error>;
            fn end(self) -> Result<Self::Ok, Self::Error>;
        }
        pub trait SerializeTupleStruct {
            type Ok;
            type Error: Error;
            fn serialize_field<T: ?Sized + super::Serialize>(&mut self, value: &T) -> Result<(), Self::Error>;
            fn end(self) -> Result<Self::Ok, Self::Error>;
        }
        pub trait Serializer: Sized {
            type Ok;
            type Error: Error;
            type SerializeStruct: SerializeStruct<Ok = Self::Ok, Error = Self::Error>;
            type SerializeStructVariant: SerializeStructVariant<Ok = Self::Ok, Error = Self::Error>;
            type SerializeTupleVariant: SerializeTupleVariant<Ok = Self::Ok, Error = Self::Error>;
            type SerializeTupleStruct: SerializeTupleStruct<Ok = Self::Ok, Error = Self::Error>;
            fn serialize_u32(self, v: u32) -> Result<Self::Ok, Self::Error>;
            fn serialize_str(self, v: &str) -> Result<Self::Ok, Self::Error>;
            fn serialize_none(self) -> Result<Self::Ok, Self::Error>;
            fn serialize_some<T: ?Sized + super::Serialize>(self, value: &T) -> Result<Self::Ok, Self::Error>;
            fn serialize_unit_variant(self, name: &'static str, variant_index: u32, variant: &'static str) -> Result<Self::Ok, Self::Error>;
            fn serialize_newtype_variant<T: ?Sized + super::Serialize>(self, name: &'static str, variant_index: u32, variant: &'static str, value: &T) -> Result<Self::Ok, Self::Error>;
            fn serialize_struct(self, name: &'static str, len: usize) -> Result<Self::SerializeStruct, Self::Error>;
            fn serialize_struct_variant(self, name: &'static str, variant_index: u32, variant: &'static str, len: usize) -> Result<Self::SerializeStructVariant, Self::Error>;
            fn serialize_tuple_variant(self, name: &'static str, variant_index: u32, variant: &'static str, len: usize) -> Result<Self::SerializeTupleVariant, Self::Error>;
            fn serialize_tuple_struct(self, name: &'static str, len: usize) -> Result<Self::SerializeTupleStruct, Self::Error>;
        }
    }
    pub use ser::Serializer;
    pub trait Serialize {
        fn serialize<S: ser::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error>;
    }
    impl Serialize for u32 {
        fn serialize<S: ser::Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
            s.serialize_u32(*self)
        }
    }
    impl Serialize for String {
        fn serialize<S: ser::Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
            s.serialize_str(self.as_str())
        }
    }
    impl Serialize for str {
        fn serialize<S: ser::Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
            s.serialize_str(self)
        }
    }
    impl<T: Serialize> Serialize for Option<T> {
        fn serialize<S: ser::Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
            match self {
                Some(v) => s.serialize_some(v),
                None => s.serialize_none(),
            }
        }
    }
    impl<T: ?Sized + Serialize> Serialize for &T {
        fn serialize<S: ser::Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
            (**self).serialize(s)
        }
    }
}

#[derive(Debug)]
struct MockErr(String);
impl serde::ser::Error for MockErr {
    fn custom<T: core::fmt::Display>(msg: T) -> Self {
        MockErr(format!("{msg}"))
    }
}

struct MiniSer;
struct MiniStruct(String);

impl serde::ser::SerializeStruct for MiniStruct {
    type Ok = String;
    type Error = MockErr;
    fn serialize_field<T: ?Sized + serde::Serialize>(&mut self, key: &'static str, value: &T) -> Result<(), MockErr> {
        if !self.0.is_empty() {
            self.0.push(',');
        }
        let v = value.serialize(MiniSer)?;
        self.0.push_str(key);
        self.0.push('=');
        self.0.push_str(&v);
        Ok(())
    }
    fn end(self) -> Result<String, MockErr> {
        Ok(format!("{{{}}}", self.0))
    }
}

impl serde::ser::SerializeStructVariant for MiniStruct {
    type Ok = String;
    type Error = MockErr;
    fn serialize_field<T: ?Sized + serde::Serialize>(&mut self, key: &'static str, value: &T) -> Result<(), MockErr> {
        serde::ser::SerializeStruct::serialize_field(self, key, value)
    }
    fn end(self) -> Result<String, MockErr> {
        serde::ser::SerializeStruct::end(self)
    }
}

impl serde::ser::SerializeTupleVariant for MiniStruct {
    type Ok = String;
    type Error = MockErr;
    fn serialize_field<T: ?Sized + serde::Serialize>(&mut self, value: &T) -> Result<(), MockErr> {
        let v = value.serialize(MiniSer)?;
        self.0.push_str(&v);
        Ok(())
    }
    fn end(self) -> Result<String, MockErr> {
        Ok(self.0)
    }
}

impl serde::ser::SerializeTupleStruct for MiniStruct {
    type Ok = String;
    type Error = MockErr;
    fn serialize_field<T: ?Sized + serde::Serialize>(&mut self, value: &T) -> Result<(), MockErr> {
        let v = value.serialize(MiniSer)?;
        self.0.push_str(&v);
        Ok(())
    }
    fn end(self) -> Result<String, MockErr> {
        Ok(self.0)
    }
}

impl serde::ser::Serializer for MiniSer {
    type Ok = String;
    type Error = MockErr;
    type SerializeStruct = MiniStruct;
    type SerializeStructVariant = MiniStruct;
    type SerializeTupleVariant = MiniStruct;
    type SerializeTupleStruct = MiniStruct;
    fn serialize_u32(self, v: u32) -> Result<String, MockErr> {
        Ok(format!("{v}"))
    }
    fn serialize_str(self, v: &str) -> Result<String, MockErr> {
        Ok(format!("\"{v}\""))
    }
    fn serialize_none(self) -> Result<String, MockErr> {
        Ok(String::from("null"))
    }
    fn serialize_some<T: ?Sized + serde::Serialize>(self, value: &T) -> Result<String, MockErr> {
        value.serialize(self)
    }
    fn serialize_unit_variant(self, _n: &'static str, _i: u32, variant: &'static str) -> Result<String, MockErr> {
        Ok(format!("\"{variant}\""))
    }
    fn serialize_newtype_variant<T: ?Sized + serde::Serialize>(self, _n: &'static str, _i: u32, variant: &'static str, value: &T) -> Result<String, MockErr> {
        let v = value.serialize(MiniSer)?;
        Ok(format!("{{{variant}:{v}}}"))
    }
    fn serialize_struct(self, _n: &'static str, _len: usize) -> Result<MiniStruct, MockErr> {
        Ok(MiniStruct(String::new()))
    }
    fn serialize_struct_variant(self, _n: &'static str, _i: u32, _v: &'static str, _len: usize) -> Result<MiniStruct, MockErr> {
        Ok(MiniStruct(String::new()))
    }
    fn serialize_tuple_variant(self, _n: &'static str, _i: u32, _v: &'static str, _len: usize) -> Result<MiniStruct, MockErr> {
        Ok(MiniStruct(String::new()))
    }
    fn serialize_tuple_struct(self, _n: &'static str, _len: usize) -> Result<MiniStruct, MockErr> {
        Ok(MiniStruct(String::new()))
    }
}

#[derive(serde::Serialize)]
#[serde(rename_all = "snake_case")]
struct NodeCfg {
    #[serde(rename = "wire_id")]
    id: u32,
    #[serde(skip_serializing_if = "Option::is_none")]
    opt_label: Option<String>,
    node_port: u32,
}

#[derive(serde::Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
enum EventMsg {
    Ping,
    PeerJoin { peer_id: u32 },
}

#[derive(serde::Serialize)]
#[serde(tag = "t", content = "c", rename_all = "snake_case")]
enum AdjacentlyTagged {
    Ready,
    Data(u32),
}

#[derive(serde::Serialize)]
#[serde(untagged)]
enum UntaggedVal {
    Num(u32),
    Text(String),
}

fn main() {
    use serde::Serialize;

    let cfg = NodeCfg {
        id: 7,
        opt_label: None,
        node_port: 8080,
    };
    assert_eq!(cfg.serialize(MiniSer).unwrap(), "{wire_id=7,node_port=8080}");

    let cfg2 = NodeCfg {
        id: 8,
        opt_label: Some(String::from("east")),
        node_port: 9090,
    };
    assert_eq!(
        cfg2.serialize(MiniSer).unwrap(),
        "{wire_id=8,opt_label=\"east\",node_port=9090}"
    );

    assert_eq!(EventMsg::Ping.serialize(MiniSer).unwrap(), "{kind=\"ping\"}");
    assert_eq!(
        EventMsg::PeerJoin { peer_id: 5 }.serialize(MiniSer).unwrap(),
        "{kind=\"peer_join\",peer_id=5}"
    );

    assert_eq!(AdjacentlyTagged::Ready.serialize(MiniSer).unwrap(), "{t=\"ready\"}");
    assert_eq!(AdjacentlyTagged::Data(9).serialize(MiniSer).unwrap(), "{t=\"data\",c=9}");

    assert_eq!(UntaggedVal::Num(3).serialize(MiniSer).unwrap(), "3");
    assert_eq!(UntaggedVal::Text(String::from("hi")).serialize(MiniSer).unwrap(), "\"hi\"");

    println!("c55-serde-derive-ok");
}
