// RUN: rm -rf "%t" && mkdir -p "%t/seed/src" "%t/app/src" "%t/home"
// RUN: printf '[package]\nname = "seed_c51_serde"\nversion = "0.1.0"\nedition = "2024"\n' > "%t/seed/Cargo.toml"
// RUN: printf 'fn main() { println!("seed"); }\n' > "%t/seed/src/main.rs"
// RUN: sh -c 'set -eu; bd=$(dirname "$1"); env NANORUST_HOME="$2/home" NANORUST_BACKEND="$bd/librustc_codegen_nanorust.so" NANORUST_BACKEND_BY_PATH=1 NANORUST_COLD_FRONT=0 CARGO_TARGET_DIR="$2/seed/target" NANORUST_STORE="$2/seed/store" "$1" build --manifest-path "$2/seed/Cargo.toml"' _ "%nanorust" "%t"
// RUN: printf '[package]\nname = "c51_derive_serde_bin"\nversion = "0.1.0"\nedition = "2024"\n' > "%t/app/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t/app/src/main.rs"
// RUN: sh -c 'set -eu; bd=$(dirname "$1"); env NANORUST_HOME="$2/home" NANORUST_BACKEND="$bd/librustc_codegen_nanorust.so" NANORUST_BACKEND_BY_PATH=1 NANORUST_COLD_FRONT=1 NANORUST_NO_RUSTC=1 NANORUST_MAX_THREADS=1 CARGO_TARGET_DIR="$2/btarget" NANORUST_STORE="$2/bstore" "$1" build --manifest-path "$2/app/Cargo.toml"' _ "%nanorust" "%t"
// RUN: "%t/btarget/debug/c51_derive_serde_bin" | FileCheck "%s"
// CHECK: c51-derive-serde-ok

pub mod serde {
    use core::fmt;

    pub trait Serialize {
        fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error>;
    }

    pub trait Deserialize<'de>: Sized {
        fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error>;
    }

    pub mod ser {
        use super::Serialize;
        use core::fmt;

        pub trait Error: Sized + fmt::Debug + fmt::Display {
            fn custom<T: fmt::Display>(msg: T) -> Self;
        }

        pub trait SerializeSeq {
            type Ok;
            type Error: Error;
            fn serialize_element<T: ?Sized + Serialize>(&mut self, value: &T) -> Result<(), Self::Error>;
            fn end(self) -> Result<Self::Ok, Self::Error>;
        }

        pub trait SerializeTuple {
            type Ok;
            type Error: Error;
            fn serialize_element<T: ?Sized + Serialize>(&mut self, value: &T) -> Result<(), Self::Error>;
            fn end(self) -> Result<Self::Ok, Self::Error>;
        }

        pub trait SerializeTupleStruct {
            type Ok;
            type Error: Error;
            fn serialize_field<T: ?Sized + Serialize>(&mut self, value: &T) -> Result<(), Self::Error>;
            fn end(self) -> Result<Self::Ok, Self::Error>;
        }

        pub trait SerializeTupleVariant {
            type Ok;
            type Error: Error;
            fn serialize_field<T: ?Sized + Serialize>(&mut self, value: &T) -> Result<(), Self::Error>;
            fn end(self) -> Result<Self::Ok, Self::Error>;
        }

        pub trait SerializeMap {
            type Ok;
            type Error: Error;
            fn serialize_key<T: ?Sized + Serialize>(&mut self, key: &T) -> Result<(), Self::Error>;
            fn serialize_value<T: ?Sized + Serialize>(&mut self, value: &T) -> Result<(), Self::Error>;
            fn serialize_entry<K: ?Sized + Serialize, V: ?Sized + Serialize>(&mut self, key: &K, value: &V) -> Result<(), Self::Error> {
                self.serialize_key(key)?;
                self.serialize_value(value)
            }
            fn end(self) -> Result<Self::Ok, Self::Error>;
        }

        pub trait SerializeStruct {
            type Ok;
            type Error: Error;
            fn serialize_field<T: ?Sized + Serialize>(&mut self, key: &'static str, value: &T) -> Result<(), Self::Error>;
            fn end(self) -> Result<Self::Ok, Self::Error>;
        }

        pub trait SerializeStructVariant {
            type Ok;
            type Error: Error;
            fn serialize_field<T: ?Sized + Serialize>(&mut self, key: &'static str, value: &T) -> Result<(), Self::Error>;
            fn end(self) -> Result<Self::Ok, Self::Error>;
        }
    }

    pub trait Serializer: Sized {
        type Ok;
        type Error: ser::Error;
        type SerializeSeq: ser::SerializeSeq<Ok = Self::Ok, Error = Self::Error>;
        type SerializeTuple: ser::SerializeTuple<Ok = Self::Ok, Error = Self::Error>;
        type SerializeTupleStruct: ser::SerializeTupleStruct<Ok = Self::Ok, Error = Self::Error>;
        type SerializeTupleVariant: ser::SerializeTupleVariant<Ok = Self::Ok, Error = Self::Error>;
        type SerializeMap: ser::SerializeMap<Ok = Self::Ok, Error = Self::Error>;
        type SerializeStruct: ser::SerializeStruct<Ok = Self::Ok, Error = Self::Error>;
        type SerializeStructVariant: ser::SerializeStructVariant<Ok = Self::Ok, Error = Self::Error>;

        fn serialize_bool(self, v: bool) -> Result<Self::Ok, Self::Error>;
        fn serialize_i8(self, v: i8) -> Result<Self::Ok, Self::Error>;
        fn serialize_i16(self, v: i16) -> Result<Self::Ok, Self::Error>;
        fn serialize_i32(self, v: i32) -> Result<Self::Ok, Self::Error>;
        fn serialize_i64(self, v: i64) -> Result<Self::Ok, Self::Error>;
        fn serialize_u8(self, v: u8) -> Result<Self::Ok, Self::Error>;
        fn serialize_u16(self, v: u16) -> Result<Self::Ok, Self::Error>;
        fn serialize_u32(self, v: u32) -> Result<Self::Ok, Self::Error>;
        fn serialize_u64(self, v: u64) -> Result<Self::Ok, Self::Error>;
        fn serialize_f32(self, v: f32) -> Result<Self::Ok, Self::Error>;
        fn serialize_f64(self, v: f64) -> Result<Self::Ok, Self::Error>;
        fn serialize_char(self, v: char) -> Result<Self::Ok, Self::Error>;
        fn serialize_str(self, v: &str) -> Result<Self::Ok, Self::Error>;
        fn serialize_bytes(self, v: &[u8]) -> Result<Self::Ok, Self::Error>;
        fn serialize_none(self) -> Result<Self::Ok, Self::Error>;
        fn serialize_some<T: ?Sized + Serialize>(self, value: &T) -> Result<Self::Ok, Self::Error>;
        fn serialize_unit(self) -> Result<Self::Ok, Self::Error>;
        fn serialize_unit_struct(self, name: &'static str) -> Result<Self::Ok, Self::Error>;
        fn serialize_unit_variant(self, name: &'static str, variant_index: u32, variant: &'static str) -> Result<Self::Ok, Self::Error>;
        fn serialize_newtype_struct<T: ?Sized + Serialize>(self, name: &'static str, value: &T) -> Result<Self::Ok, Self::Error>;
        fn serialize_newtype_variant<T: ?Sized + Serialize>(self, name: &'static str, variant_index: u32, variant: &'static str, value: &T) -> Result<Self::Ok, Self::Error>;
        fn serialize_seq(self, len: Option<usize>) -> Result<Self::SerializeSeq, Self::Error>;
        fn serialize_tuple(self, len: usize) -> Result<Self::SerializeTuple, Self::Error>;
        fn serialize_tuple_struct(self, name: &'static str, len: usize) -> Result<Self::SerializeTupleStruct, Self::Error>;
        fn serialize_tuple_variant(self, name: &'static str, variant_index: u32, variant: &'static str, len: usize) -> Result<Self::SerializeTupleVariant, Self::Error>;
        fn serialize_map(self, len: Option<usize>) -> Result<Self::SerializeMap, Self::Error>;
        fn serialize_struct(self, name: &'static str, len: usize) -> Result<Self::SerializeStruct, Self::Error>;
        fn serialize_struct_variant(self, name: &'static str, variant_index: u32, variant: &'static str, len: usize) -> Result<Self::SerializeStructVariant, Self::Error>;
    }

    pub mod de {
        use super::{Deserialize, Deserializer};
        use core::fmt;
        use core::marker::PhantomData;

        pub trait Expected {
            fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result;
        }

        impl<'de, T: Visitor<'de>> Expected for T {
            fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
                <T as Visitor<'de>>::expecting(self, formatter)
            }
        }

        pub trait Error: Sized + fmt::Debug + fmt::Display {
            fn custom<T: fmt::Display>(msg: T) -> Self;
            fn invalid_length(len: usize, _exp: &dyn Expected) -> Self {
                Error::custom(format!("invalid length {len}"))
            }
            fn unknown_variant(variant: &str, _expected: &'static [&'static str]) -> Self {
                Error::custom(format!("unknown variant {variant}"))
            }
            fn unknown_field(field: &str, _expected: &'static [&'static str]) -> Self {
                Error::custom(format!("unknown field {field}"))
            }
            fn missing_field(field: &'static str) -> Self {
                Error::custom(format!("missing field {field}"))
            }
            fn duplicate_field(field: &'static str) -> Self {
                Error::custom(format!("duplicate field {field}"))
            }
        }

        pub trait DeserializeSeed<'de>: Sized {
            type Value;
            fn deserialize<D: Deserializer<'de>>(self, deserializer: D) -> Result<Self::Value, D::Error>;
        }

        impl<'de, T: Deserialize<'de>> DeserializeSeed<'de> for PhantomData<T> {
            type Value = T;
            fn deserialize<D: Deserializer<'de>>(self, deserializer: D) -> Result<T, D::Error> {
                T::deserialize(deserializer)
            }
        }

        pub trait Visitor<'de>: Sized {
            type Value;
            fn expecting(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result;
            fn visit_bool<E: Error>(self, _v: bool) -> Result<Self::Value, E> { Err(E::custom("unexpected bool")) }
            fn visit_i64<E: Error>(self, _v: i64) -> Result<Self::Value, E> { Err(E::custom("unexpected i64")) }
            fn visit_u64<E: Error>(self, _v: u64) -> Result<Self::Value, E> { Err(E::custom("unexpected u64")) }
            fn visit_f64<E: Error>(self, _v: f64) -> Result<Self::Value, E> { Err(E::custom("unexpected f64")) }
            fn visit_str<E: Error>(self, _v: &str) -> Result<Self::Value, E> { Err(E::custom("unexpected str")) }
            fn visit_string<E: Error>(self, v: String) -> Result<Self::Value, E> { self.visit_str(&v) }
            fn visit_bytes<E: Error>(self, _v: &[u8]) -> Result<Self::Value, E> { Err(E::custom("unexpected bytes")) }
            fn visit_byte_buf<E: Error>(self, v: Vec<u8>) -> Result<Self::Value, E> { self.visit_bytes(&v) }
            fn visit_none<E: Error>(self) -> Result<Self::Value, E> { Err(E::custom("unexpected none")) }
            fn visit_some<D: Deserializer<'de>>(self, _d: D) -> Result<Self::Value, D::Error> { Err(Error::custom("unexpected some")) }
            fn visit_unit<E: Error>(self) -> Result<Self::Value, E> { Err(E::custom("unexpected unit")) }
            fn visit_newtype_struct<D: Deserializer<'de>>(self, _d: D) -> Result<Self::Value, D::Error> { Err(Error::custom("unexpected newtype")) }
            fn visit_seq<A: SeqAccess<'de>>(self, _seq: A) -> Result<Self::Value, A::Error> { Err(Error::custom("unexpected seq")) }
            fn visit_map<A: MapAccess<'de>>(self, _map: A) -> Result<Self::Value, A::Error> { Err(Error::custom("unexpected map")) }
            fn visit_enum<A: EnumAccess<'de>>(self, _data: A) -> Result<Self::Value, A::Error> { Err(Error::custom("unexpected enum")) }
        }

        pub trait SeqAccess<'de> {
            type Error: Error;
            fn next_element_seed<T: DeserializeSeed<'de>>(&mut self, seed: T) -> Result<Option<T::Value>, Self::Error>;
            fn next_element<T: Deserialize<'de>>(&mut self) -> Result<Option<T>, Self::Error> {
                self.next_element_seed(PhantomData)
            }
        }

        pub trait MapAccess<'de> {
            type Error: Error;
            fn next_key_seed<K: DeserializeSeed<'de>>(&mut self, seed: K) -> Result<Option<K::Value>, Self::Error>;
            fn next_value_seed<V: DeserializeSeed<'de>>(&mut self, seed: V) -> Result<V::Value, Self::Error>;
            fn next_key<K: Deserialize<'de>>(&mut self) -> Result<Option<K>, Self::Error> {
                self.next_key_seed(PhantomData)
            }
            fn next_value<V: Deserialize<'de>>(&mut self) -> Result<V, Self::Error> {
                self.next_value_seed(PhantomData)
            }
            fn next_entry<K: Deserialize<'de>, V: Deserialize<'de>>(&mut self) -> Result<Option<(K, V)>, Self::Error> {
                match self.next_key::<K>()? {
                    Some(k) => Ok(Some((k, self.next_value::<V>()?))),
                    None => Ok(None),
                }
            }
        }

        pub trait EnumAccess<'de>: Sized {
            type Error: Error;
            type Variant: VariantAccess<'de, Error = Self::Error>;
            fn variant_seed<V: DeserializeSeed<'de>>(self, seed: V) -> Result<(V::Value, Self::Variant), Self::Error>;
            fn variant<V: Deserialize<'de>>(self) -> Result<(V, Self::Variant), Self::Error> {
                self.variant_seed(PhantomData)
            }
        }

        pub trait VariantAccess<'de>: Sized {
            type Error: Error;
            fn unit_variant(self) -> Result<(), Self::Error>;
            fn newtype_variant_seed<T: DeserializeSeed<'de>>(self, seed: T) -> Result<T::Value, Self::Error>;
            fn newtype_variant<T: Deserialize<'de>>(self) -> Result<T, Self::Error> {
                self.newtype_variant_seed(PhantomData)
            }
            fn tuple_variant<V: Visitor<'de>>(self, len: usize, visitor: V) -> Result<V::Value, Self::Error>;
            fn struct_variant<V: Visitor<'de>>(self, fields: &'static [&'static str], visitor: V) -> Result<V::Value, Self::Error>;
        }

        pub struct IgnoredAny;
        struct IgnoredVis;
        impl<'de> Visitor<'de> for IgnoredVis {
            type Value = IgnoredAny;
            fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result { f.write_str("anything") }
            fn visit_bool<E: Error>(self, _: bool) -> Result<IgnoredAny, E> { Ok(IgnoredAny) }
            fn visit_i64<E: Error>(self, _: i64) -> Result<IgnoredAny, E> { Ok(IgnoredAny) }
            fn visit_u64<E: Error>(self, _: u64) -> Result<IgnoredAny, E> { Ok(IgnoredAny) }
            fn visit_f64<E: Error>(self, _: f64) -> Result<IgnoredAny, E> { Ok(IgnoredAny) }
            fn visit_str<E: Error>(self, _: &str) -> Result<IgnoredAny, E> { Ok(IgnoredAny) }
            fn visit_unit<E: Error>(self) -> Result<IgnoredAny, E> { Ok(IgnoredAny) }
            fn visit_none<E: Error>(self) -> Result<IgnoredAny, E> { Ok(IgnoredAny) }
            fn visit_seq<A: SeqAccess<'de>>(self, mut seq: A) -> Result<IgnoredAny, A::Error> {
                while let Some(IgnoredAny) = seq.next_element::<IgnoredAny>()? {}
                Ok(IgnoredAny)
            }
            fn visit_map<A: MapAccess<'de>>(self, mut map: A) -> Result<IgnoredAny, A::Error> {
                while let Some((IgnoredAny, IgnoredAny)) = map.next_entry::<IgnoredAny, IgnoredAny>()? {}
                Ok(IgnoredAny)
            }
        }
        impl<'de> Deserialize<'de> for IgnoredAny {
            fn deserialize<D: Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
                d.deserialize_ignored_any(IgnoredVis)
            }
        }
    }

    pub trait Deserializer<'de>: Sized {
        type Error: de::Error;
        fn deserialize_any<V: de::Visitor<'de>>(self, visitor: V) -> Result<V::Value, Self::Error>;
        fn deserialize_bool<V: de::Visitor<'de>>(self, visitor: V) -> Result<V::Value, Self::Error>;
        fn deserialize_i8<V: de::Visitor<'de>>(self, visitor: V) -> Result<V::Value, Self::Error>;
        fn deserialize_i16<V: de::Visitor<'de>>(self, visitor: V) -> Result<V::Value, Self::Error>;
        fn deserialize_i32<V: de::Visitor<'de>>(self, visitor: V) -> Result<V::Value, Self::Error>;
        fn deserialize_i64<V: de::Visitor<'de>>(self, visitor: V) -> Result<V::Value, Self::Error>;
        fn deserialize_u8<V: de::Visitor<'de>>(self, visitor: V) -> Result<V::Value, Self::Error>;
        fn deserialize_u16<V: de::Visitor<'de>>(self, visitor: V) -> Result<V::Value, Self::Error>;
        fn deserialize_u32<V: de::Visitor<'de>>(self, visitor: V) -> Result<V::Value, Self::Error>;
        fn deserialize_u64<V: de::Visitor<'de>>(self, visitor: V) -> Result<V::Value, Self::Error>;
        fn deserialize_f32<V: de::Visitor<'de>>(self, visitor: V) -> Result<V::Value, Self::Error>;
        fn deserialize_f64<V: de::Visitor<'de>>(self, visitor: V) -> Result<V::Value, Self::Error>;
        fn deserialize_char<V: de::Visitor<'de>>(self, visitor: V) -> Result<V::Value, Self::Error>;
        fn deserialize_str<V: de::Visitor<'de>>(self, visitor: V) -> Result<V::Value, Self::Error>;
        fn deserialize_string<V: de::Visitor<'de>>(self, visitor: V) -> Result<V::Value, Self::Error>;
        fn deserialize_bytes<V: de::Visitor<'de>>(self, visitor: V) -> Result<V::Value, Self::Error>;
        fn deserialize_byte_buf<V: de::Visitor<'de>>(self, visitor: V) -> Result<V::Value, Self::Error>;
        fn deserialize_option<V: de::Visitor<'de>>(self, visitor: V) -> Result<V::Value, Self::Error>;
        fn deserialize_unit<V: de::Visitor<'de>>(self, visitor: V) -> Result<V::Value, Self::Error>;
        fn deserialize_unit_struct<V: de::Visitor<'de>>(self, name: &'static str, visitor: V) -> Result<V::Value, Self::Error>;
        fn deserialize_newtype_struct<V: de::Visitor<'de>>(self, name: &'static str, visitor: V) -> Result<V::Value, Self::Error>;
        fn deserialize_seq<V: de::Visitor<'de>>(self, visitor: V) -> Result<V::Value, Self::Error>;
        fn deserialize_tuple<V: de::Visitor<'de>>(self, len: usize, visitor: V) -> Result<V::Value, Self::Error>;
        fn deserialize_tuple_struct<V: de::Visitor<'de>>(self, name: &'static str, len: usize, visitor: V) -> Result<V::Value, Self::Error>;
        fn deserialize_map<V: de::Visitor<'de>>(self, visitor: V) -> Result<V::Value, Self::Error>;
        fn deserialize_struct<V: de::Visitor<'de>>(self, name: &'static str, fields: &'static [&'static str], visitor: V) -> Result<V::Value, Self::Error>;
        fn deserialize_enum<V: de::Visitor<'de>>(self, name: &'static str, variants: &'static [&'static str], visitor: V) -> Result<V::Value, Self::Error>;
        fn deserialize_identifier<V: de::Visitor<'de>>(self, visitor: V) -> Result<V::Value, Self::Error>;
        fn deserialize_ignored_any<V: de::Visitor<'de>>(self, visitor: V) -> Result<V::Value, Self::Error>;
    }

    impl Serialize for bool {
        fn serialize<S: Serializer>(&self, s: S) -> Result<S::Ok, S::Error> { s.serialize_bool(*self) }
    }
    impl Serialize for i32 {
        fn serialize<S: Serializer>(&self, s: S) -> Result<S::Ok, S::Error> { s.serialize_i32(*self) }
    }
    impl Serialize for i64 {
        fn serialize<S: Serializer>(&self, s: S) -> Result<S::Ok, S::Error> { s.serialize_i64(*self) }
    }
    impl Serialize for u32 {
        fn serialize<S: Serializer>(&self, s: S) -> Result<S::Ok, S::Error> { s.serialize_u32(*self) }
    }
    impl Serialize for u64 {
        fn serialize<S: Serializer>(&self, s: S) -> Result<S::Ok, S::Error> { s.serialize_u64(*self) }
    }
    impl Serialize for str {
        fn serialize<S: Serializer>(&self, s: S) -> Result<S::Ok, S::Error> { s.serialize_str(self) }
    }
    impl Serialize for &str {
        fn serialize<S: Serializer>(&self, s: S) -> Result<S::Ok, S::Error> { s.serialize_str(self) }
    }
    impl Serialize for String {
        fn serialize<S: Serializer>(&self, s: S) -> Result<S::Ok, S::Error> { s.serialize_str(self) }
    }
    impl<T: Serialize> Serialize for Option<T> {
        fn serialize<S: Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
            match self {
                Some(v) => s.serialize_some(v),
                None => s.serialize_none(),
            }
        }
    }
    impl<T: Serialize> Serialize for Vec<T> {
        fn serialize<S: Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
            let mut seq = s.serialize_seq(Some(self.len()))?;
            for item in self {
                <S::SerializeSeq as ser::SerializeSeq>::serialize_element(&mut seq, item)?;
            }
            <S::SerializeSeq as ser::SerializeSeq>::end(seq)
        }
    }

    impl<'de> Deserialize<'de> for bool {
        fn deserialize<D: Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
            struct BoolV;
            impl<'de> de::Visitor<'de> for BoolV {
                type Value = bool;
                fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result { f.write_str("bool") }
                fn visit_bool<E: de::Error>(self, v: bool) -> Result<bool, E> { Ok(v) }
            }
            d.deserialize_bool(BoolV)
        }
    }
    impl<'de> Deserialize<'de> for u32 {
        fn deserialize<D: Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
            struct U32V;
            impl<'de> de::Visitor<'de> for U32V {
                type Value = u32;
                fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result { f.write_str("u32") }
                fn visit_u64<E: de::Error>(self, v: u64) -> Result<u32, E> { Ok(v as u32) }
                fn visit_i64<E: de::Error>(self, v: i64) -> Result<u32, E> { Ok(v as u32) }
            }
            d.deserialize_u32(U32V)
        }
    }
    impl<'de> Deserialize<'de> for u64 {
        fn deserialize<D: Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
            struct U64V;
            impl<'de> de::Visitor<'de> for U64V {
                type Value = u64;
                fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result { f.write_str("u64") }
                fn visit_u64<E: de::Error>(self, v: u64) -> Result<u64, E> { Ok(v) }
                fn visit_i64<E: de::Error>(self, v: i64) -> Result<u64, E> { Ok(v as u64) }
            }
            d.deserialize_u64(U64V)
        }
    }
    impl<'de> Deserialize<'de> for i64 {
        fn deserialize<D: Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
            struct I64V;
            impl<'de> de::Visitor<'de> for I64V {
                type Value = i64;
                fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result { f.write_str("i64") }
                fn visit_i64<E: de::Error>(self, v: i64) -> Result<i64, E> { Ok(v) }
                fn visit_u64<E: de::Error>(self, v: u64) -> Result<i64, E> { Ok(v as i64) }
            }
            d.deserialize_i64(I64V)
        }
    }
    impl<'de> Deserialize<'de> for String {
        fn deserialize<D: Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
            struct StrV;
            impl<'de> de::Visitor<'de> for StrV {
                type Value = String;
                fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result { f.write_str("String") }
                fn visit_str<E: de::Error>(self, v: &str) -> Result<String, E> { Ok(String::from(v)) }
                fn visit_string<E: de::Error>(self, v: String) -> Result<String, E> { Ok(v) }
            }
            d.deserialize_string(StrV)
        }
    }
    impl<'de, T: Deserialize<'de>> Deserialize<'de> for Option<T> {
        fn deserialize<D: Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
            struct OptV<T>(core::marker::PhantomData<T>);
            impl<'de, T: Deserialize<'de>> de::Visitor<'de> for OptV<T> {
                type Value = Option<T>;
                fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result { f.write_str("option") }
                fn visit_none<E: de::Error>(self) -> Result<Option<T>, E> { Ok(None) }
                fn visit_unit<E: de::Error>(self) -> Result<Option<T>, E> { Ok(None) }
                fn visit_some<D2: Deserializer<'de>>(self, d2: D2) -> Result<Option<T>, D2::Error> {
                    Ok(Some(T::deserialize(d2)?))
                }
            }
            d.deserialize_option(OptV(core::marker::PhantomData))
        }
    }
    impl<'de, T: Deserialize<'de>> Deserialize<'de> for Vec<T> {
        fn deserialize<D: Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
            struct VecV<T>(core::marker::PhantomData<T>);
            impl<'de, T: Deserialize<'de>> de::Visitor<'de> for VecV<T> {
                type Value = Vec<T>;
                fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result { f.write_str("vec") }
                fn visit_seq<A: de::SeqAccess<'de>>(self, mut seq: A) -> Result<Vec<T>, A::Error> {
                    let mut out = Vec::new();
                    while let Some(v) = seq.next_element::<T>()? {
                        out.push(v);
                    }
                    Ok(out)
                }
            }
            d.deserialize_seq(VecV(core::marker::PhantomData))
        }
    }
}

mod mini_json {
    use crate::serde::{self, Deserialize, Deserializer, Serialize, Serializer};
    use core::fmt;

    #[derive(Debug, Clone, PartialEq, Eq)]
    pub struct JErr(pub String);
    impl fmt::Display for JErr {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result { f.write_str(&self.0) }
    }
    impl serde::ser::Error for JErr {
        fn custom<T: fmt::Display>(msg: T) -> Self { JErr(msg.to_string()) }
    }
    impl serde::de::Error for JErr {
        fn custom<T: fmt::Display>(msg: T) -> Self { JErr(msg.to_string()) }
    }

    pub struct JSer {
        pub out: String,
    }

    pub fn to_string<T: Serialize>(v: &T) -> Result<String, JErr> {
        let mut s = JSer { out: String::new() };
        v.serialize(&mut s)?;
        Ok(s.out)
    }

    pub struct SeqSer<'a> {
        ser: &'a mut JSer,
        first: bool,
        close: &'static str,
    }

    impl<'a> serde::ser::SerializeSeq for SeqSer<'a> {
        type Ok = ();
        type Error = JErr;
        fn serialize_element<T: ?Sized + Serialize>(&mut self, value: &T) -> Result<(), JErr> {
            if !self.first { self.ser.out.push(','); }
            self.first = false;
            value.serialize(&mut *self.ser)
        }
        fn end(self) -> Result<(), JErr> {
            self.ser.out.push_str(self.close);
            Ok(())
        }
    }
    impl<'a> serde::ser::SerializeTuple for SeqSer<'a> {
        type Ok = ();
        type Error = JErr;
        fn serialize_element<T: ?Sized + Serialize>(&mut self, value: &T) -> Result<(), JErr> {
            if !self.first { self.ser.out.push(','); }
            self.first = false;
            value.serialize(&mut *self.ser)
        }
        fn end(self) -> Result<(), JErr> {
            self.ser.out.push_str(self.close);
            Ok(())
        }
    }
    impl<'a> serde::ser::SerializeTupleStruct for SeqSer<'a> {
        type Ok = ();
        type Error = JErr;
        fn serialize_field<T: ?Sized + Serialize>(&mut self, value: &T) -> Result<(), JErr> {
            if !self.first { self.ser.out.push(','); }
            self.first = false;
            value.serialize(&mut *self.ser)
        }
        fn end(self) -> Result<(), JErr> {
            self.ser.out.push_str(self.close);
            Ok(())
        }
    }
    impl<'a> serde::ser::SerializeTupleVariant for SeqSer<'a> {
        type Ok = ();
        type Error = JErr;
        fn serialize_field<T: ?Sized + Serialize>(&mut self, value: &T) -> Result<(), JErr> {
            if !self.first { self.ser.out.push(','); }
            self.first = false;
            value.serialize(&mut *self.ser)
        }
        fn end(self) -> Result<(), JErr> {
            self.ser.out.push_str(self.close);
            Ok(())
        }
    }

    pub struct MapSer<'a> {
        ser: &'a mut JSer,
        first: bool,
        close: &'static str,
    }
    impl<'a> serde::ser::SerializeMap for MapSer<'a> {
        type Ok = ();
        type Error = JErr;
        fn serialize_key<T: ?Sized + Serialize>(&mut self, key: &T) -> Result<(), JErr> {
            if !self.first { self.ser.out.push(','); }
            self.first = false;
            key.serialize(&mut *self.ser)?;
            self.ser.out.push(':');
            Ok(())
        }
        fn serialize_value<T: ?Sized + Serialize>(&mut self, value: &T) -> Result<(), JErr> {
            value.serialize(&mut *self.ser)
        }
        fn end(self) -> Result<(), JErr> {
            self.ser.out.push_str(self.close);
            Ok(())
        }
    }
    impl<'a> serde::ser::SerializeStruct for MapSer<'a> {
        type Ok = ();
        type Error = JErr;
        fn serialize_field<T: ?Sized + Serialize>(&mut self, key: &'static str, value: &T) -> Result<(), JErr> {
            if !self.first { self.ser.out.push(','); }
            self.first = false;
            self.ser.out.push('"');
            self.ser.out.push_str(key);
            self.ser.out.push_str("\":");
            value.serialize(&mut *self.ser)
        }
        fn end(self) -> Result<(), JErr> {
            self.ser.out.push_str(self.close);
            Ok(())
        }
    }
    impl<'a> serde::ser::SerializeStructVariant for MapSer<'a> {
        type Ok = ();
        type Error = JErr;
        fn serialize_field<T: ?Sized + Serialize>(&mut self, key: &'static str, value: &T) -> Result<(), JErr> {
            if !self.first { self.ser.out.push(','); }
            self.first = false;
            self.ser.out.push('"');
            self.ser.out.push_str(key);
            self.ser.out.push_str("\":");
            value.serialize(&mut *self.ser)
        }
        fn end(self) -> Result<(), JErr> {
            self.ser.out.push_str(self.close);
            Ok(())
        }
    }

    impl<'a> Serializer for &'a mut JSer {
        type Ok = ();
        type Error = JErr;
        type SerializeSeq = SeqSer<'a>;
        type SerializeTuple = SeqSer<'a>;
        type SerializeTupleStruct = SeqSer<'a>;
        type SerializeTupleVariant = SeqSer<'a>;
        type SerializeMap = MapSer<'a>;
        type SerializeStruct = MapSer<'a>;
        type SerializeStructVariant = MapSer<'a>;

        fn serialize_bool(self, v: bool) -> Result<(), JErr> {
            self.out.push_str(if v { "true" } else { "false" });
            Ok(())
        }
        fn serialize_i8(self, v: i8) -> Result<(), JErr> { self.serialize_i64(v as i64) }
        fn serialize_i16(self, v: i16) -> Result<(), JErr> { self.serialize_i64(v as i64) }
        fn serialize_i32(self, v: i32) -> Result<(), JErr> { self.serialize_i64(v as i64) }
        fn serialize_i64(self, v: i64) -> Result<(), JErr> { self.out.push_str(&v.to_string()); Ok(()) }
        fn serialize_u8(self, v: u8) -> Result<(), JErr> { self.serialize_u64(v as u64) }
        fn serialize_u16(self, v: u16) -> Result<(), JErr> { self.serialize_u64(v as u64) }
        fn serialize_u32(self, v: u32) -> Result<(), JErr> { self.serialize_u64(v as u64) }
        fn serialize_u64(self, v: u64) -> Result<(), JErr> { self.out.push_str(&v.to_string()); Ok(()) }
        fn serialize_f32(self, v: f32) -> Result<(), JErr> { self.serialize_f64(v as f64) }
        fn serialize_f64(self, v: f64) -> Result<(), JErr> { self.out.push_str(&v.to_string()); Ok(()) }
        fn serialize_char(self, v: char) -> Result<(), JErr> { self.out.push('"'); self.out.push(v); self.out.push('"'); Ok(()) }
        fn serialize_str(self, v: &str) -> Result<(), JErr> { self.out.push('"'); self.out.push_str(v); self.out.push('"'); Ok(()) }
        fn serialize_bytes(self, _v: &[u8]) -> Result<(), JErr> { self.out.push_str("[]"); Ok(()) }
        fn serialize_none(self) -> Result<(), JErr> { self.out.push_str("null"); Ok(()) }
        fn serialize_some<T: ?Sized + Serialize>(self, value: &T) -> Result<(), JErr> { value.serialize(self) }
        fn serialize_unit(self) -> Result<(), JErr> { self.out.push_str("null"); Ok(()) }
        fn serialize_unit_struct(self, _: &'static str) -> Result<(), JErr> { self.out.push_str("null"); Ok(()) }
        fn serialize_unit_variant(self, _: &'static str, _: u32, variant: &'static str) -> Result<(), JErr> {
            self.serialize_str(variant)
        }
        fn serialize_newtype_struct<T: ?Sized + Serialize>(self, _: &'static str, value: &T) -> Result<(), JErr> {
            value.serialize(self)
        }
        fn serialize_newtype_variant<T: ?Sized + Serialize>(self, _: &'static str, _: u32, variant: &'static str, value: &T) -> Result<(), JErr> {
            self.out.push_str("{\"");
            self.out.push_str(variant);
            self.out.push_str("\":");
            value.serialize(&mut *self)?;
            self.out.push('}');
            Ok(())
        }
        fn serialize_seq(self, _: Option<usize>) -> Result<SeqSer<'a>, JErr> {
            self.out.push('[');
            Ok(SeqSer { ser: self, first: true, close: "]" })
        }
        fn serialize_tuple(self, _: usize) -> Result<SeqSer<'a>, JErr> { self.serialize_seq(None) }
        fn serialize_tuple_struct(self, _: &'static str, _: usize) -> Result<SeqSer<'a>, JErr> { self.serialize_seq(None) }
        fn serialize_tuple_variant(self, _: &'static str, _: u32, variant: &'static str, _: usize) -> Result<SeqSer<'a>, JErr> {
            self.out.push_str("{\"");
            self.out.push_str(variant);
            self.out.push_str("\":[");
            Ok(SeqSer { ser: self, first: true, close: "]}" })
        }
        fn serialize_map(self, _: Option<usize>) -> Result<MapSer<'a>, JErr> {
            self.out.push('{');
            Ok(MapSer { ser: self, first: true, close: "}" })
        }
        fn serialize_struct(self, _: &'static str, _: usize) -> Result<MapSer<'a>, JErr> { self.serialize_map(None) }
        fn serialize_struct_variant(self, _: &'static str, _: u32, variant: &'static str, _: usize) -> Result<MapSer<'a>, JErr> {
            self.out.push_str("{\"");
            self.out.push_str(variant);
            self.out.push_str("\":{");
            Ok(MapSer { ser: self, first: true, close: "}}" })
        }
    }

    pub struct JDe<'de> {
        input: &'de [u8],
        pos: usize,
    }

    pub fn from_str<'de, T: Deserialize<'de>>(s: &'de str) -> Result<T, JErr> {
        let mut de = JDe { input: s.as_bytes(), pos: 0 };
        T::deserialize(&mut de)
    }

    impl<'de> JDe<'de> {
        fn skip_ws(&mut self) {
            while self.pos < self.input.len() && matches!(self.input[self.pos], b' ' | b'\n' | b'\r' | b'\t') {
                self.pos += 1;
            }
        }
        fn peek(&mut self) -> Option<u8> {
            self.skip_ws();
            self.input.get(self.pos).copied()
        }
        fn parse_str_raw(&mut self) -> Result<String, JErr> {
            self.skip_ws();
            if self.peek() != Some(b'"') {
                return Err(JErr(String::from("expected quote")));
            }
            self.pos += 1;
            let start = self.pos;
            while self.pos < self.input.len() && self.input[self.pos] != b'"' {
                self.pos += 1;
            }
            let s = core::str::from_utf8(&self.input[start..self.pos]).map_err(|_| JErr(String::from("utf8")))?;
            let out = String::from(s);
            if self.pos < self.input.len() { self.pos += 1; }
            Ok(out)
        }
        fn parse_num_raw(&mut self) -> Result<(bool, i64, u64), JErr> {
            self.skip_ws();
            let neg = self.peek() == Some(b'-');
            if neg { self.pos += 1; }
            let start = self.pos;
            while self.pos < self.input.len() && self.input[self.pos].is_ascii_digit() {
                self.pos += 1;
            }
            let s = core::str::from_utf8(&self.input[start..self.pos]).map_err(|_| JErr(String::from("num")))?;
            if neg {
                let v = s.parse::<i64>().map_err(|_| JErr(String::from("i64")))?;
                Ok((true, -v, 0))
            } else {
                let v = s.parse::<u64>().map_err(|_| JErr(String::from("u64")))?;
                Ok((false, v as i64, v))
            }
        }
    }

    struct JSeq<'a, 'de> { de: &'a mut JDe<'de>, first: bool }
    impl<'a, 'de> serde::de::SeqAccess<'de> for JSeq<'a, 'de> {
        type Error = JErr;
        fn next_element_seed<T: serde::de::DeserializeSeed<'de>>(&mut self, seed: T) -> Result<Option<T::Value>, JErr> {
            if self.de.peek() == Some(b']') {
                self.de.pos += 1;
                return Ok(None);
            }
            if !self.first {
                if self.de.peek() == Some(b',') { self.de.pos += 1; }
            }
            self.first = false;
            Ok(Some(seed.deserialize(&mut *self.de)?))
        }
    }

    struct JMap<'a, 'de> { de: &'a mut JDe<'de>, first: bool }
    impl<'a, 'de> serde::de::MapAccess<'de> for JMap<'a, 'de> {
        type Error = JErr;
        fn next_key_seed<K: serde::de::DeserializeSeed<'de>>(&mut self, seed: K) -> Result<Option<K::Value>, JErr> {
            if self.de.peek() == Some(b'}') {
                self.de.pos += 1;
                return Ok(None);
            }
            if !self.first {
                if self.de.peek() == Some(b',') { self.de.pos += 1; }
            }
            self.first = false;
            Ok(Some(seed.deserialize(&mut *self.de)?))
        }
        fn next_value_seed<V: serde::de::DeserializeSeed<'de>>(&mut self, seed: V) -> Result<V::Value, JErr> {
            if self.de.peek() == Some(b':') { self.de.pos += 1; }
            seed.deserialize(&mut *self.de)
        }
    }

    struct JEnum<'a, 'de> { de: &'a mut JDe<'de>, braced: bool }
    impl<'a, 'de> serde::de::EnumAccess<'de> for JEnum<'a, 'de> {
        type Error = JErr;
        type Variant = JEnum<'a, 'de>;
        fn variant_seed<V: serde::de::DeserializeSeed<'de>>(self, seed: V) -> Result<(V::Value, Self::Variant), JErr> {
            let v = seed.deserialize(&mut *self.de)?;
            if self.braced && self.de.peek() == Some(b':') {
                self.de.pos += 1;
            }
            Ok((v, self))
        }
    }
    impl<'a, 'de> serde::de::VariantAccess<'de> for JEnum<'a, 'de> {
        type Error = JErr;
        fn unit_variant(self) -> Result<(), JErr> { Ok(()) }
        fn newtype_variant_seed<T: serde::de::DeserializeSeed<'de>>(self, seed: T) -> Result<T::Value, JErr> {
            let v = seed.deserialize(&mut *self.de)?;
            if self.braced && self.de.peek() == Some(b'}') { self.de.pos += 1; }
            Ok(v)
        }
        fn tuple_variant<V: serde::de::Visitor<'de>>(self, _: usize, visitor: V) -> Result<V::Value, JErr> {
            let v = self.de.deserialize_seq(visitor)?;
            if self.braced && self.de.peek() == Some(b'}') { self.de.pos += 1; }
            Ok(v)
        }
        fn struct_variant<V: serde::de::Visitor<'de>>(self, _: &'static [&'static str], visitor: V) -> Result<V::Value, JErr> {
            let v = self.de.deserialize_map(visitor)?;
            if self.braced && self.de.peek() == Some(b'}') { self.de.pos += 1; }
            Ok(v)
        }
    }

    impl<'a, 'de> Deserializer<'de> for &'a mut JDe<'de> {
        type Error = JErr;
        fn deserialize_any<V: serde::de::Visitor<'de>>(self, visitor: V) -> Result<V::Value, JErr> {
            match self.peek() {
                Some(b'n') => { self.pos += 4; visitor.visit_unit() }
                Some(b't') => { self.pos += 4; visitor.visit_bool(true) }
                Some(b'f') => { self.pos += 5; visitor.visit_bool(false) }
                Some(b'"') => { let s = self.parse_str_raw()?; visitor.visit_string(s) }
                Some(b'[') => { self.pos += 1; visitor.visit_seq(JSeq { de: self, first: true }) }
                Some(b'{') => { self.pos += 1; visitor.visit_map(JMap { de: self, first: true }) }
                Some(b'-') | Some(b'0'..=b'9') => {
                    let (neg, i, u) = self.parse_num_raw()?;
                    if neg { visitor.visit_i64(i) } else { visitor.visit_u64(u) }
                }
                _ => Err(JErr(String::from("unexpected token"))),
            }
        }
        fn deserialize_bool<V: serde::de::Visitor<'de>>(self, v: V) -> Result<V::Value, JErr> { self.deserialize_any(v) }
        fn deserialize_i8<V: serde::de::Visitor<'de>>(self, v: V) -> Result<V::Value, JErr> { self.deserialize_any(v) }
        fn deserialize_i16<V: serde::de::Visitor<'de>>(self, v: V) -> Result<V::Value, JErr> { self.deserialize_any(v) }
        fn deserialize_i32<V: serde::de::Visitor<'de>>(self, v: V) -> Result<V::Value, JErr> { self.deserialize_any(v) }
        fn deserialize_i64<V: serde::de::Visitor<'de>>(self, v: V) -> Result<V::Value, JErr> { self.deserialize_any(v) }
        fn deserialize_u8<V: serde::de::Visitor<'de>>(self, v: V) -> Result<V::Value, JErr> { self.deserialize_any(v) }
        fn deserialize_u16<V: serde::de::Visitor<'de>>(self, v: V) -> Result<V::Value, JErr> { self.deserialize_any(v) }
        fn deserialize_u32<V: serde::de::Visitor<'de>>(self, v: V) -> Result<V::Value, JErr> { self.deserialize_any(v) }
        fn deserialize_u64<V: serde::de::Visitor<'de>>(self, v: V) -> Result<V::Value, JErr> { self.deserialize_any(v) }
        fn deserialize_f32<V: serde::de::Visitor<'de>>(self, v: V) -> Result<V::Value, JErr> { self.deserialize_any(v) }
        fn deserialize_f64<V: serde::de::Visitor<'de>>(self, v: V) -> Result<V::Value, JErr> { self.deserialize_any(v) }
        fn deserialize_char<V: serde::de::Visitor<'de>>(self, v: V) -> Result<V::Value, JErr> { self.deserialize_any(v) }
        fn deserialize_str<V: serde::de::Visitor<'de>>(self, v: V) -> Result<V::Value, JErr> { self.deserialize_any(v) }
        fn deserialize_string<V: serde::de::Visitor<'de>>(self, v: V) -> Result<V::Value, JErr> { self.deserialize_any(v) }
        fn deserialize_bytes<V: serde::de::Visitor<'de>>(self, v: V) -> Result<V::Value, JErr> { self.deserialize_any(v) }
        fn deserialize_byte_buf<V: serde::de::Visitor<'de>>(self, v: V) -> Result<V::Value, JErr> { self.deserialize_any(v) }
        fn deserialize_option<V: serde::de::Visitor<'de>>(self, visitor: V) -> Result<V::Value, JErr> {
            if self.peek() == Some(b'n') {
                self.pos += 4;
                visitor.visit_none()
            } else {
                visitor.visit_some(self)
            }
        }
        fn deserialize_unit<V: serde::de::Visitor<'de>>(self, v: V) -> Result<V::Value, JErr> { self.deserialize_any(v) }
        fn deserialize_unit_struct<V: serde::de::Visitor<'de>>(self, _: &'static str, v: V) -> Result<V::Value, JErr> { self.deserialize_any(v) }
        fn deserialize_newtype_struct<V: serde::de::Visitor<'de>>(self, _: &'static str, v: V) -> Result<V::Value, JErr> { v.visit_newtype_struct(self) }
        fn deserialize_seq<V: serde::de::Visitor<'de>>(self, v: V) -> Result<V::Value, JErr> { self.deserialize_any(v) }
        fn deserialize_tuple<V: serde::de::Visitor<'de>>(self, _: usize, v: V) -> Result<V::Value, JErr> { self.deserialize_any(v) }
        fn deserialize_tuple_struct<V: serde::de::Visitor<'de>>(self, _: &'static str, _: usize, v: V) -> Result<V::Value, JErr> { self.deserialize_any(v) }
        fn deserialize_map<V: serde::de::Visitor<'de>>(self, v: V) -> Result<V::Value, JErr> { self.deserialize_any(v) }
        fn deserialize_struct<V: serde::de::Visitor<'de>>(self, _: &'static str, _: &'static [&'static str], v: V) -> Result<V::Value, JErr> { self.deserialize_any(v) }
        fn deserialize_enum<V: serde::de::Visitor<'de>>(self, _: &'static str, _: &'static [&'static str], visitor: V) -> Result<V::Value, JErr> {
            if self.peek() == Some(b'{') {
                self.pos += 1;
                visitor.visit_enum(JEnum { de: self, braced: true })
            } else {
                visitor.visit_enum(JEnum { de: self, braced: false })
            }
        }
        fn deserialize_identifier<V: serde::de::Visitor<'de>>(self, v: V) -> Result<V::Value, JErr> { self.deserialize_any(v) }
        fn deserialize_ignored_any<V: serde::de::Visitor<'de>>(self, v: V) -> Result<V::Value, JErr> { self.deserialize_any(v) }
    }
}

fn default_port() -> u32 { 8080 }

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
struct Config {
    host_name: String,
    #[serde(default = "default_port")]
    server_port: u32,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    api_key: Option<String>,
    #[serde(rename = "v", alias = "ver")]
    version: u32,
    #[serde(skip)]
    internal_tag: u32,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(transparent)]
struct UserId(u64);

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
enum Mode {
    FastPath,
    #[serde(rename = "std", alias = "default-mode")]
    Standard,
    #[serde(other)]
    Unknown,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
enum Event {
    Ping,
    UserJoined {
        user_id: UserId,
        #[serde(default)]
        admin: bool,
    },
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "t", content = "c", rename_all = "camelCase")]
enum Packet {
    Ack,
    Data(u64),
    Pair { left: u32, right: u32 },
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(untagged)]
enum StringOrNum {
    Num(u64),
    Text(String),
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
struct Extra {
    extra_flag: bool,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
struct Envelope<T> {
    id: u32,
    payload: T,
    #[serde(flatten)]
    extra: Extra,
}

mod custom_u64_str {
    use crate::serde::{self, Deserialize, Deserializer, Serialize, Serializer};
    pub fn serialize<S: Serializer>(v: &u64, s: S) -> Result<S::Ok, S::Error> {
        let txt = v.to_string();
        txt.serialize(s)
    }
    pub fn deserialize<'de, D: Deserializer<'de>>(d: D) -> Result<u64, D::Error> {
        let txt = String::deserialize(d)?;
        txt.parse::<u64>().map_err(|_| <D::Error as serde::de::Error>::custom("bad u64"))
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
struct UnitMarker;

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
struct Coords(u32, String);

#[derive(Debug, Clone, PartialEq, Eq, Default, Serialize, Deserialize)]
#[serde(default, crate = "crate::serde")]
struct WithRecord {
    #[serde(with = "custom_u64_str")]
    amount: u64,
    #[serde(skip_serializing)]
    secret: String,
    #[serde(skip_deserializing)]
    computed: u32,
}

fn main() {
    let cfg = Config {
        host_name: String::from("localhost"),
        server_port: 9000,
        api_key: None,
        version: 2,
        internal_tag: 77,
    };
    let j = mini_json::to_string(&cfg).unwrap();
    assert_eq!(j, r#"{"hostName":"localhost","serverPort":9000,"v":2}"#);
    let parsed: Config = mini_json::from_str(r#"{"hostName":"box","ver":3}"#).unwrap();
    assert_eq!(parsed.host_name, "box");
    assert_eq!(parsed.server_port, 8080);
    assert_eq!(parsed.api_key, None);
    assert_eq!(parsed.version, 3);
    assert_eq!(parsed.internal_tag, 0);
    assert!(mini_json::from_str::<Config>(r#"{"hostName":"x","v":1,"bogus":true}"#).is_err());

    let uid = UserId(42);
    assert_eq!(mini_json::to_string(&uid).unwrap(), "42");
    assert_eq!(mini_json::from_str::<UserId>("42").unwrap(), uid);

    assert_eq!(mini_json::to_string(&Mode::FastPath).unwrap(), r#""fast-path""#);
    assert_eq!(mini_json::from_str::<Mode>(r#""fast-path""#).unwrap(), Mode::FastPath);
    assert_eq!(mini_json::from_str::<Mode>(r#""default-mode""#).unwrap(), Mode::Standard);
    assert_eq!(mini_json::from_str::<Mode>(r#""future-mode""#).unwrap(), Mode::Unknown);

    let ev = Event::UserJoined { user_id: UserId(7), admin: true };
    let ev_json = mini_json::to_string(&ev).unwrap();
    assert_eq!(ev_json, r#"{"kind":"user_joined","user_id":7,"admin":true}"#);
    assert_eq!(mini_json::from_str::<Event>(&ev_json).unwrap(), ev);
    assert_eq!(mini_json::from_str::<Event>(r#"{"user_id":9,"kind":"user_joined"}"#).unwrap(), Event::UserJoined { user_id: UserId(9), admin: false });
    assert_eq!(mini_json::from_str::<Event>(r#"{"kind":"ping"}"#).unwrap(), Event::Ping);

    let pkt = Packet::Pair { left: 1, right: 2 };
    let pkt_json = mini_json::to_string(&pkt).unwrap();
    assert_eq!(pkt_json, r#"{"t":"pair","c":{"left":1,"right":2}}"#);
    assert_eq!(mini_json::from_str::<Packet>(&pkt_json).unwrap(), pkt);
    assert_eq!(mini_json::from_str::<Packet>(r#"{"c":99,"t":"data"}"#).unwrap(), Packet::Data(99));
    assert_eq!(mini_json::from_str::<Packet>(r#"{"t":"ack"}"#).unwrap(), Packet::Ack);

    assert_eq!(mini_json::to_string(&StringOrNum::Num(12)).unwrap(), "12");
    assert_eq!(mini_json::from_str::<StringOrNum>("12").unwrap(), StringOrNum::Num(12));
    assert_eq!(mini_json::from_str::<StringOrNum>(r#""hi""#).unwrap(), StringOrNum::Text(String::from("hi")));

    let env_v = Envelope {
        id: 5,
        payload: String::from("ok"),
        extra: Extra { extra_flag: true },
    };
    let env_j = mini_json::to_string(&env_v).unwrap();
    assert_eq!(env_j, r#"{"id":5,"payload":"ok","extra_flag":true}"#);
    assert_eq!(mini_json::from_str::<Envelope<String>>(&env_j).unwrap(), env_v);


    assert_eq!(mini_json::to_string(&UnitMarker).unwrap(), "null");
    assert_eq!(mini_json::from_str::<UnitMarker>("null").unwrap(), UnitMarker);

    let coords = Coords(10, String::from("xy"));
    let cj = mini_json::to_string(&coords).unwrap();
    assert_eq!(cj, r#"[10,"xy"]"#);
    assert_eq!(mini_json::from_str::<Coords>(&cj).unwrap(), coords);

    let wr = WithRecord { amount: 12345, secret: String::from("hidden"), computed: 9 };
    let wj = mini_json::to_string(&wr).unwrap();
    assert_eq!(wj, r#"{"amount":"12345","computed":9}"#);
    let wr2: WithRecord = mini_json::from_str(r#"{"amount":"678","secret":"in","computed":55}"#).unwrap();
    assert_eq!(wr2.amount, 678);
    assert_eq!(wr2.secret, "in");
    assert_eq!(wr2.computed, 0);
    let wr_def: WithRecord = mini_json::from_str(r#"{}"#).unwrap();
    assert_eq!(wr_def.amount, 0);

    println!("c51-derive-serde-ok");
}
