// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src"
// RUN: printf '[package]\nname="serde_remote"\nversion="0.1.0"\nedition="2021"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: sed -i 's/Result<Message, D::Error>/Result<Mirror, D::Error>/' "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && not env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1 2>&1 | %FileCheck "%s"
// CHECK: mismatched types

pub mod serde {
    pub trait Deserialize<'de>: Sized {
        fn deserialize<D: Deserializer<'de>>(d: D) -> Result<Self, D::Error>;
    }

    pub trait Deserializer<'de>: Sized {
        type Error: de::Error;
        fn deserialize_identifier<V: de::Visitor<'de>>(self, visitor: V) -> Result<V::Value, Self::Error>;
        fn deserialize_enum<V: de::Visitor<'de>>(self, name: &str, variants: &[&str], visitor: V) -> Result<V::Value, Self::Error>;
    }

    pub mod de {
        pub trait Error: Sized {
            fn unknown_variant(value: &str, variants: &[&str]) -> Self;
        }
        pub trait DeserializeSeed<'de> {}
        pub trait SeqAccess<'de> {}
        pub trait MapAccess<'de> {}
        pub trait Visitor<'de>: Sized {
            type Value;
            fn expecting(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result;
            fn visit_str<E: Error>(self, _: &str) -> Result<Self::Value, E> { loop {} }
            fn visit_enum<A: EnumAccess<'de>>(self, _: A) -> Result<Self::Value, A::Error> { loop {} }
        }
        pub trait EnumAccess<'de>: Sized {
            type Error: Error;
            type Variant: VariantAccess<'de, Error = Self::Error>;
            fn variant<T: super::Deserialize<'de>>(self) -> Result<(T, Self::Variant), Self::Error>;
        }
        pub trait VariantAccess<'de>: Sized {
            type Error: Error;
            fn unit_variant(self) -> Result<(), Self::Error>;
        }
    }
}

use serde::{Deserialize, Deserializer};

pub enum Message {
    Data,
    Other,
}

#[derive(Deserialize)]
#[serde(remote = "Message", rename_all = "snake_case")]
pub enum Mirror {
    Data,
}

pub fn decode<'de, D: Deserializer<'de>>(d: D) -> Result<Message, D::Error> {
    Mirror::deserialize(d)
}
