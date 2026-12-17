macro_rules! named_enum {
    ($name:ident { $($variant:ident = $text:literal),* $(,)? }) => {
        #[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
        pub enum $name {
            $($variant),*
        }

        impl $name {
            pub const ALL: &'static [$name] = &[$($name::$variant),*];

            pub fn name(self) -> &'static str {
                match self {
                    $($name::$variant => $text),*
                }
            }

            pub fn from_name(text: &str) -> Option<$name> {
                match text {
                    $($text => Some($name::$variant),)*
                    _ => None,
                }
            }
        }

        impl std::fmt::Display for $name {
            fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
                f.write_str(self.name())
            }
        }
    };
}

pub(crate) use named_enum;

named_enum!(Type {
    I8 = "i8",
    I16 = "i16",
    I32 = "i32",
    I64 = "i64",
    I128 = "i128",
    F32 = "f32",
    F64 = "f64",
    Ptr = "ptr",
    V128 = "v128",
});

impl Type {
    pub const POINTER_BYTES: u32 = 8;

    #[inline(always)]
    pub fn bytes(self) -> u32 {
        match self {
            Type::I8 => 1,
            Type::I16 => 2,
            Type::I32 | Type::F32 => 4,
            Type::I64 | Type::F64 => 8,
            Type::I128 | Type::V128 => 16,
            Type::Ptr => Type::POINTER_BYTES,
        }
    }

    #[inline(always)]
    pub fn bits(self) -> u32 {
        self.bytes() * 8
    }

    #[inline(always)]
    pub fn is_float(self) -> bool {
        matches!(self, Type::F32 | Type::F64)
    }

    #[inline(always)]
    pub fn is_int(self) -> bool {
        !self.is_float() && !self.is_vector()
    }

    #[inline(always)]
    pub fn is_vector(self) -> bool {
        self == Type::V128
    }

    #[inline(always)]
    pub fn mask(self) -> u128 {
        match self {
            Type::I8 => 0xff,
            Type::I16 => 0xffff,
            Type::I32 | Type::F32 => 0xffff_ffff,
            Type::I64 | Type::F64 | Type::Ptr => 0xffff_ffff_ffff_ffff,
            Type::I128 | Type::V128 => u128::MAX,
        }
    }

    pub fn sign_extend(self, value: u128) -> i128 {
        let bits = self.bits();
        if bits == 128 {
            return value as i128;
        }
        let shift = 128 - bits;
        ((value << shift) as i128) >> shift
    }

    pub fn int_of_bytes(bytes: u32) -> Option<Type> {
        match bytes {
            1 => Some(Type::I8),
            2 => Some(Type::I16),
            4 => Some(Type::I32),
            8 => Some(Type::I64),
            16 => Some(Type::I128),
            _ => None,
        }
    }
}
