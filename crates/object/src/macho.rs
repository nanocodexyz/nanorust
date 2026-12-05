use crate::{Object, ObjectError, RelocKind};

pub(crate) fn arm64_type(kind: RelocKind) -> Option<u32> {
    Some(match kind {
        RelocKind::Abs64 => 0,
        RelocKind::A64Call26 | RelocKind::A64Jump26 => 2,
        RelocKind::A64AdrPage21 => 3,
        RelocKind::A64AddLo12
        | RelocKind::A64Ldst8Lo12
        | RelocKind::A64Ldst16Lo12
        | RelocKind::A64Ldst32Lo12
        | RelocKind::A64Ldst64Lo12
        | RelocKind::A64Ldst128Lo12 => 4,
        RelocKind::A64GotPage21 => 5,
        RelocKind::A64GotLo12 => 6,
        RelocKind::A64TlvPage21 => 8,
        RelocKind::A64TlvLo12 => 9,
        _ => return None,
    })
}

pub(crate) fn write(object: &Object) -> Result<Vec<u8>, ObjectError> {
    Err(ObjectError::Unsupported {
        target: object.target,
        what: "Mach-O writer".to_string(),
    })
}
