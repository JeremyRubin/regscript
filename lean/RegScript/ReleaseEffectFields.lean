import RegScript.Wire

namespace RegScript.ReleaseEffectFields

/-- Packed control effects have no destination or policy-kind byte. -/
def kind (header : UInt8) : Option UInt8 :=
  match header with
  | 0x52 => some 0x13
  | 0x55 => some 0x23
  | 0x56 => some 0x11
  | 0x57 => some 0x12
  | 0x58 => some 0x1c
  | 0x59 => some 0x1d
  | _ => none

def frame (op : UInt8) (tail : Bytes) : Option Wire.Frame := do
  if op ≠ 0x23 then return ← Wire.fixed 1 tail
  let width :: rest := tail | none
  if width ≠ 0 then return ← Wire.fixed (1+6*width.toNat) tail
  let (id, _) ← VM.readCompact rest
  if id > 1 then return .success
  Wire.fixed (1+Wire.compactWidth id) tail

def control (header : UInt8) (tail : Bytes) : Option Wire.Frame :=
  match kind header with
  | none => some .success
  | some op => frame op tail
example (tail : Bytes) : control 0x5a tail = some .success := rfl
example (tail : Bytes) : control 0x5b tail = some .success := rfl
example : frame 0x13 [0xf0,0x52] = some (.op [0xf0] [0x52]) := rfl
example : frame 0x12 [] = none := rfl
example : frame 0x23 [0,1,0x52] = some (.op [0,1] [0x52]) := rfl
example : frame 0x23 [0,2] = some .success := rfl
example : frame 0x23 [1,1,2,3,4,5] = none := rfl
example : frame 0x23 [1,1,2,3,4,5,6,0x52] = some (.op [1,1,2,3,4,5,6] [0x52]) := rfl

end RegScript.ReleaseEffectFields
