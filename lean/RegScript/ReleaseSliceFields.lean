import RegScript.Wire

namespace RegScript.ReleaseSliceFields

abbrev Bytes := List UInt8

inductive Form where
  | short
  | scalar
  | program (indexed : Bool)
deriving DecidableEq, Repr

def policyForm : UInt8 → Option Form
  | 0 => some .scalar
  | 0x16 => some (.program false)
  | 0x17 => some (.program true)
  | _ => none

def size : Form → Nat
  | .short => 3
  | _ => 4

structure Fields where
  start : Nat
  length : Nat
  width : Nat
  selector : UInt8
  program : Bool
  indexed : Bool
  bytes : Bool
deriving DecidableEq, Repr

def inferred (flags length : Nat) :=
  if flags ≥ 128 then length else max 1 ((length+7)/8)

private def scalar (short : Bool) (flags start length : UInt8) (out : Nat) : Fields :=
  ⟨start.toNat, length.toNat, out, flags &&& (if short then 15 else 63),
    short && (flags == 0x8f || flags == 0xcf), flags &&& 64 != 0, flags ≥ 128⟩

/-- Decode just the operand bytes. Minimality is structural. Zero widths,
invalid selectors, missing ordinals and out-of-bounds reads fail at execution. -/
def decode : Form → Bytes → Option Fields
  | .short, [f,s,n] => do
    let usual := inferred f.toNat n.toNat
    let code := f.toNat / 16 % 4
    let width := if code = 0 then usual else 2^code
    guard (code = 0 ∨ width ≠ usual)
    return scalar true f s n width
  | .scalar, [f,s,n,w] => do
    let out := w.toNat
    guard (f.toNat % 64 ≥ 15 ∨
      (out ≠ inferred f.toNat n.toNat ∧ out ≠ 2 ∧ out ≠ 4 ∧ out ≠ 8))
    return scalar false f s n out
  | .program indexed, [a,b,c,d] => do
    let field := ((a.toNat*256 + b.toNat)*256 + c.toNat)*256 + d.toNat
    let start := field / 1024
    let length := field % 1024
    guard (255 < start ∨ 255 < length)
    return ⟨start,length,length,0,true,indexed,true⟩
  | _, _ => none

def frame (form : Form) (prefixBytes wire : Bytes) : Option Wire.Frame := do
  let (args,rest) ← Wire.span (size form) wire
  let _ ← decode form args
  return .op (prefixBytes ++ args) rest

theorem scan_eq (form : Form) (pre wire : Bytes) :
    frame form pre wire = if size form ≤ wire.length then
      if (decode form (wire.take (size form))).isSome then
        some (.op (pre ++ wire.take (size form)) (wire.drop (size form)))
      else none
    else none := by
  by_cases fits : size form ≤ wire.length
  · simp only [frame,Wire.span,List.length_take,Nat.min_eq_left fits,fits,if_true,bind,Option.bind_some]
    cases decode form (wire.take (size form)) <;> rfl
  · simp [frame,Wire.span,fits,show min (size form) wire.length ≠ size form by omega]

theorem operands {form : Form} {pre wire : Bytes} {f : Wire.Frame}
    (hit : frame form pre wire = some f) :
    ∃ args rest fields, f = .op (pre ++ args) rest ∧ wire = args ++ rest ∧
      args.length = size form ∧ decode form args = some fields := by
  rw [scan_eq] at hit
  split at hit <;> try contradiction
  rename_i fits
  split at hit <;> try contradiction
  rename_i valid
  cases hit
  obtain ⟨fields,ok⟩ := Option.isSome_iff_exists.mp valid
  exact ⟨_,_,fields,rfl,(List.take_append_drop _ _).symm,by simp [fits],ok⟩

/-- The two immediates recover exactly the high 22 and low 10 bits,
before adding any ordinal offset. -/
theorem program_eq (indexed : Bool) (a b c d : UInt8) :
    let start := a.toNat*16384 + b.toNat*64 + c.toNat/4
    let len := c.toNat%4*256 + d.toNat
    decode (.program indexed) [a,b,c,d] =
      if 255 < start ∨ 255 < len then some ⟨start,len,len,0,true,indexed,true⟩ else none := by
  have := d.toNat_lt
  let field := ((a.toNat*256+b.toNat)*256+c.toNat)*256+d.toNat
  have hi : field / 1024 = a.toNat*16384 + b.toNat*64 + c.toNat/4 := by unfold field; omega
  have lo : field % 1024 = c.toNat%4*256 + d.toNat := by unfold field; omega
  unfold field at hi lo
  simp only [decode,hi,lo,guard]
  split <;> rfl

/-- Every long-form immediate pair fits exactly, including values whose
source range or output width will later fail at execution. -/
theorem program_roundtrip (indexed : Bool) (start len : Nat)
    (offset : start < 2^22) (width : len < 1024) (long : 255 < start ∨ 255 < len) :
    decode (.program indexed) [(start/16384).toUInt8,(start/64).toUInt8,
      (start%64*4 + len/256).toUInt8,len.toUInt8] =
      some ⟨start,len,len,0,true,indexed,true⟩ := by
  rw [program_eq]
  have split : start%64*4 + len/256 < 256 := by omega
  have byte (n : Nat) : n.toUInt8.toNat = n%256 := rfl
  simp only [byte,Nat.mod_eq_of_lt split]
  have hi : start/16384%256*16384 + start/64%256*64 + (start%64*4+len/256)/4 = start := by omega
  have lo : (start%64*4+len/256)%4*256 + len%256 = len := by
    rw [Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt (by omega : len/256 < 4)]
    rw [Nat.mul_comm, Nat.div_add_mod]
  rw [hi,lo,if_pos long]

#guard decode .short [0x8f,0,5] == some ⟨0,5,5,15,true,false,true⟩
#guard decode .short [0x90,0,2] == none
#guard decode .scalar [0,0,0,1] == none
#guard decode .scalar [0x10,0,0,1] == some ⟨0,0,1,16,false,false,false⟩
#guard decode (.program true) [0,0,0x15,4] == some ⟨5,260,260,0,true,true,true⟩
#guard decode (.program false) [0,4,2,8] == some ⟨256,520,520,0,true,false,true⟩
#guard decode (.program false) [0,3,0xfc,255] == none

end RegScript.ReleaseSliceFields
