import RegScript.ReleaseControl
import RegScript.Nano.Encoding.Bytes
import RegScript.Nano.Address
import RegScript.Nano.Encoding.Compact
import RegScript.Nano.Arithmetic
import RegScript.CPolicyFrame

namespace RegScript.NanoBase.Framing

open Arithmetic

/-- A cursor can inspect at most the requested prefix. Even a hostile
length can only allocate the bytes already present in the input. -/
def span (n : Nat) (wire : Bytes) : Option (Bytes × Bytes) :=
  let field := wire.take n
  if lt field.length n then none else some (field, wire.drop n)

theorem span_eq : span = Wire.span := by
  funext n wire
  have enough : (wire.take n).length ≤ n := by simp [Nat.min_le_left]
  by_cases ok : (wire.take n).length = n
  · simp only [span, Wire.span, lt_eq, ok, Nat.lt_irrefl, decide_false, Bool.false_eq_true, if_false, if_true]
  · have small : (wire.take n).length < n := by omega
    simp only [span, Wire.span, lt_eq, small, ok, decide_true, if_true, if_false]

private def fixed (n : Nat) (wire : Bytes) : Option Wire.Frame := do
  let (args, rest) ← span n wire
  return .op args rest

private theorem fixed_eq : fixed = Wire.fixed := by
  funext n bytes
  simp only [fixed, Wire.fixed, span_eq]

private def vector (n : Nat) (wire : Bytes) : Option Wire.Frame := do
  let some count := wire[n]? | none
  fixed (add (add n 1) count.toNat) wire

private theorem vector_eq : vector = Wire.vector := by
  funext n wire
  simp only [vector, Wire.vector, fixed_eq, add_eq]
  cases wire[n]? <;> rfl

private def compactWidth (v : Nat) :=
  if lt v 253 then 1 else if lt v 65536 then 3 else if lt v 4294967296 then 5 else 9

private theorem compactWidth_eq : compactWidth = Wire.compactWidth := by
  funext n
  simp [compactWidth, Wire.compactWidth]

private def framed (shape : Nat) (k : UInt8) (args : Bytes) : Option Wire.Frame :=
  let wire := k :: args
  match shape with
  | 4 => do
    let (n, _) ← Compact.read args
    fixed (add (add 1 (compactWidth n)) n) wire
  | 5 => do
    let cond :: sizes := args | none
    let (t, sizes) ← Compact.read sizes
    let (f, bodies) ← Compact.read sizes
    let (yes, rest) ← span t bodies
    let (no, rest) ← span f rest
    return .branch cond (add (add 3 (compactWidth t)) (compactWidth f)) yes no rest
  | 6 => do
    let width :: desc := args | none
    if !byteEq width 0 then fixed (add 2 (mul 6 width.toNat)) wire
    else
      let (id, _) ← Compact.read desc
      if lt 1 id then return .success
      fixed (add 2 (compactWidth id)) wire
  | 8 => some .success
  | n => fixed (add 1 n) wire

private theorem framed_eq (shape : Nat) (k : UInt8) (args : Bytes) :
    framed shape k args = Wire.CPolicyFrame.framed shape k args := by
  unfold framed Wire.CPolicyFrame.framed
  split <;> simp only [fixed_eq, span_eq, Compact.read_eq, add_eq, mul_eq, compactWidth_eq,
    byteEq_eq, lt_eq, decide_eq_true_eq] <;> first | rfl | skip

private def opcodeBit (i : Fin 8) : Fin 18 := ⟨i,by omega⟩

private def policyClass (kind : UInt8) : Body 18 :=
  let shape := (Wire.CPolicyFrame.format kind).toNat
  let fmt : Fin 18 := ⟨8+shape%9, by omega⟩
  .seq (.literal fmt true) (.literal 17 (Wire.CPolicyFrame.requiresZero kind))

/-- The fixed table is generated once from the release's byte alphabet.
Bits 8–16 select one of the nine framing classes; bit 17 records the
zero-destination restriction. No entry depends on a transaction. -/
private def policyTable : Body 18 :=
  select (byteBits opcodeBit) 0 (fun n => policyClass n.toUInt8)

private def opcode (k : UInt8) : NanoBase.Frame 18 := fun i =>
  if i.val < 8 then k.toBitVec.getLsbD i.val else false

private def result (frame : NanoBase.Frame 18) : Nat × Bool :=
  let tag := (List.finRange 9).find? (fun i => frame ⟨8+i.val,by omega⟩)
  (tag.map Fin.val |>.getD 8, frame 17)

private def classify (k : UInt8) : Nat × Bool :=
  ((run policyTable (opcode k)).map result).getD (8,false)

private theorem classify_eq (k : UInt8) :
    classify k = ((Wire.CPolicyFrame.format k).toNat, Wire.CPolicyFrame.requiresZero k) := by
  have selectKind : run policyTable (opcode k) = run (policyClass k.toNat.toUInt8) (opcode k) := by
    apply select_byte opcodeBit _ k
    intro i
    simp [opcodeBit,opcode]
  have table : ∀ i : Fin 256, ((run (policyClass i.val.toUInt8) (opcode i.val.toUInt8)).map result).getD (8,false) =
      ((Wire.CPolicyFrame.format i.val.toUInt8).toNat, Wire.CPolicyFrame.requiresZero i.val.toUInt8) := by decide +kernel
  unfold classify
  rw [selectKind]
  simpa using table k.toFin

def policy (h k : UInt8) (args : Bytes) : Option Wire.Frame :=
  if let some form := ReleaseSliceFields.policyForm k then ReleaseSliceFields.frame form [k] args else
  if ReleaseProduct.handles k then fixed (ReleaseProduct.width k) (k::args) else
  if !lt k.toNat 0x2a && !lt 0x2e k.toNat then
    let n := if !lt 0x2b k.toNat then 1 else if byteEq k 0x2c then 2 else 3
    fixed n (k::args)
  else
    let (shape, zero) := classify k
    if !byteEq h 0xb0 && zero then some .success else framed shape k args

theorem policy_eq : policy = ReleaseControl.policy := by
  funext h k args
  cases form : ReleaseSliceFields.policyForm k <;> simp [policy, form, classify_eq, ReleaseControl.policy, Wire.CPolicyFrame.frame_eq, framed_eq, fixed_eq,
    byteEq_eq, show k = 0x2c ↔ k.toNat = 0x2c from UInt8.toNat_inj.symm]

def ordinary (header : UInt8) (wire : Bytes) : Option Wire.Frame := do
  let family := header.toNat >>> 4
  match family with
  | 0 | 13 => fixed 1 wire
  | 1 => vector 1 wire
  | 2 | 8 | 15 => return .success
  | 3 | 4 | 9 => fixed 4 wire
  | 5 =>
    if !byteEq header 0x50 then return .success
    let count :: length :: tail := wire | none
    let (body, rest) ← span length.toNat tail
    return .loop count body rest
  | 6 => vector 0 wire
  | 7 => fixed 5 wire
  | 10 => fixed 3 wire
  | 11 => none
  | 12 =>
    if byteEq header 0xcf then return .success
    let rhs :: tail := wire | none
    if !byteEq rhs 0xff then fixed 1 wire
    else
      let n :: _ := tail | none
      fixed (add 2 n.toNat) wire
  | 14 => vector 4 wire
  | _ => none

theorem ordinary_eq (h : UInt8) (wire : Bytes) (nonpolicy : h.toNat / 16 ≠ 11) :
    ordinary h wire = Wire.frame h wire := by
  simp only [ordinary, Wire.frame, Nat.shiftRight_eq_div_pow, fixed_eq, vector_eq, span_eq, byteEq_eq,
    add_eq, beq_iff_eq, bne_iff_ne, Bool.not_eq_eq_eq_not, Bool.not_true, beq_eq_false_iff_ne]
  rw [show 2^4 = 16 by decide]
  generalize h.toNat / 16 = family at *
  split <;> simp_all <;> repeat' (first | rfl | split)

end RegScript.NanoBase.Framing
