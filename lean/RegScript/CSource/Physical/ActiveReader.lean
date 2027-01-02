import RegScript.CSource.Physical.ActiveDispatch
import RegScript.CSource.Physical.ActiveVectors
import RegScript.CSourceReleaseHeader

namespace RegScript.CSource.Physical
open Extensions
open ReleaseControl (FrameReader Directory)

namespace ActiveReader

/-- Borrow the operand bytes as a Reader spanning the rest of this range. -/
def window (wire : Bytes) : Reader := ⟨⟨some 0,wire.length⟩,0⟩

private theorem live (wire : Bytes) : (window wire).Live wire wire.length :=
  ⟨Nat.zero_le _,Nat.le_refl _,by simp [window],by simp [window]⟩

private theorem unread (wire : Bytes) : (window wire).unread wire = wire := by
  simp [window,Reader.unread]

private def fixed (n : Nat) (wire : Bytes) : Option Wire.Frame :=
  (Reader.take? n (window wire)).map fun next => .op (wire.take n) (next.unread wire)

private theorem fixed_eq (n : Nat) (wire : Bytes) : fixed n wire = Wire.fixed n wire := by
  simp only [fixed,Reader.take?,Reader.take_eq,Wire.CPolicyFrame.fixed_prefix,
    ← Reader.unread_length (live wire),unread]
  by_cases room : n ≤ wire.length <;> simp [room,Reader.unread_skip,unread]

private def field (i : Nat) (wire : Bytes) : Option UInt8 := do
  let after ← Reader.take? i (window wire)
  let (b,_) ← Reader.byte? wire after
  return b

private theorem field_eq (i : Nat) (wire : Bytes) : field i wire = wire[i]? := by
  simp only [field,Reader.take?,Reader.take_eq]
  by_cases room : i ≤ (window wire).len - (window wire).pos
  · simp only [room,↓reduceIte,bind,Option.bind_some,
      PolicyRead.byte_step (Reader.skip_live (live wire) room),Reader.unread_skip,unread,
      List.head?_drop]
    cases wire[i]? <;> rfl
  · have outside : wire.length ≤ i := by simp [window] at room; omega
    simp [room,List.getElem?_eq_none outside]

private def txWidth (selector : UInt8) : Option Nat :=
  if selector.toNat > 14 then none
  else some (1 + if 6 ≤ selector.toNat ∧ selector.toNat ≤ 12 then 1 else 0)

private theorem txWidth_eq (selector : UInt8) : txWidth selector =
    (query selector).map (fun | .direct _ => 1 | .indexed _ => 2) := by
  have table : ∀ i : Fin 256, txWidth i.val.toUInt8 =
      (query i.val.toUInt8).map (fun | .direct _ => 1 | .indexed _ => 2) := by decide +kernel
  simpa using table ⟨selector.toNat,selector.toNat_lt⟩

/-- Scan mode skips exactly the operand extent. Unknown TXGET fields
terminate scanning before any index operand can be requested. -/
def frame (op : Extensions.Opcode) (dst : Nat) (wire : Bytes) : Option Wire.Frame :=
  match op with
  | .trim => do
    let region ← field 0 wire
    fixed (if region &&& 0x80 = 0 then 3 else 1) wire
  | .loadPath => fixed 2 wire
  | .initial => fixed 1 wire
  | .txGet => do
    let selector ← field 0 wire
    match txWidth (selector % 16) with
    | none => some .success
    | some n => fixed n wire
  | .stream => do
    let f ← ActiveVectors.readFields wire
    fixed (f.headerSize + f.count) wire
  | .join => do
    let packed ← field 0 wire
    fixed (1 + (packed.toNat &&& 127)) wire
  | .chain => do
    let n ← (do
      let tag ← field 0 wire
      if shortChain tag then return 4 + tag.toNat / 16 % 8
      return 5 + (← field 4 wire).toNat)
    fixed n wire
  | .tapBranch => if dst < 15 then fixed 4 wire else none

theorem frame_eq (op : Extensions.Opcode) (dst : Nat) (wire : Bytes) :
    frame op dst wire = op.frame dst wire := by
  cases op <;> simp only [frame,Extensions.Opcode.frame,field_eq,fixed_eq,txWidth_eq,
    ActiveVectors.readFields_eq,chainWidth,show wire[0]? = wire.head? by cases wire <;> rfl,
    show ∀ x : Nat, x &&& 127 = x % 128 from fun x => Nat.and_two_pow_sub_one_eq_mod x 7]
  · cases wire.head? with
    | none => rfl
    | some f =>
      simp only [bind,Option.bind_some]
      cases query (f % 16) with
      | none => rfl
      | some q => cases q <;> rfl

end ActiveReader

/-- Dispatch extensions before the fallback marker test, using the same
source-selected arms and packed stream fields as physical execution. -/
def activeReader : FrameReader := fun d definition loops h tail =>
  match ActiveDispatch.opcode h tail with
  | some op =>
    (ActiveReader.frame op (h.toNat &&& HeaderDispatch.fields.mask) tail).map
      ReleaseControl.Frame.ordinary
  | none => Extensions.Packing.scan h tail fun _ =>
    ReleaseHeader.operands d definition loops h tail (ActiveReader.window tail)

theorem activeReader_eq (d : Directory) (definition : Option Nat) (loops : Nat)
    (h : UInt8) (tail : Bytes) (narrow : tail.length < 2^32) :
    activeReader d definition loops h tail = Extensions.reader d definition loops h tail := by
  simp only [activeReader,Extensions.reader,ActiveDispatch.opcode_eq,ActiveReader.frame_eq,
    (Prod.mk.inj (HeaderDispatch.split_eq h)).2,
    ReleaseHeader.operands_eq d definition loops (ActiveReader.live tail) narrow h,ActiveReader.unread]
  cases Extensions.opcode h tail <;> rfl

end RegScript.CSource.Physical
