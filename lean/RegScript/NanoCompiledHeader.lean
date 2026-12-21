import RegScript.Nano.Circuit.Compile
import RegScript.FourHNativeBits

namespace RegScript.NanoBase.Auth.Transport
open Compile

/-- Four input byte rows plus their presence bits. The decoder accepts a
backed four-byte prefix tagged 04. Its size output uses bit wires 8..29. -/
private def checkTag : List (Fin 8) → Program 5 8
  | [] => .skip
  | i::is => if (4 : UInt8).toBitVec.getLsbD i.val then
    .branch (0,i) (checkTag is) .reject else .branch (0,i) .reject (checkTag is)

private def parser : Program 5 8 := .branch (4,3) (checkTag (List.finRange 8)) .reject

def headerBody : Body 40 := lower parser

private def encode (bs : ByteArray) : Frame 40 :=
  pack (rows := 5) (width := 8) fun r i => if r.val = 4 then decide (i.val < bs.size)
    else (bs[r.val]?.getD 0).toBitVec.getLsbD i.val

private theorem checkTag_eq (is : List (Fin 8)) (f : Frame 40) :
    eval (checkTag is) f =
      if ∀ i ∈ is, view f (0 : Fin 5) i = (4 : UInt8).toBitVec.getLsbD i.val then some f else none := by
  induction is with
  | nil => simp [checkTag, eval]
  | cons i is ih =>
    rw [checkTag]
    cases a : (4 : UInt8).toBitVec.getLsbD i.val <;> cases b : view f (0 : Fin 5) i <;>
      simp only [a, b, if_false, if_true, Bool.false_eq_true, eval, ih, List.forall_mem_cons,
        true_and, false_and] <;> simp

private theorem header_eq (bs : ByteArray) :
    run headerBody (encode bs) =
      if 4 ≤ bs.size ∧ bs[0]? = some 4 then some (encode bs) else none := by
  rw [headerBody, lower_correct]
  simp only [parser, eval, checkTag_eq, encode, view_pack, List.mem_finRange, forall_const]
  by_cases room : 4 ≤ bs.size
  · have h : 0 < bs.size := by omega
    have tag : (∀ i : Fin 8, bs[0].toBitVec.getLsbD i.val = (4 : UInt8).toBitVec.getLsbD i.val) ↔
        bs[0] = 4 := by
      constructor
      · intro eq
        apply UInt8.toBitVec_inj.mp
        apply BitVec.eq_of_getLsbD_eq
        intro j hj; exact eq ⟨j,hj⟩
      · intro eq i; rw [eq]
    change (if decide (3 < bs.size) then
      (if ∀ i : Fin 8, (bs[0]?.getD 0).toBitVec.getLsbD i.val = (4 : UInt8).toBitVec.getLsbD i.val then _ else none)
      else none) = _
    have tag' := tag
    simp at tag'
    simp [room, show 3 < bs.size by omega, h, tag']
  · change (if decide (3 < bs.size) then _ else none) = _
    simp [room, show ¬3 < bs.size by omega]

private def sizeBits (f : Frame 40) : BitVec 22 :=
  let digits := List.ofFn fun i : Fin 22 =>
    view (rows := 5) (width := 8) f ⟨(8+i.val)/8, by omega⟩ ⟨(8+i.val)%8, by omega⟩
  (BitVec.ofBoolListLE digits).cast (by simp [digits])

private theorem sizeBits_eq (bs : ByteArray) :
    (sizeBits (encode bs)).toNat = FourHNative.peek ⟨bs,8⟩ 22 := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 22
  · rw [FourHNative.peek_bit _ (by decide) hi]
    change (sizeBits (encode bs)).getLsbD i = _
    unfold sizeBits
    rw [BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hi, dite_true, Option.getD_some]
    change view (encode bs) (rows := 5) (width := 8) ⟨(8+i)/8, _⟩ ⟨(8+i)%8, _⟩ = _
    rw [encode, view_pack]
    have idx : (8+i)/8 ≠ 4 := by omega
    simp only [idx, if_false]
    rfl
  · have bounded : FourHNative.peek ⟨bs,8⟩ 22 < 2^22 := Nat.mod_lt _ (Nat.two_pow_pos _)
    have pow := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_lt hi)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le bounded pow),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (sizeBits (encode bs)).isLt pow)]

def declaredSize (bs : ByteArray) : Option Nat :=
  (run headerBody (encode bs)).map fun f => (sizeBits f).toNat

theorem declaredSize_eq : declaredSize = FourHWire.declaredSize := by
  funext bs
  rw [declaredSize, header_eq]
  unfold FourHWire.declaredSize
  rw [FourHNative.bits_eq_peek _ (by decide)]
  have fits : (8+22 ≤ bs.size*8) ↔ 4 ≤ bs.size := by omega
  change Option.map _ _ = (do
    guard (bs[0]? = some 4)
    return (← (if 8+22 ≤ bs.size*8 then some (FourHNative.peek ⟨bs,8⟩ 22,
      (⟨bs,8+22⟩ : FourHWire.Cursor)) else none)).1)
  by_cases present : 4 ≤ bs.size <;> by_cases tag : bs[0]? = some 4 <;>
    simp [present,tag,fits,guard,failure,sizeBits_eq]

end RegScript.NanoBase.Auth.Transport
