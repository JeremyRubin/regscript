import RegScript.ReleaseSliceFields
import RegScript.Nano.Program.PolicyShape

namespace RegScript.NanoBase.SliceShape
open UlebSelect PolicyShape ReleaseSliceFields

private def different (p : Fin 8 → Fin n) (b : UInt8) : List (Fin 8) → Body n
  | [] => .reject
  | i::is =>
    let rest := different p b is
    if b.toBitVec.getLsbD i then .branch (p i) rest .skip else .branch (p i) .skip rest

private theorem different_eq (p : Fin 8 → Fin n) (f : Frame n) (x b : UInt8)
    (enc : ∀ i, f (p i) = x.toBitVec.getLsbD i) :
    run (different p b (List.finRange 8)) f = if x = b then none else some f := by
  have aux (is : List (Fin 8)) : run (different p b is) f =
      if is.all (fun i => x.toBitVec.getLsbD i == b.toBitVec.getLsbD i) then none else some f := by
    induction is with
    | nil => rfl
    | cons i is ih =>
      cases hx : x.toBitVec.getLsbD i <;> cases hb : b.toBitVec.getLsbD i <;>
        simp only [different,hb,run,enc,hx,ih,List.all_cons,Bool.false_eq_true,if_false,if_true] <;> rfl
  rw [aux]
  have iff : (List.finRange 8).all (fun i => x.toBitVec.getLsbD i == b.toBitVec.getLsbD i) = true ↔ x = b := by
    simp only [List.all_eq_true,List.mem_finRange,forall_const,beq_iff_eq]
    exact ⟨fun h => UInt8.toBitVec_inj.mp (BitVec.eq_of_getLsbD_eq fun j hj => h ⟨j,hj⟩),by rintro rfl; simp⟩
  simp only [iff]

private def register (p : BytePins n) (flags : Nat) : Body n :=
  .seq (select (byteBits (p 3)) 0 fun w => if w=2 ∨ w=4 ∨ w=8 then .reject else .skip)
    (select (byteBits (p 2)) 0 fun len => different (p 3) (inferred flags len).toUInt8 (List.finRange 8))

private def check (p : BytePins n) : Form → Body n
  | .short => .reject
  | .scalar =>
    let bits := register p 0
    let bytes := register p 128
    select (byteBits (p 0)) 0 fun flags =>
      if flags%64 ≥ 15 then .skip else if flags ≥ 128 then bytes else bits
  | .program _ =>
    select (byteBits (p 0)) 0 fun a =>
      if a ≠ 0 then .skip else select (byteBits (p 1)) 0 fun b =>
        if 4 ≤ b then .skip else select (byteBits (p 2)) 0 fun c =>
          if c%4 ≠ 0 then .skip else .reject

private theorem reg_eq (p : BytePins n) (flags : Nat) (f : Frame n) (l w : UInt8)
    (len : ∀ i, f (p 2 i) = l.toBitVec.getLsbD i) (out : ∀ i, f (p 3 i) = w.toBitVec.getLsbD i) :
    run (register p flags) f =
      if w.toNat ≠ inferred flags l.toNat ∧ w.toNat ≠ 2 ∧ w.toNat ≠ 4 ∧ w.toNat ≠ 8 then some f else none := by
  rw [register,run,select_byte _ _ w out]
  have fit : inferred flags l.toNat < 256 := by have := l.toNat_lt; unfold inferred; split <;> omega
  have eq : w = (inferred flags l.toNat).toUInt8 ↔ w.toNat = inferred flags l.toNat := by
    rw [← UInt8.toNat_inj]; exact iff_of_eq (congrArg (w.toNat = ·) (Nat.mod_eq_of_lt fit))
  split
  · rw [if_neg (by omega)]; rfl
  · simp only [run,Option.bind_some,select_byte _ _ l len,different_eq _ _ w _ out,eq]
    split <;> split <;> first | rfl | omega

def body (p : BytePins n) (len : Nat) (form : Form) (k : Shape → Body n) : Body n :=
  if len < 4 then .reject else .seq (check p form) (k (.atom 6))

theorem body_eq (p : BytePins n) (kind : UInt8) (form : Form) (bs : List UInt8)
    (k : Shape → Body n) (f : Frame n) (enc : Encoded p f bs) (tag : policyForm kind = some form) :
    run (body p bs.length form k) f =
      (frame form [kind] bs).bind (fun w => run (k (observe w)) f) := by
  have long : form ≠ .short := by unfold policyForm at tag; split at tag <;> cases tag <;> decide
  have width : size form = 4 := by cases form <;> first | contradiction | rfl
  rw [body,scan_eq,width]
  by_cases fit : bs.length < 4
  · simp [fit,Nat.not_le.mpr fit,run]
  rw [if_neg fit,if_pos (Nat.le_of_not_gt fit),run]
  obtain ⟨a,b,c,d,rest,rfl⟩ : ∃ a b c d rest, bs=a::b::c::d::rest := by
    match bs with
    | [] | [_] | [_,_] | [_,_,_] => simp at fit
    | _::_::_::_::_ => exact ⟨_,_,_,_,_,rfl⟩
  simp only [List.take_succ_cons,List.take_zero]
  cases form with
  | short => contradiction
  | scalar =>
    rw [check,select_byte _ _ a (enc 0 (by simp))]
    have reg := fun flags => reg_eq p flags f c d (enc 2 (by simp)) (enc 3 (by simp))
    by_cases src : a.toNat%64 ≥ 15
    · simp [src,decode,guard,run,observe]
    rw [if_neg src]
    by_cases mode : a.toNat ≥ 128 <;>
      simp only [mode,if_true,if_false,reg,decode,inferred,src,false_or,guard] <;>
      simp [observe] <;> split <;> rfl
  | program indexed =>
    simp only [program_eq]
    rw [check,select_byte _ _ a (enc 0 (by simp))]
    have := d.toNat_lt
    have := c.toNat_lt
    have minimal : (255 < a.toNat*16384 + b.toNat*64 + c.toNat/4 ∨
        255 < c.toNat%4*256 + d.toNat) ↔ a.toNat ≠ 0 ∨ 4 ≤ b.toNat ∨ c.toNat%4 ≠ 0 := by omega
    simp only [minimal]
    split
    · rw [if_pos (by omega : a.toNat ≠ 0 ∨ 4 ≤ b.toNat ∨ c.toNat%4 ≠ 0)]; rfl
    rw [select_byte _ _ b (enc 1 (by simp))]
    split
    · rw [if_pos (by omega : a.toNat ≠ 0 ∨ 4 ≤ b.toNat ∨ c.toNat%4 ≠ 0)]; rfl
    rw [select_byte _ _ c (enc 2 (by simp))]
    split
    · rw [if_pos (by omega : a.toNat ≠ 0 ∨ 4 ≤ b.toNat ∨ c.toNat%4 ≠ 0)]; rfl
    · rw [if_neg (by omega : ¬(a.toNat ≠ 0 ∨ 4 ≤ b.toNat ∨ c.toNat%4 ≠ 0))]; rfl

end RegScript.NanoBase.SliceShape
