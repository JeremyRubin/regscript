import RegScript.Nano.Control.CallFrame
import RegScript.Nano.Encoding.UlebWidth

namespace RegScript.NanoBase.SpecialWidth
open UlebSelect ReleaseControl

private def shift (p : BytePins n) (off : Nat) : BytePins n := fun j => p (off+j)
private theorem dropped (p : BytePins n) (f : Frame n) (bs : Bytes) (h : Encoded p f bs) (off : Nat) :
    Encoded (shift p off) f (bs.drop off) := by
  intro j hj b; rw [List.getElem_drop]; exact h _ (by simp at hj; omega) _

private def idPin (p : BytePins n) (zero : Fin n) (i : Fin 35) : Fin n :=
  if bit : i.val < 8 then p 0 ⟨i.val,bit⟩ else zero

/-- The ID is a byte even when its high bit is set. The count port is
shared with the directory, so the remaining comparison bits are zero. -/
def call (p : BytePins n) (zero : Fin n) (count : Fin 35 → Fin n) (len : Nat) (k : Nat → Body n) :=
  if len = 0 then Body.reject else
    .seq (CallFrame.compare (idPin p zero) count 35 (Nat.le_refl _)) (k 2)

theorem call_eq (p : BytePins n) (zero : Fin n) (count : Fin 35 → Fin n) (bs : Bytes) (k : Nat → Body n)
    (f : Frame n) (routines : Nat) (enc : Encoded p f bs) (z : f zero=false)
    (dir : ∀ i, f (count i)=(min routines (2^32)).testBit i.val) :
    run (call p zero count bs.length k) f =
      match bs with
      | [] => none
      | id::_ => if id.toNat < routines then run (k 2) f else none := by
  cases bs with
  | nil => rfl
  | cons id rest =>
    have idBits : ∀ i, f (idPin p zero i) = id.toNat.testBit i.val := by
      intro i
      unfold idPin
      split
      · exact enc 0 (by simp) _
      · rw [z]
        exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show id.toNat < 2^8 from id.toNat_lt)
          (Nat.pow_le_pow_right (by decide) (by omega)))).symm
    have small := id.toNat_lt
    have valid : id.toNat % 2^35 < min routines (2^32) % 2^35 ↔ id.toNat < routines := by omega
    simp only [call,List.length_cons,Nat.succ_ne_zero,if_false,run,
      CallFrame.compare_eq _ _ _ _ _ _ _ idBits dir,valid]
    split <;> rfl

private def age (p : BytePins n) (base len : Nat) (k : Nat → Body n) : Body n :=
  if len=0 then .reject else select (byteBits (p 0)) 0 fun b =>
    if 240 ≤ b ∧ b ≤ 247 then (if len < 2 then .reject else k (base+2))
    else if b=255 then UlebWidth.compile (shift p 1) (len-1) 32 true (fun w => k (base+1+w)) 5
    else k (base+1)

private theorem age_eq (p : BytePins n) (base : Nat) (bs : Bytes) (k : Nat → Body n) (f : Frame n) (enc : Encoded p f bs) :
    run (age p base bs.length k) f =
      match bs with
      | [] => none
      | b::tail =>
        if 240 ≤ b.toNat ∧ b.toNat ≤ 247 then (if tail.isEmpty then none else run (k (base+2)) f)
        else if b=255 then (ReleaseBatch.u32 tail).bind (fun q => run (k (base+1+(tail.length-q.2.length))) f)
        else run (k (base+1)) f := by
  cases bs with
  | nil => rfl
  | cons b tail =>
    have rest : Encoded (shift p 1) f tail := dropped p f (b::tail) enc 1
    rw [age,if_neg (by simp),select_byte _ _ b (enc 0 (by simp))]
    by_cases tag : b=255
    · subst b
      have wide : ¬(240 ≤ (255 : Nat) ∧ 255 ≤ 247) := by decide
      simpa only [UInt8.reduceToNat,wide,if_false,if_true,List.length_cons,Nat.add_sub_cancel] using
        UlebWidth.eq_source _ tail (fun w => k (base+1+w)) f rest
    · have ne : b.toNat≠255 := by simpa [←UInt8.toNat_inj] using tag
      by_cases packed : 240 ≤ b.toNat ∧ b.toNat ≤ 247 <;>
        cases tail <;> simp [tag,ne,packed,run]
      rw [if_neg (by omega)]

def bank (p : BytePins n) (dst kind len : Nat) (k : Nat → Body n) : Body n :=
  if 15≤dst then .reject else
  let extra := if 160≤kind then 1 else 0
  if len<extra then .reject else
  if kind/16=4 ∨ kind=160 ∨ kind=166 then age (shift p extra) (2+extra) (len-extra) k else k (2+extra)

theorem bank_eq (p : BytePins n) (dst kind : Nat) (bs : Bytes) (k : Nat → Body n) (f : Frame n) (enc : Encoded p f bs) :
    run (bank p dst kind bs.length k) f =
      (bankFrame dst kind bs).bind fun sf => match sf with
        | .special _ tail => run (k (2+(bs.length-tail.length))) f | _ => none := by
  by_cases out : 15≤dst
  · simp [bank,bankFrame,out,show ¬dst<15 by omega,guard,failure,run]
  have dstOk : dst<15 := by omega
  have simple (base : Nat) (wire : Bytes) (port : BytePins n) (valid : Encoded port f wire)
      (pre id : Nat) (plen : bs.length=pre+wire.length) (bsz : base=2+pre)
      (aged : kind/16=4 ∨ kind=160 ∨ kind=166) :
      run (age port base wire.length k) f =
        (bankBody dst kind id wire ReleaseBatch.u32).bind fun sf => match sf with
          | .special _ tail => run (k (2+(bs.length-tail.length))) f | _ => none := by
    rw [age_eq _ _ _ _ _ valid]
    simp only [bankBody, Bool.or_eq_true, decide_eq_true_eq, aged, if_true]
    cases wire with
    | nil => rfl
    | cons b t =>
      simp only [List.length_cons] at plen
      by_cases packed : 240 ≤ b.toNat ∧ b.toNat ≤ 247
      · cases t with
        | nil => simp [packed]
        | cons upper tail =>
          simp only [List.length_cons] at plen
          simp [packed, show base+2 = 2+(bs.length-tail.length) by omega]
      simp only [packed, if_false]
      by_cases escaped : b=255
      · simp only [escaped,if_true,bind,pure]
        cases h : ReleaseBatch.u32 t with
        | none => rfl
        | some pair =>
          rcases pair with ⟨v,tail⟩
          have le := (ReleaseBatch.u32_suffix h).length_le
          simp only [Option.bind_some]
          congr 2; omega
      · simp only [escaped,if_false,pure,Option.bind_some]; congr 2; omega
  unfold bank bankFrame
  simp only [out,if_false,dstOk,guard,if_true,pure,bind,Option.bind_some]
  by_cases ext : 160≤kind
  · cases bs with
    | nil => simp [ext,run]
    | cons id tail =>
      have tailEnc : Encoded (shift p 1) f tail := dropped p f (id::tail) enc 1
      by_cases aged : kind/16=4 ∨ kind=160 ∨ kind=166
      · simp only [ext,if_true,List.length_cons,Nat.not_lt.mpr (by omega : 1≤tail.length+1),if_false,
          Nat.add_sub_cancel,aged]
        exact simple 3 tail (shift p 1) tailEnc 1 id.toNat (by simp; omega) rfl aged
      · simp [ext,aged,bankBody,Bool.or_eq_true]
  · have same : Encoded (shift p 0) f bs := by intro j hi bit; simpa [shift] using enc j hi bit
    by_cases aged : kind/16=4 ∨ kind=160 ∨ kind=166
    · simp only [ext,if_false,Nat.not_lt_zero,Nat.sub_zero,aged,if_true]
      exact simple 2 bs (shift p 0) same 0 (kind%16) (by simp) rfl aged
    · simp [ext,aged,bankBody,Bool.or_eq_true]

end RegScript.NanoBase.SpecialWidth
