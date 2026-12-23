import RegScript.Nano.Control.CallFrame
import RegScript.Nano.Encoding.UlebWidth

namespace RegScript.NanoBase.SpecialWidth
open UlebSelect ReleaseControl

private def shift (p : BytePins n) (off : Nat) : BytePins n := fun j => p (off+j)
private theorem dropped (p : BytePins n) (f : Frame n) (bs : Bytes) (h : Encoded p f bs) (off : Nat) :
    Encoded (shift p off) f (bs.drop off) := by
  intro j hj b; rw [List.getElem_drop]; exact h _ (by simp at hj; omega) _

private def valuePin (p : BytePins n) (zero : Fin n) (w : Nat) (i : Fin 35) : Fin n :=
  if i.val/7<w then p (i.val/7) ⟨i.val%7,by omega⟩ else zero

private theorem digitBit (bs : Bytes) (i : Nat) :
    (UlebWidth.number bs).testBit i =
      match bs[i/7]? with | none => false | some b => b.toNat.testBit (i%7) := by
  induction bs generalizing i with
  | nil => simp [UlebWidth.number]
  | cons b bs ih =>
    change (b.toNat%128+2^7*UlebWidth.number bs).testBit i=_
    rw [Nat.add_comm,Nat.testBit_two_pow_mul_add _ (Nat.mod_lt _ (by decide : 0<128))]
    by_cases low : i<7
    · simp only [low,if_true,Nat.div_eq_of_lt low,List.getElem?_cons_zero,Nat.mod_eq_of_lt low]
      rw [Nat.testBit_mod_two_pow]
      simp [low]
    · have pos : i/7=(i-7)/7+1 := by omega
      simp only [low,if_false,ih,pos,List.getElem?_cons_succ]
      rw [show (i-7)%7=i%7 by omega]

private theorem pin_eq (p : BytePins n) (zero : Fin n) (f : Frame n) (bs rest : Bytes) (v : Nat)
    (enc : Encoded p f bs) (z : f zero=false) (ok : ReleaseBatch.u32 bs=some (v,rest)) (i : Fin 35) :
    f (valuePin p zero (bs.length-rest.length) i)=v.testBit i.val := by
  have digits := (UlebWidth.width_eq ok).1
  rw [← digits,digitBit]
  by_cases within : i.val/7<bs.length-rest.length
  · have fit : i.val/7<(bs.take (bs.length-rest.length)).length := by simp; omega
    simp only [valuePin,within,if_true,List.getElem?_eq_getElem fit,List.getElem_take]
    exact enc _ (by omega) _
  · simp [valuePin,within,z]

/-- Both the normalized routine id and the saturated directory count
are read without branching on numeric id values. -/
def call (p : BytePins n) (zero : Fin n) (count : Fin 35 → Fin n) (len : Nat) (k : Nat → Body n) :=
  UlebWidth.compile p len 32 true (fun w =>
    .seq (CallFrame.compare (valuePin p zero w) count 35 (Nat.le_refl _)) (k (2+w))) 5

theorem call_eq (p : BytePins n) (zero : Fin n) (count : Fin 35 → Fin n) (bs : Bytes) (k : Nat → Body n)
    (f : Frame n) (routines : Nat) (enc : Encoded p f bs) (z : f zero=false)
    (dir : ∀ i, f (count i)=(min routines (2^32)).testBit i.val) :
    run (call p zero count bs.length k) f =
      (ReleaseBatch.u32 bs).bind (fun t => if t.1<routines then run (k (2+(bs.length-t.2.length))) f else none) := by
  rw [call,UlebWidth.eq_source _ _ _ _ enc]
  cases ok : ReleaseBatch.u32 bs with
  | none => rfl
  | some pair =>
    rcases pair with ⟨v,tail⟩
    have small : v<2^32 := by
      unfold ReleaseBatch.u32 at ok
      cases one : ReleaseBatch.readDigits 5 bs with
      | none => simp [one] at ok
      | some x => simp [one,Option.filter] at ok; obtain ⟨h,rfl⟩ := ok; exact h
    simp only [Option.bind_some,run,CallFrame.compare_eq _ _ _ _ _ _ _ (pin_eq _ _ _ _ _ _ enc z ok) dir,
      Nat.mod_eq_of_lt (show v<2^35 by omega),Nat.mod_eq_of_lt (show min routines (2^32)<2^35 by omega)]
    have rel : v<min routines (2^32) ↔ v<routines := by omega
    by_cases h : v<routines <;> simp [rel,h]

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
