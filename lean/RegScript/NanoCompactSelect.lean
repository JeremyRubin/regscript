import RegScript.Nano.Encoding.UlebSelect
import RegScript.Common

namespace RegScript.NanoBase.CompactSelect
open UlebSelect

/-- Skip a complete numeric prefix when it is already noncanonical, or
when every value is canonical and above the caller's dispatch bound.
LOADCURVE uses that second case for its successful unknown descriptors. -/
private def interval (pins : Nat → Fin n) (lo cap : Nat) (hit : Nat → Body n) (large : Body n) :
    Nat → Nat → Body n
  | 0,base => if base<lo then .reject else if cap<base then large else hit base
  | k+1,base =>
    if base+2^(k+1)≤lo then .reject else if cap<base ∧ lo≤base then large else
    .branch (pins k) (interval pins lo cap hit large k (base+2^k)) (interval pins lo cap hit large k base)

private theorem interval_eq (pins : Nat → Fin n) (lo cap : Nat) (hit : Nat → Body n) (large : Body n)
    (k base v : Nat) (f : Frame n) (enc : ∀ i, i<k → f (pins i)=v.testBit i) :
    run (interval pins lo cap hit large k base) f =
      if base+v%2^k<lo then none else if cap<base+v%2^k then run large f else run (hit (base+v%2^k)) f := by
  induction k generalizing base with
  | zero => by_cases low : base<lo <;> by_cases high : cap<base <;> simp [interval,Nat.mod_one,low,high,run]
  | succ k ih =>
    let x := base+v%2^(k+1)
    have lower : base≤x := Nat.le_add_right _ _
    have upper : x<base+2^(k+1) := by have := Nat.mod_lt v (Nat.two_pow_pos (k+1)); omega
    by_cases low : base+2^(k+1)≤lo
    · simp [interval,low,run,show base+v%2^(k+1)<lo by omega]
    · by_cases big : cap<base ∧ lo≤base
      · simp [interval,low,big,show cap<base+v%2^(k+1) by omega,show ¬base+v%2^(k+1)<lo by omega]
      · rw [interval,if_neg low,if_neg big,run,enc k (by omega),Nat.mod_pow_succ]
        have small (i : Nat) (h : i<k) := enc i (by omega)
        rcases Nat.mod_two_eq_zero_or_one (v/2^k) with bit|bit <;>
          simp [Nat.testBit_eq_decide_div_mod_eq,bit,ih _ small,Nat.add_assoc,Nat.add_comm (v%2^k) (2^k)]

private def lengthOf (tag : Nat) : Nat × Nat :=
  if tag=253 then (2,253) else if tag=254 then (4,65536) else (8,4294967296)

def body (p : BytePins n) (available cap : Nat) (hit : Nat → Nat → Body n) (large : Nat → Body n) : Body n :=
  if available=0 then .reject else
  select (byteBits (p 0)) 0 fun tag =>
    if tag<253 then (if cap<tag then large 1 else hit tag 1) else
    let (w,lo) := lengthOf tag
    if 1+w≤available then
      interval (fun i => p (1+i/8) ⟨i%8,by omega⟩) lo cap (fun v => hit v (1+w)) (large (1+w)) (8*w) 0
    else .reject

private theorem little_lt (bs : List UInt8) : VM.littleEndian bs < 2^(8*bs.length) := by
  induction bs with
  | nil => decide
  | cons b bs ih =>
    have := b.toNat_lt
    change b.toNat+256*VM.littleEndian bs < 2^(8*(bs.length+1))
    rw [Nat.mul_add,Nat.mul_one,Nat.pow_add]; omega

private theorem little_bit (bs : List UInt8) (i : Nat) (fit : i<8*bs.length) :
    (VM.littleEndian bs).testBit i = (bs[i/8]'(by omega)).toNat.testBit (i%8) := by
  induction bs generalizing i with
  | nil => simp at fit
  | cons b bs ih =>
    change (b.toNat+2^8*VM.littleEndian bs).testBit i = _
    rw [Nat.add_comm,Nat.testBit_two_pow_mul_add _ b.toNat_lt]
    by_cases low : i<8
    · simp [low,Nat.div_eq_of_lt low,Nat.mod_eq_of_lt low]
    · have tail : i-8<8*bs.length := by simp at fit; omega
      have next : i/8=(i-8)/8+1 := by omega
      simp only [low,if_false,ih _ tail,next,List.getElem_cons_succ]
      congr 1; omega

private theorem long (p : BytePins n) (b : UInt8) (bs : List UInt8) (cap w lo : Nat)
    (hit : Nat → Nat → Body n) (large : Nat → Body n) (f : Frame n) (enc : Encoded p f (b::bs)) :
    run (if 1+w≤(b::bs).length then
        interval (fun i => p (1+i/8) ⟨i%8,by omega⟩) lo cap (fun v => hit v (1+w)) (large (1+w)) (8*w) 0
      else .reject) f =
    (do let field := bs.take w
        guard (field.length=w)
        let v := VM.littleEndian field
        guard (lo≤v)
        return (v,bs.drop w) : Option (Nat × List UInt8)).bind
      (fun q => if cap<q.1 then run (large ((b::bs).length-q.2.length)) f
        else run (hit q.1 ((b::bs).length-q.2.length)) f) := by
  by_cases fit : w≤bs.length
  · have sz : (bs.take w).length=w := by simp [Nat.min_eq_left fit]
    have bounded := little_lt (bs.take w)
    rw [sz] at bounded
    have encoded (i : Nat) (hi : i<8*w) : f (p (1+i/8) ⟨i%8,by omega⟩) = (VM.littleEndian (bs.take w)).testBit i := by
      rw [little_bit _ _ (by rw [sz]; exact hi),List.getElem_take]
      have loc := enc (i/8+1) (by simp; omega) ⟨i%8,by omega⟩
      rw [Nat.add_comm 1]
      exact loc
    have used : (b::bs).length-(bs.drop w).length=1+w := by simp; omega
    simp only [show 1+w≤(b::bs).length by simp; omega,if_true,interval_eq _ _ _ _ _ _ _ _ f encoded,
      Nat.mod_eq_of_lt bounded,Nat.zero_add,sz,guard,pure,bind,Option.bind_some]
    by_cases ok : lo≤VM.littleEndian (bs.take w)
    · simp only [ok,if_true,Option.bind_some,Nat.not_lt_of_ge ok,if_false,used]
    · simp only [ok,if_false,Option.bind_none,Nat.lt_of_not_ge ok,if_true,failure]
  · have short : (bs.take w).length≠w := by simp [Nat.min_eq_right (Nat.le_of_lt (Nat.lt_of_not_ge fit))]; omega
    rw [if_neg (by simp; omega : ¬1+w≤(b::bs).length)]
    simp only [short,guard,if_false,failure,bind,Option.bind_none,run]

theorem body_eq (p : BytePins n) (bs : List UInt8) (cap : Nat) (hit : Nat → Nat → Body n)
    (large : Nat → Body n) (f : Frame n) (enc : Encoded p f bs) :
    run (body p bs.length cap hit large) f =
      (VM.readCompact bs).bind fun q => if cap<q.1 then run (large (bs.length-q.2.length)) f
        else run (hit q.1 (bs.length-q.2.length)) f := by
  cases bs with
  | nil => rfl
  | cons b bs =>
    rw [body,if_neg (by simp : (b::bs).length≠0),select_byte _ _ b (enc 0 (by simp))]
    by_cases short : b.toNat<253
    · rw [if_pos short]
      have hb : b<253 := short
      simp [VM.readCompact,hb]
      split <;> rfl
    · have hb : ¬b<253 := short
      rw [if_neg short]
      by_cases tag : b=253
      · subst b; exact long p 253 bs cap 2 253 hit large f enc
      · by_cases tag2 : b=254
        · subst b; exact long p 254 bs cap 4 65536 hit large f enc
        · have n1 : b.toNat≠253 := by simpa [←UInt8.toNat_inj] using tag
          have n2 : b.toNat≠254 := by simpa [←UInt8.toNat_inj] using tag2
          simpa only [lengthOf,VM.readCompact,hb,tag,tag2,n1,n2,if_false] using long p b bs cap 8 4294967296 hit large f enc

end RegScript.NanoBase.CompactSelect
