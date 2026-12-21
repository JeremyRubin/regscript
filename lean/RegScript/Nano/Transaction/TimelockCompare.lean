import RegScript.Nano.Transaction.Select
import RegScript.CTimelock

namespace RegScript.NanoBase.TimelockCompare
open VM

private def branch : Source n → Body n → Body n → Body n
  | .pin i,a,b => .branch i a b
  | .literal true,a,_ => a
  | .literal false,_,b => b

private theorem branch_eq (p : Source n) (a b : Body n) (f : Frame n) :
    run (branch p a b) f=if p.read f then run a f else run b f := by
  cases p with
  | pin _ => rfl
  | literal t => cases t <;> rfl

abbrev Word (n : Nat) := Nat → Source n

def constant (v : Nat) : Word n := fun i => .literal (v.testBit i)

/-- A shared suffix advances only when the two high bits agree. This
uses linear code space and returns the caller frame untouched. -/
def le (a b : Word n) : Nat → Body n
  | 0 => .skip
  | i+1 => let next := le a b i; branch (a i) (branch (b i) next .reject) (branch (b i) .skip next)

theorem le_eq (a b : Word n) (w : Nat) (f : Frame n) (x y : Nat)
    (lhs : ∀ i,i<w → (a i).read f=x.testBit i) (rhs : ∀ i,i<w → (b i).read f=y.testBit i) :
    run (le a b w) f=if x%2^w≤y%2^w then some f else none := by
  induction w with
  | zero => simp [le,run,Nat.mod_one]
  | succ w ih =>
    have low := Nat.mod_lt x (Nat.two_pow_pos w)
    have high := Nat.mod_lt y (Nat.two_pow_pos w)
    rw [le,branch_eq,lhs w (by omega)]
    simp only [branch_eq,rhs w (by omega),run,ih (fun i hi => lhs i (by omega)) (fun i hi => rhs i (by omega)),
      Nat.testBit_eq_decide_div_mod_eq]
    rw [Nat.mod_pow_succ (x:=x),Nat.mod_pow_succ (x:=y)]
    rcases Nat.mod_two_eq_zero_or_one (x/2^w) with h|h <;> rcases Nat.mod_two_eq_zero_or_one (y/2^w) with k|k <;>
      simp [h,k] <;> omega

private def test (p : Source n) (want : Bool) := if want then branch p .skip .reject else branch p .reject .skip

def accepts (m : CTimelock.Mode) (version lockTime sequence amount : Word n) : Body n :=
  match m with
  | .height => .seq (le sequence (constant 0xfffffffe) 32) (.seq (le amount lockTime 40) (le lockTime (constant 499999999) 32))
  | .time => .seq (le sequence (constant 0xfffffffe) 32) (.seq (le (constant 500000000) amount 40) (le amount lockTime 40))
  | .blocks | .intervals => .seq (le (constant 2) version 32)
    (.seq (test (sequence 31) false) (.seq (test (sequence 22) (m.op==0x1d))
      (le amount (fun i => if i<16 then sequence i else .literal false) 40)))

/-- The release C criteria written as the four physical comparisons.
The amount is the unsigned magnitude of at most five bytes. -/
theorem accepts_eq (m : CTimelock.Mode) (v l s : UInt32) (a : UInt64) (short : a.toNat<2^40)
    (ver lock seq amt : Word n) (f : Frame n)
    (V : ∀ i,(ver i).read f=v.toNat.testBit i) (L : ∀ i,(lock i).read f=l.toNat.testBit i)
    (S : ∀ i,(seq i).read f=s.toNat.testBit i) (A : ∀ i,(amt i).read f=a.toNat.testBit i) :
    run (accepts m ver lock seq amt) f=if CTimelock.allowed m.op v l s a then some f else none := by
  let lo := fun i => if i<16 then seq i else .literal false
  have low (i : Nat) : (lo i).read f = (s.toNat%65536).testBit i := by
    change _=(s.toNat%2^16).testBit i
    rw [Nat.testBit_mod_two_pow]; by_cases h : i<16
    · simpa [lo,h] using S i
    · simp [lo,h,Source.read]
  have C (k i : Nat) : (constant k i : Source n).read f=k.testBit i := rfl
  have eq (x y : Word n) (w p q : Nat) (b1 : p<2^w) (b2 : q<2^w)
      (X : ∀ i,(x i).read f=p.testBit i) (Y : ∀ i,(y i).read f=q.testBit i) :
      run (le x y w) f=if p≤q then some f else none := by
    rw [le_eq x y w f p q (fun i _ => X i) (fun i _ => Y i),Nat.mod_eq_of_lt b1,Nat.mod_eq_of_lt b2]
  have v32 := v.toNat_lt; have l32 := l.toNat_lt; have s32 := s.toNat_lt
  have input := eq seq (constant 0xfffffffe) 32 _ _ s32 (by decide) S (C _)
  have lockAmount := eq amt lock 40 _ _ short (by omega) A L
  have lower := eq (constant 500000000) amt 40 _ _ (by decide) short (C _) A
  have upper := eq lock (constant 499999999) 32 _ _ l32 (by decide) L (C _)
  have version := eq (constant 2) ver 32 _ _ (by decide) v32 (C _) V
  have unit := eq amt lo 40 _ _ short (by have := Nat.mod_lt s.toNat (by decide : 0<65536); omega) A low
  have one (o : Body n) (P : Prop) [Decidable P] (R : run o f=if P then some f else none)
      (next : Body n) (Q : Prop) [Decidable Q] (T : run next f=if Q then some f else none) :
      run (o.seq next) f=if P ∧ Q then some f else none := by
    rw [run,R]; by_cases h : P <;> simp [h,T]
  have bit (i : Nat) (want : Bool) : run (test (seq i) want) f=if s.toNat.testBit i=want then some f else none := by
    cases want <;> simp [test,branch_eq,S,run] <;> cases s.toNat.testBit i <;> rfl
  have first := one _ _ input _ _ (one _ _ lockAmount _ _ upper)
  have second := one _ _ input _ _ (one _ _ lower _ _ lockAmount)
  have relative (want : Bool) := one _ _ version _ _ (one _ _ (bit 31 false) _ _ (one _ _ (bit 22 want) _ _ unit))
  have seqok : (s != 0xffffffff) = decide (s.toNat≤0xfffffffe) := by
    apply Bool.eq_iff_iff.mpr; simp [←UInt32.toNat_inj]; omega
  have disabled : (s.toNat.testBit 31=false) ↔ s.toNat<2147483648 := by
    simp only [Nat.testBit_eq_decide_div_mod_eq,decide_eq_false_iff_not]; omega
  have clock : (s / 4194304 % 2 == 1) = s.toNat.testBit 22 := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq,Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq,←UInt32.toNat_inj,UInt32.toNat_mod,UInt32.toNat_div]
    rfl
  have cutoff : (l.toNat≤499999999) ↔ l.toNat<500000000 := by omega
  cases m with
  | height => rw [accepts,first]; simp [CTimelock.allowed,CTimelock.Mode.op,seqok,UInt32.lt_iff_toNat_lt,UInt64.le_iff_toNat_le,and_assoc,cutoff]
  | time => rw [accepts,second]; simp [CTimelock.allowed,CTimelock.Mode.op,seqok,UInt64.le_iff_toNat_le,and_assoc]
  | blocks =>
    rw [accepts,relative]; simp [CTimelock.allowed,CTimelock.Mode.op,clock,disabled,UInt32.le_iff_toNat_le,
      UInt32.lt_iff_toNat_lt,UInt64.le_iff_toNat_le,and_assoc]
  | intervals =>
    rw [accepts,relative]; simp [CTimelock.allowed,CTimelock.Mode.op,clock,disabled,UInt32.le_iff_toNat_le,
      UInt32.lt_iff_toNat_lt,UInt64.le_iff_toNat_le,and_assoc]

end RegScript.NanoBase.TimelockCompare
