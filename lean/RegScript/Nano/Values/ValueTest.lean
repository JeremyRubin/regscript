import RegScript.Nano.Values.ValueNumber

namespace RegScript.NanoBase.ValueTest
open Std.Tactic.BVDecide CompiledMerkle ShaMessage ValueProgram

/-- Canonical IF accepts precisely the empty vector and the single byte
one. All payload bytes beyond the live length are irrelevant. -/
def condition (v : Row) : BVExpr 2 :=
  let high (mask : Nat) := BVExpr.extract 10 1 (.bin (Field.widen (length v)) .add (.const (BitVec.ofNat 11 mask)))
  let nonempty := high 1023
  let multiple := high 1022
  let one := band nonempty (band (.un .not multiple) (same (atByte v 0) (ShaMessage.literal 1)))
  let valid : Bit := .bin (.un .not nonempty) .or one
  .append valid one rfl

def decode (v : BitVec 2) : Option Bool := if v.getLsbD 1 then some (v.getLsbD 0) else none

def canonical : Bytes → Option Bool
  | [] => some false
  | [b] => if b = 1 then some true else none
  | _::_::_ => none

theorem condition_eq (v : Row) (a : BVExpr.Assignment) :
    decode ((condition v).eval a) = canonical (read (v.eval a)) := by
  let x := (length v).eval a
  let first := (atByte v 0).eval a
  have word : decode ((condition v).eval a) = if x = 0 then some false else
      if x = 1 ∧ first = 1 then some true else none := by
    have bit := same_eq a (atByte v 0) (ShaMessage.literal 1)
    have equals : (same (atByte v 0) (ShaMessage.literal 1)).eval a = BitVec.ofBool (first == 1) := by
      apply BitVec.eq_of_getLsbD_eq
      intro i h; have : i=0 := by omega
      subst i
      change flag a _ = _
      rw [bit]
      change (UInt8.ofBitVec first == 1) = _; bv_decide
    have bits : (condition v).eval a = if x = 0 then 2#2 else if x = 1 ∧ first = 1 then 3#2 else 0#2 := by
      simp only [condition,band,Field.widen,BVExpr.eval_append,BVExpr.eval_bin,BVExpr.eval_const,BVExpr.eval_extract,
        BVExpr.eval_un,BVUnOp.eval_not,BVBinOp.eval_add,BVBinOp.eval_or,BVBinOp.eval_and,equals]
      dsimp only [x]
      bv_decide
    rw [bits]
    split <;> first | rfl | (split <;> rfl)

  rw [word]
  let bs := read (v.eval a)
  have size : bs.length = x.toNat := length_read .. 
  have head (h : 0 < bs.length) : bs[0] = UInt8.ofBitVec first := read_at _ _ _ h
  change _ = canonical bs
  cases h : bs with
  | nil =>
    have zero : x = 0 := BitVec.toNat_inj.mp (by simpa [h] using size.symm)
    simp [zero,canonical]
  | cons b xs =>
    have positive : 0 < bs.length := by simp [h]
    have f := head positive
    simp only [h,List.getElem_cons_zero] at f
    have nz : x ≠ 0 := by intro zero; simp [h,zero] at size
    rw [if_neg nz]
    cases xs with
    | nil =>
      have one : x = 1 := BitVec.toNat_inj.mp (by simpa [h] using size.symm)
      by_cases b1 : b = 1
      · have f1 : first = 1 := (congrArg UInt8.toBitVec (f.symm.trans b1)).trans (by decide)
        simp [one,b1,f1,canonical]
      · have nf : first ≠ 1 := fun same => b1 (f.trans (congrArg UInt8.ofBitVec same))
        rw [if_neg (fun h => nf h.2)]; simp [canonical,b1]
    | cons c cs =>
      have n : x ≠ 1 := by intro one; simp [h,one] at size
      simp only [n,false_and,if_false,canonical]

def evaluate (v : BitVec Width) : Option Bool :=
  decode ((Circuit.wordProgram (condition (.var 0))).compute (.leaf ⟨v⟩))

theorem evaluate_eq (v : BitVec Width) : evaluate v = canonical (read v) := by
  rw [evaluate,Circuit.compute_eq]
  exact condition_eq (.var 0) (.leaf ⟨v⟩)

def choose (bs : Bytes) : Option Bool :=
  if bs.length ≤ 520 then evaluate (fromFrame (BankProgram.encodeValue 520 bs)) else none

theorem choose_eq : choose = canonical := by
  funext bs
  by_cases fits : bs.length ≤ 520
  · simp only [choose,fits,if_true,evaluate_eq,read_bank _ fits]
  · match bs with
    | [] | [_] => simp at fits
    | x::y::ys => rw [choose,if_neg fits]; rfl

@[csimp] private theorem choose_packed : choose = canonical := choose_eq

end RegScript.NanoBase.ValueTest
