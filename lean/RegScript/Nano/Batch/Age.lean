import RegScript.Nano.Storage.PinnedWord
import RegScript.Nano.Operand.Store
import RegScript.ReleaseBatch

namespace RegScript.NanoBase.BatchAge
open Std.Tactic.BVDecide

/-- The low word contains the previous uint32 bank age. The high word
contains a canonical unsigned zigzag delta assembled from the program. -/
def expression : BVExpr 33 :=
  let x : BVExpr 64 := .var 0
  let old : BVExpr 33 := .append (.const 0#1) (.extract 0 32 x) rfl
  let half : BVExpr 33 := .append (.const 0#2) (.extract 33 31 x) rfl
  let sign : BVExpr 33 := .append (.const 0#32) (.extract 32 1 x) rfl
  let mask : BVExpr 33 := .bin (.un .not sign) .add (.const 1)
  .bin old .add (.bin half .xor mask)

private def expected (x : BitVec 64) : BitVec 33 :=
  let old := (x.extractLsb' 0 32).setWidth 33
  let half := (x.extractLsb' 33 31).setWidth 33
  if x.getLsbD 32 then old-half-1 else old+half

theorem expression_eq (x : BitVec 64) : expression.eval (.leaf ⟨x⟩) = expected x := by
  simp only [expression,BVExpr.eval_bin,BVExpr.eval_un,BVExpr.eval_append,BVExpr.eval_extract,
    BVExpr.eval_const,BVBinOp.eval_add,BVBinOp.eval_xor,BVUnOp.eval_not]
  rw [show (BVExpr.var (w := 64) 0).eval (.leaf ⟨x⟩) = x from rfl]
  unfold expected
  have sign : x.extractLsb' 32 1 = BitVec.ofBool (x.getLsbD 32) := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [show i = 0 by omega]
  simp only [sign, BitVec.setWidth_eq_append (by decide : 32 ≤ 33),
    BitVec.setWidth_eq_append (by decide : 31 ≤ 33)]
  cases x.getLsbD 32 with
  | false => simp
  | true =>
    rw [if_pos rfl, show ~~~(0#32 ++ BitVec.ofBool true) + 1 = BitVec.allOnes 33 by decide,
      BitVec.xor_allOnes, BitVec.not_eq_neg_add, BitVec.sub_eq_add_neg, ← BitVec.add_assoc]
    simp only [BitVec.add_neg_eq_sub]
    rfl

/-- Only ages in the machine's uint32 domain can address a live bank
cell. A negative mathematical result maps above every valid index;
a positive overflow does the same, without truncating back to zero. -/
theorem address (old encoded : BitVec 32) (cap : Nat) (bounded : cap<2^32) :
    let raw := (expected (encoded ++ old)).toNat
    let age := ReleaseBatch.nextAge old.toNat encoded.toNat
    (raw≤cap ↔ 0≤age ∧ age≤(cap : Int)) ∧ (raw≤cap → (raw : Int)=age) := by
  have formula : expected (encoded ++ old) =
      if encoded.getLsbD 0 then old.setWidth 33-(encoded >>> 1).setWidth 33-1
      else old.setWidth 33+(encoded >>> 1).setWidth 33 := by
    have half : ((encoded ++ old).extractLsb' 33 31).setWidth 33 = (encoded >>> 1).setWidth 33 := by
      rw [BitVec.extractLsb'_append_eq_of_le (by decide)]
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
      have := encoded.isLt
      omega
    simp only [expected, BitVec.extractLsb'_append_eq_right, half, BitVec.getLsbD_append]
    rfl
  have parity : encoded.getLsbD 0=decide (encoded.toNat%2=1) := by
    exact Nat.testBit_zero encoded.toNat
  have left := old.isLt
  have right := encoded.isLt
  dsimp only
  rw [formula,parity]
  simp only [ReleaseBatch.nextAge,ReleaseBatch.delta]
  by_cases even : encoded.toNat%2=0
  · simp [even,BitVec.toNat_setWidth_of_le (by decide : 32≤33),BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow] <;> omega
  · have odd : encoded.toNat%2=1 := by omega
    simp [odd,BitVec.toNat_setWidth_of_le (by decide : 32≤33),BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow] <;> omega

def width := (Circuit.wordProgram expression).size

def body (src : Layout 64 m) (work : Layout width m) (dst : Layout 33 m) : Body m :=
  PinnedWord.body id expression src work dst

theorem body_eq (src : Layout 64 m) (work : Layout width m) (dst : Layout 33 m) (f : Frame m)
    (away : OperandFrame.before src work) (out : OperandFrame.before work dst) :
    ∃ g, run (body src work dst) f = some g ∧
      CandidateProbe.bits (dst.get g) = expected (CandidateProbe.bits (src.get f)) ∧
      ∀ i, dst.localPin i=none → work.localPin i=none → g i=f i := by
  obtain ⟨g,ran,val,keep⟩ := PinnedWord.body_eq id expression src work dst f away out
  exact ⟨g,ran,val.trans (expression_eq _),keep⟩

end RegScript.NanoBase.BatchAge
