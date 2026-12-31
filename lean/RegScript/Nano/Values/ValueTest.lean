import RegScript.Nano.Values.RowTruth
import RegScript.ReleaseControl

namespace RegScript.NanoBase.ValueTest
open Std.Tactic.BVDecide CompiledMerkle ShaMessage ValueProgram ReleaseControl

private def strict (s : ByteExpr) : Bit :=
  let reg := band (same (.bin s .and (.const 240)) (.const 0)) (.un .not (same s (.const 15)))
  .bin reg .or (.un .not (same (.bin s .and (.const 192)) (.const 0)))

private def zeroVector (s : ByteExpr) : Bit := same (.bin s .and (.const 240)) (.const 32)
private def wrongSize (v : Row) : Bit := Field.nonzero (.bin (length v) .xor (.const 8))

/-- The high bit accepts the selector and width. The low bit selects
the arm, ignoring bytes past the live length. -/
def condition (s : ByteExpr) (v : Row) : BVExpr 2 :=
  let valid : Bit := .un .not (band (strict s) (wrongSize v))
  .append valid (band (.un .not (zeroVector s)) (RowTruth.truth v)) rfl

def decode (v : BitVec 2) : Option Bool := if v.getLsbD 1 then some (v.getLsbD 0) else none

theorem condition_eq (s : ByteExpr) (v : Row) (a : BVExpr.Assignment) :
    decode ((condition s v).eval a) = branchTruth (byte a s) (read (v.eval a)) := by
  have neg (x : Bit) : flag a (.un .not x) = !flag a x := by simp [flag]
  have combine (x y : Bit) : flag a (.bin x .or y) = (flag a x || flag a y) := by simp [flag]
  have finite : ∀ i : Fin 256, let x := UInt8.ofFin i
      ((((x &&& 240) == 0) && !(x == 15)) || !((x &&& 192) == 0)) =
        (decide (i.val < 15) || decide (i.val ≥ 64)) ∧
      (!((x &&& 240) == 32)) = (decide (i.val < 32) || decide (i.val ≥ 48)) := by decide +kernel
  have tags :
      flag a (strict s) = (decide ((byte a s).toNat < 15) || decide ((byte a s).toNat ≥ 64)) ∧
      flag a (.un .not (zeroVector s)) =
        (decide ((byte a s).toNat < 32) || decide ((byte a s).toNat ≥ 48)) := by
    simp only [strict,zeroVector,combine,band_eq,neg,same_eq]
    exact finite (byte a s).toFin
  have size : flag a (wrongSize v) = ((read (v.eval a)).length != 8) := by
    rw [wrongSize,flag,Field.nonzero_eq,length_read]
    change decide ((((length v).eval a) ^^^ 8#10).toNat ≠ 0) = (((length v).eval a).toNat != 8)
    generalize (length v).eval a = x
    have k : (x ^^^ 8#10 = 0) ↔ x = 8#10 := by bv_normalize
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,bne_iff_ne]
    exact not_congr (show (x ^^^ 8#10).toNat = (0#10).toNat ↔ x.toNat = (8#10).toNat from
      BitVec.toNat_inj.trans (k.trans BitVec.toNat_inj.symm))
  have pair (x y : Bit) : decode ((x.eval a) ++ (y.eval a)) =
      if flag a x then some (flag a y) else none := by
    unfold flag decode
    rw [BitVec.getLsbD_append,BitVec.getLsbD_append]
    rfl
  rw [condition,BVExpr.eval_append,pair,neg,band_eq,tags.1,size,band_eq,tags.2,RowTruth.any_eq]
  unfold branchTruth
  generalize (decide ((byte a s).toNat < 15) || decide ((byte a s).toNat ≥ 64)) = reg
  generalize (decide ((byte a s).toNat < 32) || decide ((byte a s).toNat ≥ 48)) = live
  generalize ((read (v.eval a)).length != 8) = bad
  cases reg <;> cases live <;> cases bad <;> rfl

def evaluate (s : UInt8) (v : BitVec Width) : Option Bool :=
  decode ((Circuit.wordProgram (condition (.var 0) (.var 1))).compute
    (.branch 1 (.leaf ⟨s.toBitVec⟩) (.leaf ⟨v⟩)))

theorem evaluate_eq (s : UInt8) (v : BitVec Width) : evaluate s v = branchTruth s (read v) := by
  rw [evaluate,Circuit.compute_eq]
  exact condition_eq (.var 0) (.var 1) (.branch 1 (.leaf ⟨s.toBitVec⟩) (.leaf ⟨v⟩))

def choose (s : UInt8) (bs : Bytes) : Option Bool :=
  if bs.length ≤ 520 then evaluate s (fromFrame (BankProgram.encodeValue 520 bs))
  else branchTruth s bs

@[csimp] theorem choose_eq : choose = branchTruth := by
  funext s bs
  unfold choose
  split
  · rename_i fits; rw [evaluate_eq,read_bank _ fits]
  · rfl

end RegScript.NanoBase.ValueTest
