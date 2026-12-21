import RegScript.Nano.Hashing.ShaMessage

namespace RegScript.NanoBase.ByteOutput
open Std.Tactic.BVDecide ShaMessage

/-- The first output byte occupies bits zero through seven. -/
def pack : (xs : List ByteExpr) → BVExpr (8 * xs.length)
  | [] => .const 0
  | x :: xs => .append (pack xs) x (by simp [Nat.mul_succ])

def read (n : Nat) (x : BitVec (8*n)) : Bytes :=
  List.ofFn fun i : Fin n => UInt8.ofBitVec (x.extractLsb' (8*i.val) 8)

private theorem field (bs : List ByteExpr) (a : BVExpr.Assignment) (i : Nat) (hi : i < bs.length) :
    ((pack bs).eval a).extractLsb' (8*i) 8 = (bs[i]).eval a := by
  induction bs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => simp only [pack, BVExpr.eval_append, Nat.mul_zero,
        BitVec.extractLsb'_append_eq_right, List.getElem_cons_zero]
    | succ i =>
      simp only [pack, BVExpr.eval_append, Nat.mul_succ, List.getElem_cons_succ]
      rw [BitVec.extractLsb'_append_eq_of_le (by omega), Nat.add_sub_cancel]
      exact ih i (by simpa using hi)

theorem read_eq (xs : List ByteExpr) (a : BVExpr.Assignment) :
    read xs.length ((pack xs).eval a) = xs.map (byte a) := by
  apply List.ext_getElem
  · simp [read]
  · intro i h₁ h₂
    simp only [read, List.getElem_ofFn, List.getElem_map]
    apply UInt8.toBitVec_inj.mp
    exact field xs a i (by simpa using h₂)

end RegScript.NanoBase.ByteOutput
