import RegScript.Nano.Symbolic.Reduction
import RegScript.Nano.Symbolic.Fields

namespace RegScript.NanoBase.Symbolic.Join
open Std.Tactic.BVDecide ShaMessage

def fits (n : Nat) (x : BVExpr w) : Predicate :=
  .literal (.bin (.extract n w x) .eq (.const 0))

theorem fits_eq (n : Nat) (x : BVExpr w) (env : BVExpr.Assignment) :
    (fits n x).eval env = true ↔ (x.eval env).toNat < 2^n := by
  change ((x.eval env).extractLsb' n w == 0#w) = true ↔ _
  rw [beq_iff_eq, ← BitVec.toNat_inj, BitVec.extractLsb'_toNat, BitVec.toNat_zero,
    Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt
      (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (x.eval env).isLt), Nat.div_eq_zero_iff]
  simp

def checked (a : BVExpr m) (b : BVExpr n) (shift width : Nat) : Checked :=
  let out := fixed width (BVExpr.append a (.extract 0 shift b) (w := m+shift) rfl)
  ⟨both (fits shift b) out.valid, out.data⟩

theorem checked_eq (a : BVExpr m) (b : BVExpr n) (shift width : Nat)
    (env : BVExpr.Assignment) (lo : 1 ≤ width) (hi : width ≤ 8) :
    (checked a b shift width).eval env =
      if (b.eval env).toNat < 2^shift then
        CSource.ReleaseFieldOps.fixed
          ((a.eval env).toNat * 2^shift + (b.eval env).toNat) width
      else none := by
  let x : BVExpr (m+shift) := .append a (.extract 0 shift b) rfl
  have test : (checked a b shift width).eval env =
      if (fits shift b).eval env then (fixed width x).eval env else none := by
    change (if ((fits shift b).eval env && (fixed width x).valid.eval env) then
      some (readValue env (fixed width x).data) else none) = _
    cases (fits shift b).eval env <;> rfl
  simp only [test, fixed_eq _ _ _ lo hi, fits_eq]
  split
  · rename_i h
    simp only [x, BVExpr.eval_append, BVExpr.eval_extract, BitVec.toNat_append,
      BitVec.extractLsb'_toNat, Nat.shiftRight_zero, Nat.mod_eq_of_lt h]
    rw [← Nat.shiftLeft_add_eq_or_of_lt h, Nat.shiftLeft_eq]
  · rfl

def compile (a b : Value) (shift width : Nat) : Option Checked := do
  guard (a.length ≤ 8 ∧ b.length ≤ 8 ∧ shift ≤ 64 ∧ 1 ≤ width ∧ width ≤ 8)
  return checked (ByteOutput.pack a.reverse) (ByteOutput.pack b.reverse) shift width

theorem compile_eq (a b : Value) (shift width : Nat) (env : BVExpr.Assignment) :
    (compile a b shift width).bind (Checked.eval env) =
      (if a.length ≤ 8 ∧ b.length ≤ 8 then
        CSource.ReleaseFieldOps.joinedSpec (readValue env a) (readValue env b) shift width
      else none) := by
  simp only [compile, CSource.ReleaseFieldOps.joinedSpec, guard]
  by_cases size : a.length ≤ 8 ∧ b.length ≤ 8
  · rw [if_pos size]
    simp only [size.1, size.2, true_and]
    by_cases sh : shift ≤ 64
    · simp only [sh, true_and]
      by_cases ok : 1 ≤ width ∧ width ≤ 8
      · simp only [if_pos ok, bind, pure, Option.bind_some, checked_eq _ _ _ _ _ ok.1 ok.2,
          pack_eq, List.map_reverse, List.reverse_reverse, readValue]
        split <;> rename_i h <;> simp only [h, ↓reduceIte] <;> rfl
      · rw [if_neg ok]
        split
        · simp only [bind, pure, Option.bind_some, CSource.ReleaseFieldOps.fixed,
            ← and_assoc, ok, false_and, ↓reduceIte]
          rfl
        · rfl
    · simp only [sh, false_and, ↓reduceIte]; rfl
  · rw [if_neg size, if_neg (fun h => size ⟨h.1,h.2.1⟩)]
    rfl

end RegScript.NanoBase.Symbolic.Join
