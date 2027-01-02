import Execution.Audit
import RegScript.RV64
import RegScript.Extensions.Instructions

/-! The RV scanner and executor use the same unsigned range test for
the seven TXGET fields that consume an index byte. -/
namespace RegScript.RV64.SailProof.ExtensionOp.TxGet

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def indexFlag (field : Nat) := if 6 ≤ field ∧ field ≤ 12 then 1 else 0

theorem indexFlag_eq (field : UInt8) :
    rv.ltU (rv.plus field.toNat (2^64-6)) 7 = indexFlag field.toNat :=
  (show ∀ i : Fin 256, rv.ltU (rv.plus i.val (2^64-6)) 7 = indexFlag i.val
    by decide +kernel) field.toFin

theorem txShape (field : UInt8) :
    (match Extensions.query field with
    | none => 14 < field.toNat
    | some (.direct _) => indexFlag field.toNat = 0 ∧ field.toNat ≤ 14
    | some (.indexed _) => indexFlag field.toNat = 1 ∧ field.toNat ≤ 14) := by
  have count : ∀ i : Fin 256,
      (match Extensions.query (UInt8.ofFin i) with
      | none => decide (14 < i.val)
      | some (.direct _) => decide (indexFlag i.val = 0 ∧ i.val ≤ 14)
      | some (.indexed _) => decide (indexFlag i.val = 1 ∧ i.val ≤ 14)) = true := by decide +kernel
  have eq := count field.toFin
  change (match Extensions.query field with
    | none => decide (14 < field.toNat)
    | some (.direct _) => decide (indexFlag field.toNat = 0 ∧ field.toNat ≤ 14)
    | some (.indexed _) => decide (indexFlag field.toNat = 1 ∧ field.toNat ≤ 14)) = true at eq
  cases q : Extensions.query field with
  | none => simp [q] at eq; exact eq
  | some x => cases x <;> simp [q] at eq <;> exact eq

run_cmd auditExecution

end RegScript.RV64.SailProof.ExtensionOp.TxGet
