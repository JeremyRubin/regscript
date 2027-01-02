import WalkExecAllArithModel
import WalkExecAllOrdinaryFields
import ExecExtensionTxGet

/-! Only assigned TXGET selectors reach the instruction body. A direct
  query consumes no index. An indexed one consumes exactly one tag. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

open Verifier

set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open ReleaseBatch ReleaseControl Verifier CSource.Charge

variable {b field sel : UInt8} {args rest xs : Bytes}

open ExtensionOp.TxGet

theorem txFields {tag : UInt8}
    (read : Extensions.Opcode.txGet.frame (b.toNat%16) ((tag::args)++rest) =
      some (.op (tag::args) rest)) :
    ∃ sel, args = suffix (tag % 16).toNat sel [] ∧ (tag % 16).toNat ≤ 14 := by
  let field := tag % 16
  have shape := txShape field
  simp only [List.cons_append, Extensions.Opcode.frame, List.head?_cons, bind, Option.bind] at read
  cases q : Extensions.query (tag % 16) with
  | none => simp [q] at read
  | some x =>
    unfold field at shape
    rw [q] at shape read
    cases x with
    | direct f =>
      change indexFlag field.toNat = 0 ∧ field.toNat ≤ 14 at shape
      have size := fixedWidth (n := 1) (tail := tag::(args++rest)) (args := tag::args) (rest := rest) read
      simp only [List.length_cons] at size
      exact ⟨0,by rw [suffix,if_pos shape.1,List.length_eq_zero_iff.mp (show args.length = 0 by omega)],shape.2⟩
    | indexed f =>
      change indexFlag field.toNat = 1 ∧ field.toNat ≤ 14 at shape
      have size := fixedWidth (n := 2) (tail := tag::(args++rest)) (args := tag::args) (rest := rest) read
      match args with
      | [sel] => exact ⟨sel,by rw [suffix,if_neg (by rw [shape.1]; decide)],shape.2⟩
      | [] | _::_::_ => simp at size

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
