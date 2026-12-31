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

theorem txFields
    (read : Extensions.Opcode.txGet.frame (b.toNat%16) ((0x30::args)++rest) =
      some (.op (0x30::args) rest)) :
    ∃ field sel, args = field :: suffix field.toNat sel [] ∧ field.toNat ≤ 14 := by
  cases args with
  | nil =>
    cases rest with
    | nil => contradiction
    | cons field rest =>
      simp only [List.cons_append,List.nil_append,Extensions.Opcode.frame,List.getElem?_cons_succ,
        List.getElem?_cons_zero,bind,Option.bind] at read
      cases q : Extensions.query field with
      | none => simp [q] at read
      | some x =>
        rw [q] at read
        cases x with
        | direct f =>
          have bad := fixedWidth (n := 2) (tail := 0x30::field::rest) (args := [0x30])
            (rest := field::rest) read
          contradiction
        | indexed f =>
          have bad := fixedWidth (n := 3) (tail := 0x30::field::rest) (args := [0x30])
            (rest := field::rest) read
          contradiction
  | cons field tail =>
    have shape := txShape field
    simp only [List.cons_append,Extensions.Opcode.frame,List.getElem?_cons_succ,
      List.getElem?_cons_zero,bind,Option.bind] at read
    cases q : Extensions.query field with
    | none => simp [q] at read
    | some x =>
      rw [q] at shape read
      cases x with
      | direct f =>
        change indexFlag field.toNat = 0 ∧ field.toNat ≤ 14 at shape
        have size := fixedWidth (n := 2) (tail := 0x30::field::(tail++rest))
          (args := 0x30::field::tail) (rest := rest) read
        simp only [List.length_cons] at size
        exact ⟨field,0,by simp [suffix,shape.1,List.length_eq_zero_iff.mp (show tail.length = 0 by omega)],shape.2⟩
      | indexed f =>
        change indexFlag field.toNat = 1 ∧ field.toNat ≤ 14 at shape
        have size := fixedWidth (n := 3) (tail := 0x30::field::(tail++rest))
          (args := 0x30::field::tail) (rest := rest) read
        match tail with
        | [sel] => exact ⟨field,sel,by simp [suffix,shape.1],shape.2⟩
        | [] | _::_::_ => simp at size

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
