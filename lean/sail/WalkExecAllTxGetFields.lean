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

theorem txShape (field : UInt8) :
    (match Extensions.query field with
    | none => 12 < field.toNat
    | some (.direct _) => field.toNat < 6
    | some (.indexed _) => 6 ≤ field.toNat ∧ field.toNat ≤ 12) := by
  have count : ∀ i : Fin 256,
      (match Extensions.query (UInt8.ofFin i) with
      | none => decide (12 < i.val)
      | some (.direct _) => decide (i.val < 6)
      | some (.indexed _) => decide (6 ≤ i.val ∧ i.val ≤ 12)) = true := by decide +kernel
  have eq := count field.toFin
  change (match Extensions.query field with
    | none => decide (12 < field.toNat)
    | some (.direct _) => decide (field.toNat < 6)
    | some (.indexed _) => decide (6 ≤ field.toNat ∧ field.toNat ≤ 12)) = true at eq
  cases q : Extensions.query field with
  | none => simp [q] at eq; exact eq
  | some x => cases x <;> simp [q] at eq <;> exact eq

theorem txFields
    (read : Extensions.Opcode.txGet.frame (b.toNat%16) ((0x30::args)++rest) =
      some (.op (0x30::args) rest)) :
    ∃ field sel, args = field :: suffix field.toNat sel [] ∧ field.toNat ≤ 12 := by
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
        change field.toNat < 6 at shape
        have size := fixedWidth (n := 2) (tail := 0x30::field::(tail++rest))
          (args := 0x30::field::tail) (rest := rest) read
        simp only [List.length_cons] at size
        exact ⟨field,0,by simp [suffix,shape,List.length_eq_zero_iff.mp (show tail.length = 0 by omega)],by omega⟩
      | indexed f =>
        change 6 ≤ field.toNat ∧ field.toNat ≤ 12 at shape
        have size := fixedWidth (n := 3) (tail := 0x30::field::(tail++rest))
          (args := 0x30::field::tail) (rest := rest) read
        match tail with
        | [sel] => exact ⟨field,sel,by simp [suffix,Nat.not_lt.mpr shape.1],shape.2⟩
        | [] | _::_::_ => simp at size

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
