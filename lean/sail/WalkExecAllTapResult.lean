import WalkExecAllArithModel
import WalkExecAllOrdinaryFields
import ExecTapData

/-! TAPBRANCH resolves a node and a numeric depth before checking the
  selected bank. Only the oldest entries participate, and every parent
  counts three blocks. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

open ReleaseBatch ReleaseControl Verifier CSource.Charge

set_option maxRecDepth 32768
set_option maxHeartbeats 1200000

open Extensions.TapPath

theorem tapFields {b : UInt8} {args rest : Bytes}
    (read : Extensions.Opcode.tapBranch.frame (b.toNat%16) ((0x32::args)++rest) =
      some (.op (0x32::args) rest)) :
    b.toNat%16 < 15 ∧ ∃ src id sel, args = [src,id,sel] := by
  simp only [Extensions.Opcode.frame] at read
  split at read
  · refine ⟨by assumption, ?_⟩
    have size := fixedWidth (n := 4) (tail := (0x32::args)++rest)
      (args := 0x32::args) (rest := rest) read
    match args with
    | [src,id,sel] => exact ⟨src,id,sel,rfl⟩
    | [] | [_] | [_,_] | _::_::_::_::_ => simp at size
  contradiction

def tapCommitted (st : State) (id : UInt8) (bank : ReleaseMachine.Bank) (depth : Nat) : State :=
  {st with banks := st.banks.set id.toNat {bank with values := bank.values.drop depth}
           remaining := st.remaining - Compute.path 128 depth 0
           hashCalls := st.hashCalls + depth
           hashBlocks := st.hashBlocks + 3*depth}

def tapResult (st : State) (id : UInt8) (depth : Nat) (node : Bytes) :
    Option (ReleaseMachine.Bank × Bytes) := do
  let bank ← st.banks[id.toNat]?
  guard (fixed32 bank ∧ depth ≤ 128 ∧ depth ≤ bank.values.length)
  guard (Compute.path 128 depth 0 ≤ st.remaining)
  guard ((bank.values.take depth).all fun v => v.length == 32)
  return (bank, (bank.values.take depth).foldl parent node)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
