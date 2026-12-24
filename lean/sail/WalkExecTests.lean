import WalkExecVerifyInstruction
import WalkExecSelections

/-! Separate IF's choice of arm from VERIFY's successful span
  cost. The latter can accept nonzero values of arbitrary width. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

open ReleaseBatch

structure Tests where
  branch : UInt8 → Option Nat → Option Bool
  verify : UInt8 → Option Nat → Option Nat

def Tests.immediate : Tests := ⟨Conditional.outcome, fun _ _ => none⟩

def Tests.sources (file : Register → Bytes) (banks : List ReleaseMachine.Bank) : Tests :=
  ⟨testSource file banks, fun sel ord => verifyCost (SourceOp.value file banks ord sel)⟩

def initialTest (dir : ReleaseControl.Directory) :=
  Tests.sources (fun _ => []) (ReleaseInterpreter.initialBanks dir.banks)

structure MatchesTests (answers : Tests) (st : ReleaseMachine.State) : Prop where
  branch : Agrees answers.branch st
  verify : ∀ {sel ord cost}, answers.verify sel ord = some cost →
    verifyCost (SourceOp.value st.registers st.banks ord sel) = some cost

theorem MatchesTests.sources (st : ReleaseMachine.State) :
    MatchesTests (Tests.sources st.registers st.banks) st :=
  ⟨fun h => h, fun h => h⟩

theorem MatchesTests.immediate (st : ReleaseMachine.State) : MatchesTests Tests.immediate st :=
  ⟨Agrees.immediate st, fun h => by contradiction⟩

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
