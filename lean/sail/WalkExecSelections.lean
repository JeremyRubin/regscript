import WalkExecBranchRegister
import WalkExecRangeWrites
import SourceRead

/-! Parameterize the range proof by the branch decisions it
  actually uses. A defined condition outside loops is independent of
  any residual ordinal byte. Missing sources make no such promise. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

variable {domain : Nat → Prop} {v w t u : Registers} {s : Cpu} {m a : RAM}
  {text bytes : List Nat} {pc source fuel addr p len pool : Nat}
  {sel : UInt8} {bs : List UInt8}
variable {workspace index width dirty shadow : Nat}
open ReleaseBatch
variable {caller : Registers} {back slots : Nat} {file : Register → Bytes} {flag : Bool}
variable {ord : Option Nat} {st : ReleaseMachine.State} {banks : List ReleaseMachine.Bank}
  {lengths storage : Nat}
variable {site owner : Nat}
variable {actual : Option Nat} {yes : Bool} {z : RAM} {answers : UInt8 → Option Nat → Option Bool}

def testSource (file : Register → Bytes) (banks : List ReleaseMachine.Bank)
    (sel : UInt8) (ord : Option Nat) :=
  (SourceOp.value file banks ord sel).bind (ReleaseControl.branchTruth sel)

def Agrees (answers : UInt8 → Option Nat → Option Bool) (st : ReleaseMachine.State) :=
  ∀ {sel ord yes}, answers sel ord = some yes → testSource st.registers st.banks sel ord = some yes

theorem literalKind (selected : Conditional.outcome sel ord = some yes) :
    SourceOp.Immediate sel := by
  unfold Conditional.outcome SourceOp.immediateValue at selected
  split at selected
  · exact ⟨by omega, by omega⟩
  split at selected
  · exact ⟨by omega, by omega⟩
  split at selected
  · exact ⟨by omega, by omega⟩
  contradiction

theorem Agrees.immediate (st : ReleaseMachine.State) : Agrees Conditional.outcome st := by
  intro sel ord yes selected
  obtain ⟨lo, outside⟩ := literalKind selected
  rw [testSource, SourceOp.value, dif_neg (by omega), if_neg outside]
  exact selected

theorem literalOrdinal (selected : Conditional.outcome sel ord = some yes)
    (matchOrd : ord = none ∨ ord = actual) :
    Conditional.outcome sel actual = some yes := by
  rcases matchOrd with rfl | rfl
  · have unused : sel.toNat ≠ 48 := by
      intro eq
      simp [Conditional.outcome, SourceOp.immediateValue, eq] at selected
    simpa [Conditional.outcome, SourceOp.immediateValue, unused] using selected
  exact selected

theorem sourceOrdinal (selected : testSource file banks sel ord = some yes)
    (matchOrd : ord = none ∨ ord = actual) :
    testSource file banks sel actual = some yes := by
  rcases matchOrd with rfl | rfl
  · unfold testSource SourceOp.value at selected ⊢
    split
    · rename_i small
      rwa [dif_pos small] at selected
    rename_i other
    rw [dif_neg other] at selected
    split
    · rename_i bank
      rw [if_pos bank] at selected
      unfold SourceOp.bankValue SourceOp.requested at selected ⊢
      split at selected
      · rename_i direct
        rwa [if_pos direct]
      contradiction
    rename_i otherBank
    rw [if_neg otherBank] at selected
    exact literalOrdinal selected (.inl rfl)
  exact selected

def RangeReads (text : List Nat) (domain : Nat → Prop) (v : Registers) (m : RAM)
    (answers : UInt8 → Option Nat → Option Bool) :=
  ∀ {a w site owner source sel ord actual yes}, RangeWrites v a m →
    TableArgs domain v w → ExecCall v w site owner → SourceOp.AccessCode (loadLinked text 0) source →
    answers sel ord = some yes → (ord = none ∨ ord = actual) →
    ∃ value, Conditional.Resolve text domain w a source actual sel value ∧
      value.bind (ReleaseControl.branchTruth sel) = some yes

theorem RangeReads.keep (reads : RangeReads text domain v m answers) (same : RangeWrites v a m) :
    RangeReads text domain v a answers :=
  fun later => reads (later.trans same)

theorem RangeReads.immediate : RangeReads text domain v m Conditional.outcome :=
  fun _ _ _ _ selected matchOrd =>
    ⟨_, Conditional.Resolve.immediate (literalKind selected), literalOrdinal selected matchOrd⟩

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
