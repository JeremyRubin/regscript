import WalkExecAllArgSaved
import WalkExecAllArgBankState

/-! The visitor's caller accepts a complete updated state on success.
  Failure restores the original continuation without exposing a state. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch Verifier BatchId CSource.Charge

variable {e : Main} {m a z : RAM} {w t u : Registers} {s : Cpu}
  {lengths storage slots p len pc fuel remaining selector n src index first j : Nat}
  {id arity b : UInt8} {work : Work} {calls : UInt32} {st next : State}
  {bs tail rest xs : Bytes} {bank : ReleaseMachine.Bank} {shape : ReleaseDirectory.Bank}
  {l : Site} {reader take writePC cell helper cursor : Nat}

def ArgBankPost (e : Main) (lengths storage : Nat) (l : Site) (w : Registers)
    (pc : Nat) (m : RAM) (p len : Nat) (id arity : UInt8)
    (work : Work) (calls : UInt32) (remaining : Nat) (rest : Bytes)
    (result : Option State) (back : Cpu) :=
  ∃ a, ArgWrites e.v w e.workspace e.width a m ∧
    match result with
    | none => Batch.CallResult e.text e.domain back w pc a false
    | some st => ∃ next : Work, ∃ fuel t, next.spent + next.remaining = work.spent + work.remaining ∧
        ArgBankState e lengths storage w a p len id arity next calls rest st ∧ ArgSaved e a m ∧
        Batch.Iteration e.text e.domain back l w pc (poolBase e.v) (row e.v id.toNat)
          fuel remaining arity t a

theorem ArgBankPost.prefix {result : Option State} {fee : Work}
    (post : ArgBankPost e lengths storage l w pc a p len id arity fee calls remaining rest result s)
    (writes : ArgWrites e.v w e.workspace e.width a m) (saved : ArgSaved e a m)
    (total : fee.spent + fee.remaining = work.spent + work.remaining) :
    ArgBankPost e lengths storage l w pc m p len id arity work calls remaining rest result s := by
  obtain ⟨z,later,out⟩ := post
  refine ⟨z,later.trans writes,?_⟩
  cases result with
  | none => exact out
  | some st =>
    obtain ⟨after,f,t,sum,mem,kept,iter⟩ := out
    exact ⟨after,f,t,sum.trans total,mem,kept.trans saved,iter⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
