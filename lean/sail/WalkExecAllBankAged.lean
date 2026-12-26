import WalkExecAllBankFields
import WalkExecAllSliceEntry
import WalkExecAllWriteState
import ExecBankAged

/-! Continuation after a resolved READ or replacement age. The live
  count is checked by the continuation for non-cursor operands. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl Verifier CSource.Charge BankSemantics

variable {e : Main} {k : Scope} {st : State} {s : Cpu} {v w u : Registers}
  {m a z : RAM} {lengths storage slots pos cursor pc start id op fuel : Nat}
  {b tag : UInt8} {work : Work} {calls : UInt32} {bs tail rest : Bytes}
  {age : Option BankAge} {bank : ReleaseMachine.Bank}
  {policy take reader writer cell : Nat} {sites : BaseSites} {site : BatchId.Site}
  {effects : ReleaseControl.Effects State} {defs : List Routine}

def BankAged (e : Main) (lengths storage start op : Nat)
    (effects : ReleaseControl.Effects State) (defs : List Routine) :=
  ∀ {k pos rest st m work calls cursor b v pc id bank age u s fuel},
    WriteState e lengths storage k pos rest st m work calls cursor →
    SliceCaller e v pc b m → ∀ dst : b.toNat%16 < 15,
    st.banks[id]? = some bank →
    BankOp.Aged e.domain v u pc m id op (poolBase e.v) age →
    Link.AtPC e.text e.domain s fuel (start+(if op = 0 then 248 else 37)) u m →
    Run (e.model (invariant e (Cells e lengths storage)) effects defs) s
      (indexed b id (decide (op = 6)) dst age st)
      (e.live (invariant e (Cells e lengths storage)) k pos rest)

theorem BankSemantics.indexed_invalid {selector age : Nat}
    (found : st.banks[id]? = some bank) (dst : b.toNat%16 < 15)
    (replace : Bool) (bad : bank.values.length ≤ age) :
    indexed b id replace dst age {st with ages := st.ages.set ((selector-1)/2) age} = none := by
  cases replace
  · simp [indexed, found, BankStorage.peek, List.getElem?_eq_none
      (show bank.values.reverse.length ≤ age by simpa using bad)]
  simp [indexed, found, Nat.not_lt_of_ge bad, store]

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
