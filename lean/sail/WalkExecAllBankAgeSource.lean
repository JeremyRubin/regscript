import WalkExecAllBankResident
import WalkExecAllSliceEntry
import ExecBankAgeRegisterSource

/-! Register ages use the live slot independently of the destination. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open ReleaseBatch ReleaseControl Verifier CSource.Charge

variable {e : Main} {m a z : RAM} {lengths storage slots id first next i j p : Nat}
  {b c : ReleaseDirectory.Bank} {bank : ReleaseMachine.Bank} {banks : List ReleaseMachine.Bank}
  {change : Option (Nat × Bytes)} {values : List Bytes} {st : State} {xs : Bytes}
  {site : BatchId.Site} {sites : BaseSites} {policy take reader writer cell : Nat}
variable {k : Scope} {pos cursor pc fuel start entry store ret fwd age reg : Nat}
  {s back : Cpu} {v u w : Registers} {rest : Bytes} {work : Work} {calls : UInt32}
  {op : UInt8} {effects : ReleaseControl.Effects State} {defs : List Routine}

theorem Cells.bankAgeSource
    (data : Cells e lengths storage st m)
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (caller : SliceCaller e v pc op m) (r : Register) :
    BankOp.Age.RegisterSource e.domain v m (poolBase e.v) r.val (st.registers r) := by
  obtain ⟨ws,slot,value,region⟩ := data.bankSource handler r
  have entry := handler.ctrl.entry
  have := entry.top
  have := entry.fits 2
  have := entry.low
  rw [← caller.machine] at ws
  refine ⟨by unfold poolBase; omega,?_,e.workspace,e.width,ws,slot,value,?_⟩
  · intro i lo hi
    unfold poolBase at lo hi
    exact entry.stack i (by omega) (by omega)
  have := caller.sp
  have := handler.space.cells
  unfold CellRegion at region
  unfold BankOp.base
  omega

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
