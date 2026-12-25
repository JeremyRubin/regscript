import WalkExecAllBankResident
import WalkExecAllSliceEntry
import ExecBankCellCode

/-! The register view and the bank table identify the live source slot. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl Verifier CSource.Charge

variable {e : Main} {v : Registers} {m : RAM} {k : Scope} {b : UInt8}
  {lengths storage slots pos cursor cost pc : Nat} {site : BatchId.Site} {sites : BaseSites}
  {policy take reader writer cell : Nat} {work : Work} {calls : UInt32}
  {st : State} {rest : Bytes}

theorem Cells.editSource
    (data : Cells e lengths storage st m)
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (caller : SliceCaller e v pc b m) (dst : b.toNat%16 < 15) :
    BankOp.EditSource e.domain v m (poolBase e.v) e.workspace e.width (b.toNat%16)
      (st.registers ⟨b.toNat%16,dst⟩).length := by
  let r : Register := ⟨b.toNat%16,dst⟩
  obtain ⟨ws, slot, _⟩ := data.bankSource handler r
  have entry := handler.ctrl.entry
  have := entry.top
  have := entry.fits 2
  have := entry.room
  have := entry.machine
  have := handler.space.room
  have := caller.machine
  refine ⟨dst, caller.dst, by omega, fun i lo hi => entry.mapped i (by omega) (by omega),
    ?_, by unfold poolBase; omega, by unfold poolBase; omega, ?_, ?_, slot⟩
  · rw [caller.machine]
    exact data.regs.fields.pool
  · intro i lo hi
    unfold poolBase at lo hi
    exact entry.stack i (by omega) (by omega)
  rw [caller.machine]
  exact ws

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
