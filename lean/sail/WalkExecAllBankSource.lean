import WalkExecAllBankResident
import WalkExecAllSliceEntry
import ExecBankCellCode

/-! The register view and the bank table identify one clean resident source. -/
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
  obtain ⟨ws, size, fits, _⟩ := data.bankSource handler r
  have entry := handler.ctrl.entry
  have := entry.top
  have := entry.fits 2
  have := entry.room
  have := entry.machine
  have := handler.space.room
  have := caller.machine
  have clean := data.regs.view.clean r (by simp [ordinarySlot, data.clear])
  let probe := put e.v 12 (e.v 2-16)
  have machine : probe 10 = e.v 10 := rfl
  have scratch : e.v 2-writerDepth ≤ probe 12 ∧ probe 12+16 ≤ e.v 2 := by
    change e.v 2-writerDepth ≤ e.v 2-16 ∧ e.v 2-16+16 ≤ e.v 2
    omega
  have pool := data.banks (RangeWrites.refl e.v m).store (RangeWrites.refl e.v m) machine scratch
  refine ⟨dst, caller.dst, by omega, fun i lo hi => entry.mapped i (by omega) (by omega),
    ?_, by unfold poolBase; omega, by unfold poolBase; omega, ?_, clean, ?_, size, fits⟩
  · rw [caller.machine]
    exact pool.pointer
  · intro i lo hi
    unfold poolBase at lo hi
    exact entry.stack i (by omega) (by omega)
  rw [caller.machine]
  exact ws

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
