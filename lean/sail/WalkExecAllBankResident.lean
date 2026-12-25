import WalkExecAllBaseSource
import SourceRegisterView

/-! A clean register supplies exactly the resident span consumed by the bank writer. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch

theorem Cells.bankSource {e : Main} {m : RAM} {lengths storage slots : Nat} {st : State}
    {site : BatchId.Site} {sites : BaseSites} {policy take reader writer cell : Nat}
    (data : Cells e lengths storage st m)
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (r : Register) :
    let xs := st.registers r
    SourceOp.Workspace e.domain m (e.v 10) e.workspace e.width ∧
    readLE m 2 (e.workspace+2016+2 * r.val) = xs.length ∧ xs.length ≤ e.width ∧
    SourceOp.Borrow e.domain m (CellWrite.residentPtr e.workspace e.width r.val) xs := by
  have slot := data.regs.view.live r
  rw [data.regs.view.clean r (by simp [ordinarySlot, data.clear])] at slot
  have fits := data.resident r
  have ws := SourceOp.workspaceOf data.regs.fields handler.arena handler.ctrl.entry
  have := handler.endPtr
  have := CellWrite.residentBound (width := e.width) r.isLt
  refine ⟨ws, slot.length, fits, ?_, ?_, slot.bytes⟩
  · unfold CellWrite.residentPtr
    omega
  intro i lo hi
  unfold CellWrite.residentPtr at lo hi
  exact ws.mapped i (by omega) (by omega)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
