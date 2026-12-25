import WalkExecAllBaseSource
import SourceRegisterView
import ExecBankShadow

/-! A bank operation reads the live slot selected by the dirty mask. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch Verifier

def CellRegion (e : Main) (p : Nat) (xs : Bytes) :=
  (e.workspace+4080 ≤ p ∧ p+xs.length ≤ e.workspace+4080+15*e.width) ∨
  (e.v 2+10590 ≤ p ∧ p+xs.length ≤ e.v 2+18390)

theorem Cells.bankSource {e : Main} {m : RAM} {lengths storage slots : Nat} {st : State}
    {site : BatchId.Site} {sites : BaseSites} {policy take reader writer cell : Nat}
    (data : Cells e lengths storage st m)
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (r : Register) :
    let xs := st.registers r
    let p := BankOp.selected m (poolBase e.v) e.workspace e.width r.val
    SourceOp.Workspace e.domain m (e.v 10) e.workspace e.width ∧
    BankOp.Slot e.domain m (poolBase e.v) e.workspace e.width r.val xs.length ∧
    SourceOp.Borrow e.domain m p xs ∧ CellRegion e p xs := by
  have slot := data.regs.view.live r
  have ws := SourceOp.workspaceOf data.regs.fields handler.arena handler.ctrl.entry
  have entry := handler.ctrl.entry
  have := handler.endPtr
  have := entry.top
  have := entry.fits 2
  have := entry.low
  have := r.isLt
  have := CellWrite.residentBound (width := e.width) r.isLt
  have len := slot.length
  have fits := slot.fits
  refine ⟨ws, ?_, ⟨?_, ?_, slot.bytes⟩, ?_⟩
  · unfold BankOp.Slot
    change (if dirtyBit e.v m r.val then _ else _)
    unfold regLength at len
    split <;> rename_i flag
    · rw [if_pos flag] at fits len
      refine ⟨?_,data.regs.fields.shadow,?_,?_,len,fits⟩
      · exact fun i lo hi => entry.stack i (by unfold poolBase at lo; omega)
          (by unfold poolBase at hi; omega)
      · unfold poolBase; omega
      exact fun i lo hi => entry.stack i (by unfold poolBase at lo; omega)
        (by unfold poolBase at hi; omega)
    rw [if_neg flag] at fits len
    exact ⟨len,fits⟩
  · change regBytes e.v e.workspace e.width r.val (dirtyBit e.v m r.val) + _ < _
    unfold regBytes
    split <;> rename_i flag
    · rw [if_pos flag] at fits
      unfold CellWrite.payload; omega
    rw [if_neg flag] at fits
    unfold CellWrite.residentPtr; omega
  · change Mapped e.domain _ (regBytes e.v e.workspace e.width r.val (dirtyBit e.v m r.val))
    unfold regBytes
    split <;> rename_i flag
    · rw [if_pos flag] at fits
      unfold CellWrite.payload
      exact fun i lo hi => entry.stack i (by omega) (by omega)
    rw [if_neg flag] at fits
    unfold CellWrite.residentPtr
    exact fun i lo hi => ws.mapped i (by omega) (by omega)
  change CellRegion e (regBytes e.v e.workspace e.width r.val (dirtyBit e.v m r.val)) _
  unfold CellRegion regBytes
  split <;> rename_i flag
  · rw [if_pos flag] at fits
    unfold CellWrite.payload; omega
  rw [if_neg flag] at fits
  unfold CellWrite.residentPtr; omega

theorem Cells.editBorrow {e : Main} {m a : RAM} {lengths storage slots : Nat} {st : State}
    {site : BatchId.Site} {sites : BaseSites} {policy take reader writer cell : Nat}
    (data : Cells e lengths storage st a)
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (r : Register) (same : readLE a 2 (e.v 2+10058) = readLE m 2 (e.v 2+10058)) :
    let p := BankOp.selected m (poolBase e.v) e.workspace e.width r.val
    SourceOp.Borrow e.domain a p (st.registers r) ∧ CellRegion e p (st.registers r) := by
  have selected : BankOp.selected a (poolBase e.v) e.workspace e.width r.val =
      BankOp.selected m (poolBase e.v) e.workspace e.width r.val := by
    unfold BankOp.selected BankOp.dirty
    rw [show readLE a 2 (poolBase e.v+1874) = readLE m 2 (poolBase e.v+1874) from same]
  rw [← selected]
  exact (data.bankSource handler r).2.2

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
