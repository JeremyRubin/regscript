import WalkExecAllPushReturn
import WalkExecAllPushUpdated
import WalkExecAllPushGeometry
import WalkExecAllPushBanks

/-! A non-overwriting append changes only bank zero. Rebuild the
  logical and physical bank views after each successful MOVE. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl Verifier

variable {e : Main} {lengths storage slots first ptr : Nat} {st : State}
  {a m : RAM} {u : Registers} {xs : Bytes}
  {bank : ReleaseMachine.Bank} {banks : List ReleaseMachine.Bank} {b : ReleaseDirectory.Bank}

theorem Cells.pushed {cost : Nat}
    (data : Cells e lengths storage st a)
    (entry : DequeCaller e.domain e.v e.caller e.pc)
    (space : MoveSpace e.domain e.v (e.caller 11) e.program.length e.bytes.length e.workspace e.width)
    (arena : ArenaSpace e.domain e.v e.workspace slots e.width)
    (gap : e.workspace+workspaceSize slots e.width ≤ e.v 2-execStackDepth ∨ e.v 2+22576 ≤ e.workspace)
    (head : st.banks = bank :: banks)
    (decl : (residentBanks e.dir.banks)[0]? = some b)
    (read : ReadStep e.v m a)
    (pass : PushOp.Permitted bank xs) (sp : e.v 2-writerDepth ≤ u 2 ∧ u 2 ≤ e.v 2)
    (current : PushOp.Bank e.domain m (poolBase e.v) lengths storage bank b first) :
    let i := Deque.index first bank.values.length b.capacity
    let dest := SourceOp.slotPtr storage b i
    let out := PushOp.written u m (poolBase e.v) lengths storage ptr xs bank b first
    PushProtected e lengths i dest xs.length b →
    SourceOp.Borrow e.domain (PushOp.lengthRAM (PushOp.saved u m) b lengths i dest xs.length) ptr xs →
    PushWrites e (u 2) out m →
    Cells e lengths storage (afterPush st cost ({bank with values := bank.values ++ [xs]}::banks)) out := by
  intro i dest out safe borrowed changes
  have rows := data.rows.ranged entry read.range
  have fits := data.fits
  have old : MoveBanks e.domain e.v m e.workspace e.width lengths storage st.banks :=
    fun later => data.banks (later.trans read.range.store)
  rw [head] at rows fits old
  have regs := data.regs.afterControl arena entry (depth := writerDepth) (by omega) read.range
  have := changes.top
  have clear := read.range.store.preserve entry space data.clear
  have after := safe.pushRows (ptr := ptr) rows current decl pass sp space.room
  have updated : MoveBanks e.domain e.v out e.workspace e.width lengths storage
      ({bank with values := bank.values ++ [xs]}::banks) :=
    pushBanks (e := e) entry space arena data.backing sp old rows decl current fits
      pass safe borrowed
  exact {
    regs := changes.registers regs
    clear := (read_same _ _ (fun k lo hi => changes.stack k (by omega) (by omega) (by omega))).trans clear
    banks := updated
    clean := data.clean
    fits := PushRows.pushFits fits pass
    rows := after
    backing := data.backing
  }

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
