import WalkExecAllPushBorrow
import WalkExecAllPushCells

/-! A paid instruction with destination 15 invokes the linked
  bank-zero writer. A failed capacity or width check reaches cleanup.
  Success carries the exact updated RAM into the next live boundary. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl Verifier CSource.Charge

variable {e : Main} {lengths storage pos cursor slots : Nat} {st : State} {k : Scope}
  {s : Cpu} {a m z : RAM} {w u : Registers} {work : Work} {calls : UInt32}
  {policy push ptr take reader pc cost : Nat}
  {l : BatchId.Site} {xs args rest : Bytes} {op : UInt8}
  {effects : ReleaseControl.Effects State} {defs : List Routine}

theorem Paid.pushBank {start : Cpu}
    (paid : Paid e (invariant e (Cells e lengths storage)) k pos op (args ++ rest)
      st start a z work calls cursor w)
    (address : e.addr = 0x1b078)
    (code : ControlCode e.text e.bytes e.addr e.site e.start l policy take reader)
    (writerCode : PushOp.Code (loadLinked e.text 0) push)
    (entry : DequeCaller e.domain e.v e.caller e.pc)
    (space : MoveSpace e.domain e.v (e.caller 11) e.program.length e.bytes.length e.workspace e.width)
    (arena : ArenaSpace e.domain e.v e.workspace slots e.width)
    (apart : WorkspaceSeparation e.workspace slots e.width (e.caller 11) e.program.length
      e.addr e.bytes.length)
    (gap : e.workspace+workspaceSize slots e.width ≤ e.v 2-execStackDepth ∨ e.v 2+22576 ≤ e.workspace)
    (enough : cost ≤ (dispatchState st).remaining)
    (read : ReadStep e.v m a)
    (state : ExecutionState e.domain e.v m (e.caller 11) e.program e.dir.routines.length e.addr
      e.bytes (bodyCost (Batch.unitCost work) cost) (calls+1)
      (k.reader e.dir (pos+1+args.length) rest) [])
    (sp : e.v 2-writerDepth ≤ u 2 ∧ u 2+40 ≤ e.v 2)
    (stack : PushOp.Stack e.domain u pc)
    (call : PushOp.Args u pc (poolBase e.v) ptr xs.length)
    (hit : ∃ fuel, Link.AtPC e.text e.domain s fuel push u m)
    (resume : WriteReturn e u m pc)
    (borrow : ∀ {bank b first}, st.banks[0]? = some bank →
      (residentBanks e.dir.banks)[0]? = some b →
      PushOp.Bank e.domain a (poolBase e.v) lengths storage bank b first →
      PushOp.Permitted bank xs →
      let i := Deque.index first bank.values.length b.capacity
      let dest := SourceOp.slotPtr storage b i
      PushProtected e lengths i dest xs.length b →
      SourceOp.Borrow e.domain (PushOp.lengthRAM (PushOp.saved u m) b lengths i dest xs.length)
        ptr xs) :
    Run (e.model (invariant e (Cells e lengths storage)) effects defs) s
      (pushHead {dispatchState st with remaining := (dispatchState st).remaining-cost} xs)
      (e.live (invariant e (Cells e lengths storage)) k (pos+1+args.length) rest) := by
  have rows := paid.data.2.rows
  obtain ⟨bank, banks, head⟩ : ∃ bank banks, st.banks = bank::banks := by
    cases h : st.banks with
    | nil => exact (rows.nonempty (by rw [h]; rfl)).elim
    | cons bank banks => exact ⟨bank, banks, rfl⟩
  have present : st.banks[0]? = some bank := by rw [head]; rfl
  obtain ⟨b, first, data, decl⟩ := rows.row 0 bank present
  change PushOp.Bank e.domain a (poolBase e.v) lengths storage bank b first at data
  obtain ⟨memory, table, base⟩ := paid.data.2.pushPool space read.range
  have writable := pushGeometry (e := e) (xs := xs) rows decl data paid.data.2.backing
    arena apart gap
  have current : PushOp.Bank e.domain m (poolBase e.v) lengths storage bank b first := by
    have := entry.machine
    have := entry.top
    have := entry.high
    apply data.keep
    intro i lo hi
    unfold poolBase at lo hi
    exact read i (by omega) (by omega) (by omega)
  have sourceSpan := fun pass => borrow present decl data pass (writable pass).1
  obtain ⟨_, atWriter⟩ := hit
  have run := writerCode.run (xs := xs) code.driver.image atWriter call stack memory rows.nonempty
    (by unfold poolBase; omega) table base current (fun pass => by
      obtain ⟨safe, headerRoom, room, mapped⟩ := writable pass
      exact ⟨safe.target (u := u) (by omega) headerRoom room mapped, sourceSpan pass⟩)
  simp only [pushHead, dispatchState, head, Nat.sub_sub]
  by_cases permitted : PushOp.Permitted bank xs
  · rw [if_pos permitted] at run
    rw [if_pos permitted]
    have safe := (writable permitted).1
    have changes := PushWrites.written (m := m) (p := ptr) (bank := bank) (first := first)
      (storage := storage) (xs := xs) entry space address (u := u) (by omega) safe
    have cells := paid.data.2.pushed (cost := cost) entry space arena gap head decl read
      permitted (u := u) (by omega) current safe (sourceSpan permitted) changes
    apply Link.ThroughMemory.map run.memory
    intro back result
    exact paid.acceptPush code entry arena enough read sp resume state result changes cells
  rw [if_neg permitted] at run
  rw [if_neg permitted]
  exact Link.ThroughMemory.done (paid.rejectPush code read.range sp resume run
    (fun _ away => PushOp.saved.keep stack.room away))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
