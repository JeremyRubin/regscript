import WalkExecAllPushBorrow
import WalkExecAllPushReturn

/-! A paid MOVE with destination 15 invokes the complete linked
  bank-zero writer. A failed capacity or width check reaches cleanup.
  Success carries the exact updated RAM into the next live boundary. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl Verifier CSource.Charge

variable {e : Main} {lengths storage pos cursor slots first : Nat} {st : State} {k : Scope}
  {s : Cpu} {a m z : RAM} {w t u : Registers} {work : Work} {calls : UInt32}
  {policy push ptr take reader operand source writer cell : Nat}
  {l : BatchId.Site} {xs rest : Bytes} {sel : UInt8} {banks : List ReleaseMachine.Bank}
  {bank : ReleaseMachine.Bank} {b : ReleaseDirectory.Bank}
  {effects : ReleaseControl.Effects State} {defs : List Routine}

theorem Paid.pushBank
    (paid : Paid e (invariant e (Cells e lengths storage)) k pos 0xbf (0x15::sel::rest)
      st s a z work calls cursor w)
    (address : e.addr = 0x1b078) (rom : 0x1b3cc ≤ 0x1b078+e.bytes.length)
    (code : ControlCode e.text e.bytes e.addr e.site e.start l policy take reader)
    (linked : PolicyOp.Move.Linked e.text e.bytes policy operand source writer cell)
    (writerCode : PushOp.Code (loadLinked e.text 0) push)
    (entry : DequeCaller e.domain e.v e.caller e.pc)
    (space : MoveSpace e.domain e.v (e.caller 11) e.program.length e.bytes.length e.workspace e.width)
    (arena : ArenaSpace e.domain e.v e.workspace slots e.width)
    (enough : VM.units xs.length ≤ (dispatchState st).remaining)
    (pointer : SourcePointer e a lengths storage st xs ptr)
    (read : ReadStep e.v m a)
    (hit : MoveAtPush e.text e.domain s e.v w t u e.caller e.pc e.site e.owner e.start policy push
      m ptr xs)
    (state : ExecutionState e.domain e.v m (e.caller 11) e.program e.dir.routines.length e.addr
      e.bytes (bodyCost (Batch.unitCost work) (VM.units xs.length)) (calls+1)
      (k.reader e.dir (pos+3) rest) [])
    (rows : PushRows e.domain e.v a e.workspace lengths storage e.dir st.banks)
    (head : st.banks = bank :: banks) (decl : (residentBanks e.dir.banks)[0]? = some b)
    (data : PushOp.Bank e.domain a (poolBase e.v) lengths storage bank b first)
    (writable : PushOp.Permitted bank xs →
      let i := Deque.index first bank.values.length b.capacity
      let dst := SourceOp.slotPtr storage b i
      PushProtected e lengths i dst xs.length b ∧
      PushOp.Target e.domain u (poolBase e.v) lengths i dst xs.length b)
    (stored : PushOp.Permitted bank xs → u 2+704 = e.v 2 →
      let i := Deque.index first bank.values.length b.capacity
      let dst := SourceOp.slotPtr storage b i
      let out := PushOp.written u m (poolBase e.v) lengths storage ptr xs bank b first
      PushOp.Bank e.domain m (poolBase e.v) lengths storage bank b first →
      PushProtected e lengths i dst xs.length b →
      SourceOp.Borrow e.domain (PushOp.lengthRAM (PushOp.saved u m) b lengths i dst xs.length) ptr xs →
      PushWrites e (u 2) out m →
      Cells e lengths storage (afterPush st xs ({bank with values := bank.values ++ [xs]}::banks)) out) :
    Run (e.model (invariant e (Cells e lengths storage)) effects defs) s
      (pushHead {dispatchState st with remaining :=
        (dispatchState st).remaining - VM.units xs.length} xs)
      (e.live (invariant e (Cells e lengths storage)) k (pos+3) rest) := by
  obtain ⟨memory, table, base⟩ := paid.data.2.pushPool space read.range
  have stack := pushStack (e := e) space hit
  have := hit.stack
  have := space.room
  have sp : u 2+704 = e.v 2 := by
    have frame := hit.inner.sp
    unfold PolicyOp.base at frame
    omega
  have present : st.banks[0]? = some bank := by rw [head]; rfl
  have current : PushOp.Bank e.domain m (poolBase e.v) lengths storage bank b first := by
    have := entry.machine
    have := entry.top
    have := entry.high
    apply data.keep
    intro i lo hi
    unfold poolBase at lo hi
    exact read i (by omega) (by omega) (by omega)
  have sourceSpan := fun pass => pointer.pushBorrow hit stack rows present decl data address rom
    pass (writable pass).1
  obtain ⟨_, atWriter⟩ := hit.hit
  have run := writerCode.run (xs := xs) linked.image atWriter hit.args stack memory rows.nonempty
    (by unfold poolBase; omega) table base current (fun pass => ⟨(writable pass).2, sourceSpan pass⟩)
  simp only [pushHead, dispatchState, head, Nat.sub_sub]
  by_cases permitted : PushOp.Permitted bank xs
  · rw [if_pos permitted] at run
    rw [if_pos permitted]
    have safe := (writable permitted).1
    have changes := PushWrites.written (m := m) (p := ptr) (bank := bank) (first := first)
      (storage := storage) (xs := xs) entry space address (u := u) (by omega) safe
    have cells := stored permitted sp current safe (sourceSpan permitted) changes
    apply Link.ThroughMoves.map run
    intro back result
    exact paid.acceptPush address code linked entry arena enough read hit state result changes cells
  rw [if_neg permitted] at run
  rw [if_neg permitted]
  exact Link.ThroughMoves.done (paid.rejectPush address code linked read.range hit run
    (fun _ away => PushOp.saved.keep stack.room away))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
