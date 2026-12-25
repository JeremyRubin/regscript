import WalkExecAllBatchRecords
import WalkExecAllRoutineBody

/-! Rejoin a batch after one routine, retaining the caller's active preservation interval. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch Verifier BatchId CSource.Charge Native.Execute

variable {e : Main} {lengths storage cursor slots base limit p len : Nat}
  {callerRAM m : RAM} {cur f : Suspended} {fs : List Suspended} {frames : List Saved}
  {ids : List Nat} {bs : Bytes} {st : State} {s : Cpu} {l : Site}

/-- BATCH does not install a mask. At outermost depth the masks are
    already clear. The pop therefore retains every ordinary register
    and there are no hidden caller slots to account for. -/
private theorem ordinaryReturn
    (ready : CallReady e lengths storage cursor callerRAM cur frames ids st m)
    (entry : DequeCaller e.domain e.v e.caller e.pc)
    (space : ArgSpace e.domain e.v e.workspace e.width p len)
    (arena : ArenaSpace e.domain e.v e.workspace slots e.width)
    (clear : readLE callerRAM 2 (e.v 2+10056) = 0)
    (depth : cur.depth = f.depth) :
    CallReady e lengths storage cursor callerRAM f frames ids st
      (returnRAM e.v m 0 (e.caller 11) f) := by
  have regs := ready.saved.clobberReturn (f := f) entry space clear ready.regs
  have returned := ready.outerReturn entry space arena depth regs
  have mask : readLE (returnRAM e.v m 0 (e.caller 11) f) 2 (e.v 2+10056) = 0 :=
    CalleeReturn.outerMasks.1
  have restored : ArgSaved e (returnRAM e.v m 0 (e.caller 11) f) callerRAM := by
    refine ⟨mask.trans clear.symm, ?_⟩
    intro r xs held
    exact False.elim (held (by simp [ordinarySlot, clear]))
  exact {returned with saved := restored}

/-- A nested pop keeps the active shadow and preservation mask.
    Only an outermost clobbering call needs a zero mask. -/
theorem RoutineEnd.pop
    (result : RoutineEnd e lengths storage callerRAM f fs frames ids st s)
    (code : DriverCode e.text e.site e.start l)
    (entry : DequeCaller e.domain e.v e.caller e.pc)
    (space : ArgSpace e.domain e.v e.workspace e.width p len)
    (arena : ArenaSpace e.domain e.v e.workspace slots e.width)
    (clear : fs = [] → readLE callerRAM 2 (e.v 2+10056) = 0) :
    ∃ z work calls cursor, CalleeReturn e s z work calls f fs ∧
      CallReady e lengths storage cursor callerRAM f frames ids st z := by
  obtain ⟨m,work,calls,cursor,cur,done,depth,loop,state,ready⟩ := result
  have back := CalleeReturn.run loop code entry state done depth
  refine ⟨_,work,calls,cursor,back,?_⟩
  by_cases outer : fs = []
  · rw [outer, List.length_nil]
    exact ordinaryReturn ready entry space arena (clear outer) depth
  exact ready.nestedReturn entry space arena outer depth

theorem RoutineEnd.resume {k : Scope} {pos : Nat}
    (result : RoutineEnd e lengths storage callerRAM f e.activation.stack
      (k.saved e.activation) k.ids st s)
    (code : DriverCode e.text e.site e.start l)
    (entry : DequeCaller e.domain e.v e.caller e.pc)
    (space : ArgSpace e.domain e.v e.workspace e.width p len)
    (arena : ArenaSpace e.domain e.v e.workspace slots e.width)
    (caller : Protected e callerRAM) (root : k.aligned e.activation) (backed : k.backed e)
    (start : f.first = e.activation.origin e.dir) (stop : f.len = pos+bs.length)
    (head : f.rest e.program = if f.batch then 255::bs else bs) :
    e.live (invariant e (Cells e lengths storage)) k pos bs st s := by
  obtain ⟨_, _, _, _, back, ready⟩ := result.pop code entry space arena caller.empty
  exact back.resume ready code entry space arena caller root backed start stop head

theorem RoutineEnd.batchPending
    (result : RoutineEnd e lengths storage callerRAM f fs frames ids st s)
    (code : DriverCode e.text e.site e.start l)
    (entry : DequeCaller e.domain e.v e.caller e.pc)
    (space : ArgSpace e.domain e.v e.workspace e.width p len)
    (arena : ArenaSpace e.domain e.v e.workspace slots e.width)
    (batch : f.batch = true) (start : f.first = base) (stop : f.len = limit)
    (head : f.rest e.program = bs)
    (clear : fs = [] → readLE callerRAM 2 (e.v 2+10056) = 0) :
    BatchPending e lengths storage callerRAM fs frames ids base limit bs st s := by
  exact ⟨f,batch,start,stop,head,result.pop code entry space arena clear⟩

/-- At nonzero caller depth another pop may follow the terminator
    without an intervening walk step, so retain the pre-test driver PC. -/
theorem BatchPending.finish
    (pending : BatchPending e lengths storage callerRAM fs frames ids base limit (255::bs) st s)
    (code : DriverCode e.text e.site e.start l)
    (entry : DequeCaller e.domain e.v e.caller e.pc)
    (space : ArgSpace e.domain e.v e.workspace e.width p len)
    (arena : ArenaSpace e.domain e.v e.workspace slots e.width) :
    ∃ f : Suspended, ∃ z work calls cursor, f.first = base ∧ f.len = limit ∧ f.rest e.program = bs ∧
      AtLoop e.text e.domain s e.v e.caller e.pc z e.site e.owner ∧
      ExecutionState e.domain e.v z (e.caller 11) e.program e.dir.routines.length
        e.addr e.bytes work calls f fs ∧
      CallReady e lengths storage cursor callerRAM f frames ids st z := by
  obtain ⟨f,batch,start,stop,head,_,_,_,_,back,ready⟩ := pending
  obtain ⟨_,_,state,updated,out⟩ := back.batchReady ready code entry space arena batch
  rw [head] at out
  exact ⟨f.afterId e.program,_,_,_,_,start,stop,Suspended.rest_after head,out,state,updated⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
