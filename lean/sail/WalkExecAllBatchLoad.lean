import WalkExecAllArgBankLoop
import WalkExecArgDriver
import WalkExecAllCallReady

/-! Later BATCH records call the visitor directly from the driver.
    The argument loop is the same as the first record's loop, with
    a different saved stack pointer and return PC. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 800000

open ReleaseBatch Verifier BatchId CSource.Charge Native.Execute

variable {e : Main} {m callerRAM : RAM} {w : Registers} {s : Cpu}
  {lengths storage slots cursor fuel : Nat}
  {id arity : UInt8} {work : Work} {calls : UInt32} {st : State}
  {rest : Bytes} {l : Site} {reader take writePC cell cursorPC helper : Nat}
  {effects : ReleaseBatch.Effects State} {args : List Arg}
  {cur : Suspended} {fs : List Suspended} {frames : List Saved} {ids : List Nat}

theorem batchWriter (call : BatchCaller e.domain e.v w e.caller e.pc m e.site e.owner) :
    Writer e.v w :=
  ⟨call.visitor, call.args.fits, by rw [call.args.sp]; omega⟩

def VisitLoaded (e : Main) (lengths storage : Nat) (w : Registers) (m : RAM) (l : Site)
    (work : Work) (calls : UInt32) (cur : Suspended) (fs : List Suspended)
    (id : UInt8) (rest : Bytes) (answer : Option State) (back : Cpu) :=
  ∃ a, ArgWrites e.v w e.workspace e.width a m ∧
    match answer with
    | none => ThroughFree e.text e.domain back e.v e.caller e.pc a e.site e.owner false
    | some final => ∃ next : Work, next.spent + next.remaining = work.spent + work.remaining ∧
        final.remaining = next.remaining.toNat ∧
        CallRegisters e.v a e.workspace e.width final.registers ∧
        ArgBanks e lengths storage final a ∧ ArgSaved e a m ∧
        ExecutionState e.domain e.v a (e.caller 11) e.program e.dir.routines.length
          e.addr e.bytes next calls (cur.afterArgs rest) fs ∧
        BatchCaller e.domain e.v w e.caller e.pc a e.site e.owner ∧
        ∃ t, Batch.InCall e.text e.domain back w t (e.site+253) (poolBase e.v)
          (row e.v id.toNat) a (l.start+97)

theorem loadVisit
    (call : BatchCaller e.domain e.v w e.caller e.pc m e.site e.owner)
    (start : Batch.Arguments e.text e.domain s l w (e.site+253) (poolBase e.v) fuel m
      (row e.v id.toNat) arity)
    (ready : CallReady e lengths storage cursor callerRAM cur frames ids st m)
    (state : ExecutionState e.domain e.v m (e.caller 11) e.program e.dir.routines.length
      e.addr e.bytes work calls cur fs)
    (entry : DequeCaller e.domain e.v e.caller e.pc)
    (space : ArgSpace e.domain e.v e.workspace e.width (e.caller 11) e.program.length)
    (constants : ArgSpace e.domain e.v e.workspace e.width e.addr e.bytes.length)
    (arena : ArenaSpace e.domain e.v e.workspace slots e.width)
    (selection : Selection e.v m id arity)
    (writer : WriteCode e.text l writePC cell) (ops : Batch.ArgumentCode e.text l reader take)
    (advance : Batch.Cursor (loadLinked e.text 0) l cursorPC)
    (linked : BankOp.Cursor.Code (loadLinked e.text 0) cursorPC)
    (peek : Batch.Peek.Code (loadLinked e.text 0) l helper)
    (read : readArgs e.dir.cursorBanks.length arity.toNat (cur.rest e.program) = some (args, rest))
    (model : BankArgEffects effects) (limit : arity.toNat ≤ 15) (width : e.width = 520)
    (driver : DriverCode e.text e.site e.start l) :
    Link.ThroughMemory e.text e.domain
      (VisitLoaded e lengths storage w m l work calls cur fs id rest
        (loadArgs effects e.dir.cursorBanks args 0 st)) s := by
  have balance := ready.words.remaining.symm.trans state.budget.balance
  by_cases zero : arity.toNat = 0
  · have empty : arity = 0 := UInt8.toNat_inj.mp zero
    subst arity
    rw [zero] at read
    simp [readArgs] at read
    obtain ⟨rfl, rfl⟩ := read
    have length := state.driver.unread
    have same : cur.afterArgs (cur.rest e.program) = cur := by
      have := state.driver.bounds.1
      unfold Suspended.afterArgs
      rw [length, show cur.len - (cur.len-cur.pos) = cur.pos by omega]
    refine .done ⟨m, .refl, work, rfl, balance, ready.regs, ready.banks, .refl,
      ?_, call, argumentsEmpty start⟩
    rwa [same]
  have visit := batchWriter call
  have operands := call.visitor.operands entry visit.low state.driver
  have mem : ArgBankState e lengths storage w m (e.caller 11+cur.first)
      cur.len id arity work calls (cur.rest e.program) st :=
    ⟨⟨⟨ready.regs.fields, selection, state.budget, operands⟩, balance, ready.regs.view⟩, ready.banks⟩
  obtain ⟨u, active, location, _, step⟩ := start
  rw [if_neg zero] at step
  have iter : Batch.Iteration e.text e.domain s l w (e.site+253)
      (poolBase e.v) (row e.v id.toNat) (fuel+4) arity.toNat arity u m := by
    refine ⟨active, location, by rw [step.1, Nat.zero_add], selection.inputs, ?_⟩
    rw [if_neg zero]
    exact step.2
  have run := mem.loadAll visit entry (space.cursor state.driver.bounds) arena
    writer ops advance linked peek iter read model limit width
  rw [step.1] at run
  apply run.map
  rintro back ⟨a, writes, result⟩
  have held : BatchCaller e.domain e.v w e.caller e.pc a e.site e.owner := by
    have := call.args.sp
    exact ⟨call.args, call.frame.keepAboveReturns (fun i lo hi =>
      writes.localByte visit entry space.toRegisterSpace i (by omega) hi
        (by omega) (by omega) (by omega)), call.regs, call.call⟩
  refine ⟨a, writes, ?_⟩
  cases out : loadArgs effects e.dir.cursorBanks args 0 st with
  | none =>
    rw [out] at result
    obtain ⟨_, d, invalid⟩ := held.returned result (fun _ _ _ => rfl)
    exact d.rejected driver.batch driver.image driver.status driver.exit (by rw [invalid]; decide)
  | some final =>
    rw [out] at result
    obtain ⟨next, k, r, total, finished, keep, last⟩ := result
    exact ⟨next, total, finished.balance, ⟨finished.fields, finished.view⟩, finished.toArgBanks,
      keep, writes.executed visit entry space constants state finished.toArgState,
      held, r, ⟨k, last.hit⟩, last.live, last.location⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
