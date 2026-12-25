import WalkExecAllArgBankPost
import WalkExecArgDriver
import WalkExecArgHeader

/-! Enter a selected routine with the actual caller stack and the cursor
  left by the last argument. A failed load skips admission entirely. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch Verifier BatchId CSource.Charge

variable {e : Main} {m : RAM} {w t : Registers} {s : Cpu}
  {lengths storage slots first len : Nat}
  {id arity b : UInt8} {work : Work} {calls : UInt32} {st : State}
  {bs rest : Bytes} {l : Site} {reader take writePC cell cursorPC helper : Nat}
  {effects : ReleaseBatch.Effects State} {args : List Arg} {answer : Option State}
  {cur : Suspended} {fs : List Suspended} {live peak : RoutineDepth.Frames}

def LoadedRecord (e : Main) (lengths storage : Nat) (m : RAM) (l : Site)
    (work : Work) (calls : UInt32) (cur : Suspended) (fs : List Suspended)
    (live peak : RoutineDepth.Frames) (b : UInt8) (first len : Nat) (rest : Bytes)
    (answer : Option State) (back : Cpu) :=
  ∃ w a, Writer e.v w ∧ ArgWrites e.v w e.workspace e.width a m ∧
    match answer with
    | none => ThroughFree e.text e.domain back e.v e.caller e.pc a e.site e.owner false
    | some final => ∃ next : Work, next.spent + next.remaining = work.spent + work.remaining ∧
        final.remaining = next.remaining.toNat ∧ ExecBudget e.v a next calls ∧
        CallRegisters e.v a e.workspace e.width final.registers ∧
        ArgBanks e lengths storage final a ∧ ArgSaved e a m ∧
        Entered e.text e.domain back e.v e.caller e.pc a e.site e.start e.owner l
          e.program e.dir.routines.length e.addr e.bytes next calls (cur.afterArgs rest)
          fs live peak b first len

theorem ArgBankPost.enter
    (post : ArgBankPost e lengths storage l (callee e.start t) (e.start+367) m
      (e.caller 11+cur.first) cur.len id arity work calls 0 rest answer s)
    (saved : WalkCaller e.domain e.v w t e.caller e.pc m e.site e.owner)
    (call : DirectCall e.v (callee e.start t) e.start b)
    (entry : DequeCaller e.domain e.v e.caller e.pc)
    (space : ArgSpace e.domain e.v e.workspace e.width (e.caller 11) e.program.length)
    (constants : ArgSpace e.domain e.v e.workspace e.width e.addr e.bytes.length)
    (state : ExecutionState e.domain e.v m (e.caller 11) e.program e.dir.routines.length
      e.addr e.bytes work calls cur fs)
    (shared : SharedDepth e.v m cur live)
    (target : Callee e.v m (e.caller 11) e.program e.dir.routines.length id.toNat first len peak)
    (code : Layout e.text e.start l) (driver : DriverCode e.text e.site e.start l)
    (invoke : Batch.Invoke e.text l) :
    LoadedRecord e lengths storage m l work calls cur fs live peak b first len rest answer s := by
  obtain ⟨a, writes, result⟩ := post
  have held := saved.keep (writes.spills call entry space.toRegisterSpace)
  refine ⟨_, a, call.writer, writes, ?_⟩
  cases answer with
  | none => exact held.failed code driver result
  | some final =>
    obtain ⟨next, fuel, r, total, finished, keep, iter⟩ := result
    have ready : Batch.InCall e.text e.domain s (callee e.start t) r (e.start+367) (poolBase e.v)
        (row e.v id.toNat) a (l.start+97) := ⟨⟨fuel, iter.hit⟩, iter.live, iter.location⟩
    have updated := writes.executed call.writer entry space constants state finished.toArgState
    have table := writes.table call.writer entry space.toRegisterSpace
    refine ⟨next, total, finished.balance, finished.budget,
      ⟨finished.fields, finished.view⟩, finished.toArgBanks, keep, ?_⟩
    exact held.invoke call ready updated
      (writes.depth call.writer entry space.toRegisterSpace shared) code driver invoke entry
      (table.target state.driver.data.directory.small target)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
