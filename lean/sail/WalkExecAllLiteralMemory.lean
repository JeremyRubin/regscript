import WalkExecAllConstant
import WalkExecMoveSpace
import WalkExecVerifyMemory
import WalkExecCallHeader
import PolicyConstRun

/-! Reading a literal advances over both its CompactSize length
  and its payload. The debit and both reader writes preserve the
  walker's control state, return stack, program and ROM. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch Verifier CSource.Charge

variable {e : Main} {fs : List Suspended} {k : Scope} {pos : Nat} {b : UInt8} {args rest xs : Bytes}
  {w t : Registers} {z a : RAM} {work next : Work} {calls : UInt32}

theorem readArgs
    (state : ExecutionState e.domain e.v z (e.caller 11) e.program e.dir.routines.length
      e.addr e.bytes work calls (k.reader e.activation e.dir pos (args++rest)) fs)
    (entry : DequeCaller e.domain e.v e.caller e.pc) (origin : e.addr = 0x1bca0)
    (space : MoveSpace e.domain e.v (e.caller 11) e.program.length e.bytes.length e.workspace e.width)
    (writes : ReadStep e.v a z) (budget : ExecBudget e.v a next calls)
    (cursor : readLE a 8 (e.v 2+10104) = pos+args.length) :
    ExecutionState e.domain e.v a (e.caller 11) e.program e.dir.routines.length
      e.addr e.bytes next calls (k.reader e.activation e.dir (pos+args.length) rest) fs := by
  have := entry.top
  have := entry.high
  have := entry.machine
  have := space.wire
  have := state.outside.2
  have data := state.driver.data
  have input : DriverData e.domain e.v a (e.caller 11) e.program e.dir.routines.length := by
    refine ⟨data.bytes.keep ?_, (read_same _ _ ?_).trans data.programBase,
      (read_same _ _ ?_).trans data.pool, data.directory.fits, data.directory.small,
      (read_same _ _ ?_).trans data.directory.size, data.directory.mapped⟩
    · exact fun i lo hi => writes i (by omega) (by omega) (by omega)
    · exact fun i lo hi => writes i (by omega) (by omega) (by omega)
    · exact fun i lo hi => writes i (by omega) (by omega) (by omega)
    unfold poolBase
    exact fun i lo hi => writes i (by omega) (by omega) (by omega)
  have returns : ReturnStack e.v a fs := by
    apply state.driver.stack.keep
    · exact fun i lo hi => writes i (by omega) (by omega) (by omega)
    have := state.driver.stack.small
    unfold returnAddress returnBase
    exact fun i lo hi => writes i (by omega) (by omega) (by omega)
  have len := state.driver.current.length
  have stop := state.driver.bounds.2
  simp only [Scope.reader, List.length_append, ← Nat.add_assoc] at len stop
  refine ⟨⟨input, returns, ⟨(read_same _ _ ?_).trans state.driver.current.pointer,
    (read_same _ _ ?_).trans len, cursor⟩, (read_same _ _ ?_).trans state.driver.depth,
    ⟨Nat.le_add_right _ _, by simpa only [Scope.reader, ← Nat.add_assoc] using stop⟩,
    state.driver.valid⟩, budget, state.rom.keep ?_, state.outside⟩
  · exact fun i lo hi => writes i (by omega) (by omega) (by omega)
  · exact fun i lo hi => writes i (by omega) (by omega) (by omega)
  · exact fun i lo hi => writes i (by omega) (by omega) (by omega)
  have := space.rom
  have := state.rom.outside.2
  exact fun i lo hi => writes i (by omega) (by omega) (by omega)

theorem literalMemory
    (saved : WalkCaller e.domain e.v w t e.caller e.pc z e.site e.owner)
    (call : PackedCall e.domain w t (e.site+216) (e.start+417) b 0 z)
    (state : ExecutionState e.domain e.v z (e.caller 11) e.program e.dir.routines.length
      e.addr e.bytes work calls (k.reader e.activation e.dir pos (args++rest)) fs)
    (entry : DequeCaller e.domain e.v e.caller e.pc) (origin : e.addr = 0x1bca0)
    (space : MoveSpace e.domain e.v (e.caller 11) e.program.length e.bytes.length e.workspace e.width) :
    let p := e.caller 11+(e.activation.origin e.dir)
    let len := pos+(args++rest).length
    let a := PolicyOp.Const.charged t z p len (args++rest) xs rest work
    PolicyRead e.v (PolicyOp.Const.checked t z p len (args++rest)) z ∧
      ReadStep e.v a z ∧ WalkSpills e.v a z ∧
      ExecutionState e.domain e.v a (e.caller 11) e.program e.dir.routines.length e.addr e.bytes
        (bodyCost work (VM.units xs.length)) calls (k.reader e.activation e.dir (pos+args.length) rest) fs := by
  intro p len a
  have stack := space.stack entry saved call
  have := stack.top
  have sp := call.top.trans saved.args.sp
  have rd := call.reader.trans saved.call.reader
  have target := call.machine.trans saved.call.machine
  have := entry.top
  have := entry.high
  have := entry.machine
  let m := PolicyOp.Const.checked t z p len (args++rest)
  let fee := bodyCost work (VM.units xs.length)
  have first : PolicyRead e.v m z :=
    fun i scratch pos => PolicyOp.Const.checked.keep stack (by omega) (by omega)
  have last : PolicyRead e.v a (receipt t m fee) :=
    fun i scratch pos => PolicyOp.Const.span.keep (by omega) (by omega)
  have same : MeterWrites e.v (receipt t m fee) m :=
    fun i apart => receipt_outside _ _ _ _ (by omega)
  have changed : ReadStep e.v a z := fun i scratch pos cost =>
    (last i (by omega) pos).trans ((same i cost).trans (first i (by omega) pos))
  refine ⟨first, changed, fun i h => (last.spills i h).trans
    ((same.stack entry i (by omega)).trans (first.spills i h)),
    readArgs state entry origin space changed ?_ ?_⟩
  · apply ExecBudget.keep (m := receipt t m fee) _ (fun i lo _ => last.field entry i lo)
    exact (state.budget.keep (fun i lo _ => first.field entry i lo)).receipt target fee
  have bound : len < 2^64 := by
    have stop := state.driver.bounds.2
    have := state.driver.data.bytes.small
    simp only [Scope.reader] at stop
    unfold len
    omega
  rw [show e.v 2+10104 = t 11+16 by omega]
  unfold a PolicyOp.Const.charged
  rw [PolicyOp.Const.span.position bound]
  unfold len
  rw [List.length_append]
  omega

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
