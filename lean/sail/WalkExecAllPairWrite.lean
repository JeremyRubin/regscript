import WalkExecAllPairResult
import WalkExecAllPairCall
import WalkExecAllUnaryWrite
import WalkExecAllValueWriter

/-! Write the eight-byte result after accounting for any EQUAL fee.
  The memcmp call preserves all mapped memory, including the
  receipt, both policy spills and the current reader. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl Verifier CSource.Charge

variable {e : Main} {k : Scope} {st : State} {s : Cpu} {w t : Registers}
  {a z m : RAM} {lengths storage slots pos cursor : Nat} {b kind xByte yByte : UInt8}
  {work : Work} {calls : UInt32} {rest : Bytes} {policy byte operand source writer cell : Nat}

variable {xs ys : Bytes} {putBool take reader : Nat} {site : BatchId.Site}
  {effects : ReleaseControl.Effects State} {defs : List Routine}

theorem policyMeter {next : Work} {h : RAM}
    (entry : DequeCaller e.domain e.v e.caller e.pc)
    (machine : t 10 = e.v 10) (spills : WalkSpills e.v m h) (read : ReadStep e.v m z)
    (state : ExecutionState e.domain e.v m (e.caller 11) e.program e.dir.routines.length
      e.addr e.bytes work calls (k.reader e.activation e.dir pos rest) e.activation.stack) :
    let p := receipt t m next
    WalkSpills e.v p h ∧ ReadStep e.v p z ∧
      ExecutionState e.domain e.v p (e.caller 11) e.program e.dir.routines.length
        e.addr e.bytes next calls (k.reader e.activation e.dir pos rest) e.activation.stack := by
  have same : MeterWrites e.v (receipt t m next) m :=
    fun i away => receipt_outside _ _ _ _ (by omega)
  have := state.rom.outside.2
  exact ⟨fun i live => (same.spills entry i live).trans (spills i live),
    fun i stack cursor fee => (same i fee).trans (read i stack cursor fee),
    same.driver entry state.driver state.outside, state.budget.receipt machine next,
    state.rom.keep (fun i lo hi => same i (by omega)), state.outside⟩

theorem Paid.pairWrite
    (paid : Paid e (invariant e (Cells e lengths storage)) k pos b (xByte::yByte::rest)
      st s a z work calls cursor w)
    (origin : e.addr = 0x1b658)
    (code : ControlCode e.text e.bytes e.addr e.site e.start site policy take reader)
    (entry : DequeCaller e.domain e.v e.caller e.pc)
    (space : MoveSpace e.domain e.v (e.caller 11) e.program.length e.bytes.length e.workspace e.width)
    (equal : PolicyOp.Pair.EqualCode (loadLinked e.text 0) policy)
    (finish : PolicyOp.Pair.EqualFinish (loadLinked e.text 0) policy)
    (logic : PolicyOp.Pair.BoolCode (loadLinked e.text 0) policy)
    (scan : PolicyOp.Pair.ShortCircuit (loadLinked e.text 0) policy)
    (unary : PolicyOp.Unary.Code (loadLinked e.text 0) policy putBool)
    (put : PolicyOp.PutBool.Code (loadLinked e.text 0) putBool writer)
    (write : ValueWriter e lengths storage effects defs writer)
    (pair : PairPredicate kind)
    (x : xs.length ≤ 520) (y : ys.length ≤ 520)
    (ready : PairReady e k (pos+3) rest s z (Batch.unitCost work) (calls+1) policy b kind xs ys) :
    Run (e.model (invariant e (Cells e lengths storage)) effects defs) s
      (pricedWrite (dispatchState st) b (pairValue kind xs ys) (pairCost kind xs ys))
      (e.live (invariant e (Cells e lengths storage)) k (pos+3) rest) := by
  obtain ⟨ret, t, mem, _, _, _, _, call, read, state, active, data,
    left, right, hit⟩ := ready
  have := call.depth
  have run := pairResult (e := e) equal finish logic scan unary code.policyEntry.toLayout
    code.finish.image pair call.kind active data left right hit x y
  have balance := dispatchState.balance paid.before.balance.symm paid.funded
  have fits : (pairValue kind xs ys).length ≤ 520 := by rw [pairValue.length]; decide
  rw [pricedWrite, if_pos fits]
  split
  · rename_i enough
    rw [if_neg (by omega)] at run
    obtain ⟨kept, changed, charged⟩ := policyMeter (h := mem)
      (next := bodyCost (Batch.unitCost work) (pairCost kind xs ys)) entry
      call.machine (fun _ _ => rfl) read state
    have more : ∀ i, t 2+40 ≤ i → i < e.v 2 →
        receipt t mem (bodyCost (Batch.unitCost work) (pairCost kind xs ys)) i = mem i := by
      have := entry.machine
      have := entry.top
      have := entry.high
      have := call.machine
      intro i lo hi
      exact receipt_outside _ _ _ _ (by omega)
    apply Link.ThroughMemory.bind run
    intro back out
    obtain ⟨_, u, written, next, args, sp, returned⟩ :=
      unaryWrite out (call.keep kept more) charged entry space origin code unary put
    refine write (args := [xByte,yByte]) (rest := rest) (xs := pairValue kind xs ys) paid args
      (written.trans changed) next sp ?_ fits enough returned
    intro _
    exact .inl ⟨by omega, by rw [pairValue.length]; omega⟩
  rw [if_pos (by omega)] at run
  have status := call.resume run (fun _ _ => rfl) (fun _ _ _ => rfl)
  have failed := (status.failed code.finish.status code.finish.image (by decide) (by decide)).free
    code.finish.status code.finish.exit code.finish.image
  exact Link.ThroughMemory.done (paid.before.reject
    ⟨_, read.range.trans paid.writes.control.range, failed⟩)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
