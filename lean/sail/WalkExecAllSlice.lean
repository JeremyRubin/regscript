import WalkExecAllSliceCharge
import WalkExecAllSliceScalar
import WalkExecAllSliceFinish

/-! Both entry points share the same debit and the same destination.
  The ordinal comes from the live loop stack. PROGRAM reads the leaf,
  while ordinary selectors read the cells before the final write. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl Verifier CSource.Charge

variable {e : Main} {k : Scope} {st : State} {s : Cpu} {w t u q : Registers}
  {a z m h : RAM} {lengths storage slots pos cursor ptr fuel pc off start : Nat}
  {b kind : UInt8} {f : ReleaseSliceFields.Fields} {form : ReleaseSliceFields.Form}
  {work : Work} {calls : UInt32} {args raw rest xs : Bytes}
  {policy byte operand source writer cell product slice bank take reader : Nat}
  {site : BatchId.Site} {effects : ReleaseControl.Effects State} {defs : List Routine}

structure SliceLinks (text : List Nat) (slice take source writer : Nat) : Prop where
  read : SliceReads text slice take
  src : SliceOp.SourceCode (loadLinked text 0) slice source
  range : SliceOp.RangeCode (loadLinked text 0) slice
  pad : SliceOp.PadCode (loadLinked text 0) slice
  bits : SliceOp.BitsCode (loadLinked text 0) slice
  store : SliceOp.WriteCode (loadLinked text 0) slice writer

structure SliceHandler (e : Main) (lengths storage slots : Nat)
    (effects : ReleaseControl.Effects State) (site : BatchId.Site)
    (policy take reader slice operand source writer cell : Nat) : Prop where
  ctrl : Control e (Cells e lengths storage)
  origin : e.addr = 0x1bca0
  control : ControlCode e.text e.bytes e.addr e.site e.start site policy take reader
  linked : SliceLinks e.text slice take source writer
  move : PolicyOp.Move.Linked e.text e.bytes policy operand source writer cell
  access : SourceOp.AccessCode (loadLinked e.text 0) source
  space : MoveSpace e.domain e.v (e.caller 11) e.program.length e.bytes.length e.workspace e.width
  arena : ArenaSpace e.domain e.v e.workspace slots e.width
  gap : e.workspace+workspaceSize slots e.width ≤ e.v 2-execStackDepth ∨ e.v 2+22576 ≤ e.workspace
  endPtr : e.workspace+(3080+15*e.width) < 2^64
  rom : 0x1c008 ≤ 0x1bca0+e.bytes.length
  nonnull : e.caller 11 ≠ 0
  length : readLE e.initial 8 (e.v 10+80) = e.program.length
  model : SliceEffects e.program effects
  write : StepWriter e lengths storage writer

variable (handler : SliceHandler e lengths storage slots effects site
  policy take reader slice operand source writer cell)

include handler

theorem SliceHandler.finish
    (ready : WriteState e lengths storage k pos rest st m work calls cursor)
    (caller : SliceCaller e t pc b m)
    (hit : Link.AtPC e.text e.domain s fuel (slice+199) w m)
    (live : SliceOp.Charged e.domain t w pc m f off)
    (bounds : SliceBounds f) (offset : f.offset k.ids.head? = some off)
    (positive : 0 < f.width) (max : f.width ≤ 520) :
    Run (e.model (invariant e (Cells e lengths storage)) effects defs) s
      ((sliceValue e.program k.ids.head? f off st).bind (writeValue st b))
      (e.live (invariant e (Cells e lengths storage)) k pos rest) := by
  have small (i : Nat) (eq : k.ids.head? = some i) : i < 256 := by
    rw [← ready.frames.ordinal ready.idle, currentOrdinal] at eq
    split at eq
    · contradiction
    cases eq
    exact read_fits _ 1 _
  have range := bounds.offset small offset
  have layout := handler.linked.read.entry.toLayout
  refine ready.finishSlice handler.control handler.ctrl.entry handler.space handler.arena
    handler.origin handler.write caller layout handler.linked.store
    (fun xs h => by rw [sliceValue.length bounds h]; exact max) ?_
  cases program : f.program with
  | true =>
    exact ready.programSlice handler.ctrl.entry handler.length caller layout
      handler.linked.store handler.move.image hit live program range.1
  | false =>
    have scalar := bounds.scalar program
    exact ready.scalarSlice handler.ctrl handler.move handler.access handler.space handler.arena
      handler.gap handler.endPtr handler.rom handler.origin caller layout handler.linked.src
      handler.linked.range handler.linked.pad handler.linked.bits handler.linked.store
      hit live program (range.2 program) positive scalar.1 scalar.2.2

theorem SliceHandler.run
    (paid : Paid e (invariant e (Cells e lengths storage)) k pos b (args++rest)
      st s a z work calls cursor w)
    (before : BeforeArgs e.v m a)
    (instr : SliceInstruction b args form raw)
    (size : raw.length = SliceOp.spanSize form raw)
    (decoded : SliceOp.decodeWire form raw = some f)
    (initial : SliceEntry e k start b form raw rest s t pc slice m (Batch.unitCost work) (calls+1))
    (endPos : start+raw.length = pos+1+args.length) :
    Run (e.model (invariant e (Cells e lengths storage)) effects defs) s
      (effects.ordinary k.ids pos b args (dispatchState st))
      (e.live (invariant e (Cells e lengths storage)) k (pos+1+args.length) rest) := by
  have result := initial.charge handler.origin handler.control handler.linked.read
    handler.ctrl.entry handler.space handler.nonnull size decoded before
    (paid.before.walk.2.ordinal paid.before.idle)
  have balance := dispatchState.balance paid.before.balance.symm paid.funded
  rw [handler.model.run _ _ _ _ _ _ _ (dispatchState st) instr decoded paid.data.2.clean]
  split
  · rename_i alias
    rw [if_pos alias] at result
    exact Link.ThroughMemory.done (paid.before.reject result)
  rename_i clear
  rw [if_neg clear] at result
  rw [sliceResult]
  cases offset : f.offset k.ids.head? <;> rw [offset] at result
  · exact Link.ThroughMemory.done (paid.before.reject result)
  rename_i off
  dsimp only [Option.bind_some] at result ⊢
  rw [endPos, ← balance, VM.units] at result
  split
  · rename_i bad
    rw [if_pos bad] at result
    exact Link.ThroughMemory.done (paid.before.reject result)
  rename_i valid
  rw [if_neg valid] at result
  obtain ⟨_, _, _, caller, read, state, live, hit⟩ := result
  have ready := paid.writeState (args := args) (rest := rest) (cost := VM.units f.width)
    handler.ctrl.entry handler.space handler.arena (by unfold VM.units; omega) read state
  exact handler.finish ready caller hit live (SliceBounds.decode decoded) offset (by omega) (by omega)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
