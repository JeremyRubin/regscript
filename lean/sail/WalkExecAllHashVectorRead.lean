import WalkExecAllHashSegments
import WalkExecAllHashHeader
import WalkExecAllHashModel

/-! Run the HASH vector path from the paid base instruction through
  both forms of the width header and the full segment traversal. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl Verifier CSource.Charge HashOp

variable {e : Main} {v w t u : Registers} {s : Cpu} {m a z : RAM}
  {k : Scope} {lengths storage slots pos cursor i fuel pc start : Nat}
  {site : BatchId.Site} {sites : BaseSites} {policy take reader writer cell : Nat}
  {work : Work} {calls : UInt32} {st : State} {parts : List Bytes}
  {sel : UInt8} {tags rest : Bytes}
  {b : UInt8} {slot len : Nat}

theorem BaseHandler.hashVectorRead {r : Registers} {args : Bytes} {width : Nat}
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (layout : HashOp.Layout (loadLinked e.text 0) sites.hash)
    (select : HashOp.SelectCode (loadLinked e.text 0) sites.hash sites.byte sites.operand)
    (header : HashOp.HeaderCode (loadLinked e.text 0) sites.hash sites.byte start)
    (segments : SegmentCode (loadLinked e.text 0) sites.segments start sites.source)
    (family : b.toNat/16 = 1)
    (fields : ∀ tail : Bytes, ReleaseHashFields.read ReleaseHashFields.byte (args++tail) =
      some ((width,tags.length),tags++tail))
    (paid : Paid e (invariant e (Cells e lengths storage)) k pos b (args++rest)
      st s a z work calls cursor w)
    (before : BeforeArgs e.v m a)
    (initial : BaseEntry e sites.base k pos b args rest s w t r m (Batch.unitCost work) (calls+1))
    (ready : BaseReady e sites 1 pos args rest s t m) :
    ∃ v u h, SliceCaller e v (e.start+356) b h ∧ BaseArgs e.v v e.start b ∧
      HashOp.Active e.domain v u (e.start+356) h ∧ HashSlots e v u 32 ∧
      readLE h 1 (HashOp.base v+1192) = width ∧
      SegmentReturn e s u (sites.hash+43) lengths storage k (pos+1+args.length)
        rest h (calls+1) cursor (SegmentOp.decode k.ids.head? tags (dispatchState st)) := by
  obtain ⟨v, _, _, caller, abi, active, cmp, op, kind, packed, hit, current⟩ :=
    handler.hashEnter layout (.inl rfl) family paid before initial ready
  obtain ⟨_, _, frame, link, rd, dst, entered⟩ :=
    select.hash handler.move.image hit active cmp op kind packed
  obtain ⟨above, apart, mapped, wire, input⟩ := current.hashRead handler abi
  obtain ⟨_, u, h, next, back, machine, readerEq, buffer, dest, count, saved, tail, writes, call⟩ :=
    header.enter handler.links.leaf entered frame link rd dst above apart mapped wire input (fields rest)
  obtain ⟨advanced, same⟩ := current.hashHeader handler abi (fields rest) tail writes
  obtain ⟨slots, result⟩ := handler.hashSegments segments abi advanced next back machine readerEq
    buffer dest (by decide) count call
  obtain ⟨fits, suffix⟩ := ReleaseHashFields.consumed (fields [])
  simp only [List.append_nil] at fits suffix
  have size := congrArg List.length suffix
  rw [List.length_drop] at size
  rw [show pos+1+ReleaseHashFields.headerSize tags.length+tags.length = pos+1+args.length
    by omega] at result
  exact ⟨v, u, h, caller.keep same, abi, next, slots, saved, result⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
