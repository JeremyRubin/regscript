import WalkExecAllShaList

/-! Keep the saved state across selector traversal, including pops from the same bank. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

open BatchId Verifier

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl CSource.Charge
variable {e : Main} {k : Scope} {st : State} {s : Cpu} {w t u : Registers}
  {z m : RAM} {lengths storage slots pos cursor fuel ext pc : Nat}
  {work : Work} {calls : UInt32} {args rest : Bytes}
  {policy writer cell take reader : Nat} {sites : BaseSites} {site : BatchId.Site}
open ExtensionOp ExtensionOp.Stream Extensions.StreamingSha
variable {f : Fields} {tags : Bytes} {v : Registers}
variable {domain : Nat → Prop} {text : List Nat} {source segments ptr : Nat}
variable {parts : List Bytes} {raw : Bytes}

structure StreamTable (e : Main) (t : Registers) (m : RAM) (parts : List Bytes) : Prop where
  bound : parts.length ≤ 64
  count : readLE m 8 (ExtensionOp.base t+120) = parts.length
  table : SegmentOp.Descriptors e.domain m (ExtensionOp.base t+192) parts (SegmentValid e)

def StreamRead (e : Main) (s : Cpu) (w t : Registers) (ext lengths storage : Nat)
    (k : Scope) (pos : Nat) (rest : Bytes) (calls : UInt32) (cursor : Nat)
    (f : Fields) (ptr : Nat) (raw : Bytes) : Option (List Bytes × State) → Prop
  | none => e.result none s
  | some (parts, after) => ∃ z v n work, WriteState e lengths storage k pos rest after z work calls cursor ∧
      WalkCaller e.domain e.v w t e.caller e.pc z e.site e.owner ∧
      StreamFrame e.domain t v (e.start+144) z f ∧ StreamSpan e t z ptr raw ∧
      StreamTable e t z parts ∧ Link.AtPC e.text e.domain s n (ext+259) v z

theorem BaseHandler.streamRead
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (code : Stream.SourceCode (loadLinked e.text 0) ext sites.source segments)
    (layout : ExtensionOp.Layout (loadLinked e.text 0) ext)
    (list : SegmentOp.StreamCode (loadLinked e.text 0) segments sites.source)
    (external : readLE e.initial 8 e.workspace = 0)
    (wire : Encoding args f) (len : tags.length = f.count)
    (ready : WriteState e lengths storage k pos (tags++rest) st m work calls cursor)
    (caller : WalkCaller e.domain e.v w t e.caller e.pc m e.site e.owner)
    (machine : t 10 = e.v 10) (readerEq : t 11 = e.v 2+10088)
    (frame : StreamFrame e.domain t u (e.start+144) m f)
    (size : u 10 = f.count) (span : StreamSpan e t m ptr raw)
    (hit : Link.AtPC e.text e.domain s fuel (ext+250) u m) :
    StreamRead e s w t ext lengths storage k (pos+tags.length) rest calls cursor f ptr raw
      (SegmentOp.decode k.ids.head? tags st) := by
  have sp := caller.inner.top.trans caller.args.sp
  have := frame.stack.top
  have image := handler.move.image
  obtain ⟨v, _, live, link, count, abi, buf, dest, next⟩ := frame.prepare code image wire machine
    readerEq sp handler.space.room hit size
  have := live.sp
  have run := handler.streamSegments list external abi (by omega) (live.fits next) link
    (count.trans len.symm) ready next
  have safe {z : RAM} (saved : SegmentSaved e (SegmentOp.streamArgs v) z m) :
      ∀ i, ExtensionOp.base t+1216 ≤ i → i < t 2 → z i = m i := by
    have : SegmentOp.streamArgs v 2 = ExtensionOp.base t := live.sp
    exact fun i lo hi => saved i (by omega)
  cases result : SegmentOp.decode k.ids.head? tags st with
  | none =>
    rw [result] at run
    obtain ⟨z, back, saved, kept⟩ := run
    obtain ⟨_, _, failed, status, exit⟩ := live.returned code image back
      (fun i lo hi => safe saved i (by omega) hi)
    exact handler.extensionReject layout (caller.keep (saved.spills abi))
      failed.toFrame status exit kept
  | some pair =>
    obtain ⟨parts, after⟩ := pair
    rw [result] at run
    obtain ⟨z, work, state, back, amount⟩ := run
    obtain ⟨_, _, current, _, exit⟩ := live.returned code image back
      (fun i lo hi => safe state.saved i (by omega) hi)
    have table := state.table
    rw [buf] at table
    rw [dest] at amount
    refine ⟨_, _, _, _, state.ready, caller.keep (state.saved.spills abi), current,
      ?_, ⟨state.bound, amount, table⟩, exit⟩
    exact ⟨(read_same _ _ (fun i lo hi => safe state.saved i (by omega) (by omega))).trans span.address,
      (read_same _ _ (fun i lo hi => safe state.saved i (by omega) (by omega))).trans span.size,
      state.saved.borrow span.valid span.value, span.valid, span.bounds⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
