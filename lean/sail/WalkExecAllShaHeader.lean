import ExecStreamDecode
import WalkExecAllExtensionWords
import WalkExecAllExtensionEntry
import WalkExecAllOrdinaryFields

/-! Carry the stream parser result into the live reader at the first
  selector, preserving the paid state and the walker spills. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl CSource.Charge

variable {e : Main} {k : Scope} {st : State} {s : Cpu} {w t u : Registers}
  {a z m : RAM} {lengths storage slots pos cursor fuel ext pc : Nat}
  {b kind : UInt8} {work : Work} {calls : UInt32} {bs args rest : Bytes}
  {policy writer cell take reader : Nat} {sites : BaseSites} {site : BatchId.Site}
  {effects : ReleaseControl.Effects State} {defs : List Routine}
open ExtensionOp ExtensionOp.Stream Extensions.StreamingSha
variable {f : Fields} {tags xs : Bytes} {v : Registers}

theorem streamFields (frame : Extensions.Opcode.stream.frame (b.toNat%16) (args++rest) =
    some (.op args rest)) :
    ∃ f header tags, args = header ++ tags ∧ Encoding header f ∧
      readFields (header ++ tags) = some f ∧ tags.length = f.count := by
  dsimp only [Extensions.Opcode.frame] at frame
  obtain ⟨f, read, size⟩ := Option.bind_eq_some_iff.mp frame
  have len := fixedWidth size
  have result := readFields_prefix read (by omega)
  obtain ⟨header, tags, rfl, wire⟩ := Encoding.split result
  exact ⟨f, header, tags, rfl, wire, result, by
    rw [List.length_append, wire.bounds.1] at len
    omega⟩

structure StreamFrame (domain : Nat → Prop) (t u : Registers) (pc : Nat) (m : RAM) (f : Fields) :
    Prop extends ExtensionOp.Frame domain t u pc m where
  machine : u 8 = t 10
  dst : u 9 = t 13
  rd : u 18 = t 11
  fields : Stream.Metadata t m (flag f) f.width f.count f.framed

theorem BaseHandler.streamHeader
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (code : Extended.Stream (loadLinked e.text 0) ext sites.byte)
    (wire : Encoding args f)
    (h : ExtensionEntry e lengths storage k pos (args++rest) b st s a m work calls cursor
      (ext+26) w t u) :
    ∃ z v n, WriteState e lengths storage k (pos+args.length) rest st z work calls cursor ∧
      WalkCaller e.domain e.v w t e.caller e.pc z e.site e.owner ∧
      StreamFrame e.domain t v (e.start+144) z f ∧ v 10 = f.count ∧
      Link.AtPC e.text e.domain s n (ext+213) v z := by
  have sp := h.caller.inner.top.trans h.caller.args.sp
  have := h.frame.stack.top
  have := h.reader
  have := handler.space.wire
  have endPC := h.ready.state.driver.bounds.2
  change e.activation.origin e.dir + (pos + (args++rest).length) ≤ e.program.length at endPC
  have live : Stream.Cursor e.domain t u (e.start+144) (e.caller 11+e.activation.origin e.dir)
      (pos+(args++rest).length) m m (args++rest) := by
    have ne : args ≠ [] := by cases wire <;> simp
    obtain ⟨x, tail, rfl⟩ := List.exists_cons_of_ne_nil ne
    obtain ⟨header, bytes, input⟩ := h.ready.segmentRead handler.ctrl.entry h.reader
    refine ⟨h.frame, h.state, h.dest, h.rd, h.execute, by omega, header, bytes, ?_, input,
      fun _ _ _ => rfl⟩
    simp only [List.cons_append, List.length_cons, List.length_append] at endPC ⊢
    omega
  obtain ⟨_, hit⟩ := h.hit
  obtain ⟨_, v, z, next, fields, size, done⟩ := live.decode code handler.links.leaf hit wire
  have same : ExtensionOp.Unchanged (e.v 2-writerDepth) (e.v 2) (e.v 2+10088) z m :=
    fun i out rd => next.same i (by omega) (by omega)
  have position := next.input.pos
  rw [h.reader, List.length_append, ← Nat.add_assoc, Nat.add_sub_cancel] at position
  exact ⟨z, v, _, h.ready.extensionAdvance handler same position,
    h.caller.keep (fun i lo => next.same i (by omega) (by omega)),
    ⟨next.toFrame, next.machine, next.dst, next.reader, fields⟩, size, done⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
