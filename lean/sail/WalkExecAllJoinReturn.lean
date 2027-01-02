import WalkExecAllJoin
import WalkExecAllSegmentCall
import ExecJoinDescriptors
import WalkExecAllJoinModel
import ExecJoinEnter

/-! Return from the segment reader into JOIN. Rejection needs only the
  saved caller frames. On success, JOIN consumes the updated banks and
  the table of borrowed spans at the post-selector cursor. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl Verifier CSource.Charge

variable {e : Main} {k : Scope} {st : State} {s : Cpu} {w t r u v : Registers}
  {m h : RAM} {lengths storage slots pos cursor : Nat}
  {b count : UInt8} {work : Work} {calls : UInt32} {tags rest : Bytes}
  {policy writer cell take reader ext start : Nat} {sites : BaseSites} {site : BatchId.Site}
  {effects : ReleaseControl.Effects State} {defs : List Routine}

private theorem joinSaved (saved : SegmentSaved e v h m)
    (call : ExtensionOp.Join.ListCall e.domain t v (e.start+154) ext m count)
    (sp : t 2 + 112 = e.v 2) :
    (∀ j, ExtensionOp.base t+3800 ≤ j → j < t 2 → h j = m j) ∧
    readLE h 1 (ExtensionOp.base t+17) = count.toNat := by
  have := call.sp
  have := call.buffer
  have := call.destPtr
  have := call.stack.top
  exact ⟨fun j lo hi => saved j (by omega),
    (read_same _ _ (fun j lo hi => saved j (by omega))).trans call.slot⟩

private theorem joinBounded {xs : List Bytes} {p : Nat}
    (table : SegmentOp.Descriptors e.domain h p xs (SegmentValid e)) :
    xs.all (fun x => decide (x.length ≤ 520)) = true := by
  rw [List.all_eq_true]
  intro x member
  obtain ⟨i, read⟩ := List.mem_iff_getElem?.mp member
  obtain ⟨_, _, _, _, size, _⟩ := table i x read
  exact decide_eq_true size

theorem BaseHandler.joinReturn
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (code : ExtensionOp.Join.Code (loadLinked e.text 0) ext)
    (target : ExtensionOp.Join.Calls (loadLinked e.text 0) ext sites.byte start writer)
    (layout : ExtensionOp.Layout (loadLinked e.text 0) ext)
    (write : StepWriter e lengths storage writer)
    (caller : WalkCaller e.domain e.v w t e.caller e.pc m e.site e.owner)
    (machine : t 10 = e.v 10) (dst : t 13 = b.toNat%16)
    (call : ExtensionOp.Join.ListCall e.domain t v (e.start+154) ext m count)
    (args : SegmentArgs e v)
    (out : SegmentReturn e s v (ext+148) lengths storage k pos rest m calls cursor
      (SegmentOp.decode k.ids.head? tags st)) :
    Run (e.model (invariant e (Cells e lengths storage)) effects defs) s
      (joinResult k.ids.head? b count tags st)
      (e.live (invariant e (Cells e lengths storage)) k pos rest) := by
  have sp := caller.inner.top.trans caller.args.sp
  unfold joinResult
  cases decode : SegmentOp.decode k.ids.head? tags st with
  | none =>
    rw [decode] at out
    obtain ⟨h, answer, saved, kept⟩ := out
    have returned : PolicyOp.Answer e.text e.domain s t (e.start+154) h false :=
      code.resumeReader layout handler.move.image call.toCaller
        (ok := false) answer (joinSaved saved call sp).1
    have status := joinStatus handler.links.exit (caller.keep (saved.spills args)) returned
    have finish := handler.control.finish
    have failed := status.failed finish.status finish.image (by decide) (by decide)
    exact Link.ThroughMemory.done ⟨h, failed.free finish.status finish.exit finish.image,
      kept, by simp⟩
  | some pair =>
    obtain ⟨parts, after⟩ := pair
    rw [decode] at out
    obtain ⟨h, next, current, answer, size⟩ := out
    have table := current.table
    rw [call.buffer] at table
    rw [call.destPtr] at size
    have resolved : ExtensionOp.Join.Parts e.domain t h parts := by
      apply ExtensionOp.Join.Parts.ofDescriptors table size current.bound
      intro p len valid _
      obtain ⟨outside, clear⟩ := valid
      exact ⟨by unfold ExtensionOp.base; omega, by rw [machine]; exact clear⟩
    obtain ⟨same, tag⟩ := joinSaved current.saved call sp
    simp only [Option.bind_some, if_pos (joinBounded table)]
    exact handler.joinFinish code target layout write current.ready
      (caller.keep (current.saved.spills args)) machine dst call.toCaller answer same tag resolved

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
