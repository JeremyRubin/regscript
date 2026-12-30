import WalkExecAllJoin
import WalkExecAllSegmentCall
import ExecJoinDescriptors
import WalkExecAllJoinModel
import WalkExecAllBaseMemory

/-! Return from the segment reader into JOIN. Rejection needs only the
  saved caller frames. On success, JOIN consumes the updated banks and
  the table of borrowed spans at the post-selector cursor. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl Verifier CSource.Charge

variable {e : Main} {k : Scope} {st : State} {s : Cpu} {w t r u v : Registers}
  {m h : RAM} {lengths storage slots pos cursor : Nat}
  {b count : UInt8} {work : Work} {calls : UInt32} {tags rest : Bytes}
  {policy writer cell take reader : Nat} {sites : BaseSites} {site : BatchId.Site}
  {effects : ReleaseControl.Effects State} {defs : List Routine}

private theorem segmentAnswer {pc : Nat} {ok : Bool} (held : Preserved u v)
    (answer : PolicyOp.Answer e.text e.domain s v pc h ok) :
    Batch.CallResult e.text e.domain s u pc h ok := by
  obtain ⟨_, _, saved, status, done⟩ := answer
  exact ⟨_, _, held.trans saved, status, done⟩

private theorem segmentSpills (saved : SegmentSaved e v h m) (args : SegmentCall e v t)
    (abi : BaseArgs e.v t e.start b) (top : BaseOp.base t+1648 = t 2) :
    ∀ j, BaseOp.base t+1584 ≤ j → j < t 2 → h j = m j := by
  have := abi.sp
  have := args.sp
  have := args.buffer
  have := args.dest
  exact fun j lo hi => saved j (by omega)

theorem BaseHandler.joinReturn
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (code : BaseOp.Join.Code (loadLinked e.text 0) sites.base)
    (store : BaseOp.DigitsWrite (loadLinked e.text 0) sites.base writer)
    (write : StepWriter e lengths storage writer)
    (initial : BaseEntry e sites.base k pos b (count::tags) rest s w t r m
      (Batch.unitCost work) (calls+1))
    (invoke : BaseInvoke e.domain t u (e.start+248) (sites.base+112) (t 11) 528 m)
    (held : Preserved u v) (args : SegmentCall e v t)
    (out : SegmentReturn e s v (sites.base+112) lengths storage k (pos+1+(count::tags).length)
      rest m (calls+1) cursor (SegmentOp.decode k.ids.head? tags (dispatchState st))) :
    Run (e.model (invariant e (Cells e lengths storage)) effects defs) s
      (joinResult k.ids.head? b tags (dispatchState st))
      (e.live (invariant e (Cells e lengths storage)) k (pos+1+(count::tags).length) rest) := by
  unfold joinResult
  cases decode : SegmentOp.decode k.ids.head? tags (dispatchState st) with
  | none =>
    rw [decode] at out
    obtain ⟨h, answer, saved, kept⟩ := out
    have returned : PolicyOp.Answer e.text e.domain s t (e.start+248) h false :=
      code.resumeReader handler.links.entry.toLayout handler.move.image invoke.toByteCaller
        (segmentAnswer held answer) (segmentSpills saved args initial.abi invoke.stack.top)
    have status := baseStatus handler.links (initial.caller.keep (saved.spills args.toSegmentArgs)) returned
    have finish := handler.control.finish
    have failed := status.failed finish.status finish.image (by decide) (by decide)
    exact Link.ThroughMemory.done ⟨h, failed.free finish.status finish.exit finish.image,
      kept, by simp⟩
  | some pair =>
    obtain ⟨parts, after⟩ := pair
    rw [decode] at out
    obtain ⟨h, next, current, answer, size⟩ := out
    have table := current.table
    rw [args.buffer] at table
    rw [args.dest] at size
    have resolved := BaseOp.Join.Parts.ofDescriptors (v := t) table size current.bound
      (fun _ _ valid _ => valid.join initial.abi)
    have mapped := (initial.readerSpace handler.ctrl.entry handler.space).1
    exact handler.joinFinish code store write current.ready
      (initial.caller.keep (current.saved.spills args.toSegmentArgs)) initial.abi mapped invoke.toByteCaller
      (segmentAnswer held answer) (segmentSpills current.saved args initial.abi invoke.stack.top) resolved

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
