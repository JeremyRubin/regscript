import WalkExecAllSegmentList
import WalkExecAllSegmentCursor
import WalkExecAllJoinReturn
import WalkExecAllJoinScalar

/-! Unframed scalar JOIN uses the copy kernel. Other vectors enter
  the segment reader, where one selector may expand into many elements. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl Verifier CSource.Charge

variable {e : Main} {lengths storage slots start policy take reader writer cell ext : Nat}
  {site : BatchId.Site} {sites : BaseSites} {defs : List Routine}
  {ctx : Extensions.TxGet.Context} {host : ReleaseMachine.Host}
  {k : Scope} {pos cursor fuel : Nat} {b : UInt8} {args rest : Bytes} {work : Work}
  {calls : UInt32} {w t u : Registers} {m : RAM} {s : Cpu} {st : State}

theorem BaseHandler.join
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (segments : SegmentCode (loadLinked e.text 0) sites.segments start sites.source)
    (code : ExtensionOp.Join.Code (loadLinked e.text 0) ext)
    (target : ExtensionOp.Join.Calls (loadLinked e.text 0) ext sites.byte start writer)
    (copy : ExtensionOp.Join.CopyCode (loadLinked e.text 0) ext policy)
    (layout : ExtensionOp.Layout (loadLinked e.text 0) ext)
    (write : StepWriter e lengths storage writer)
    (family : b.toNat/16 = 6)
    (fields : Extensions.Opcode.join.frame (b.toNat%16) (args ++ rest) = some (.op args rest))
    (ready : WriteState e lengths storage k (pos+1) (args++rest) st m work calls cursor)
    (caller : WalkCaller e.domain e.v w t e.caller e.pc m e.site e.owner)
    (machine : t 10 = e.v 10) (readerEq : t 11 = e.v 2+10088) (dst : t 13 = b.toNat%16)
    (frame : ExtensionOp.Join.Caller e.domain t u (e.start+154) m)
    (rd : u 18 = t 11) (execute : u 19 = 0)
    (hit : Link.AtPC e.text e.domain s fuel (ext+51) u m) :
    Run (e.model (invariant e (Cells e lengths storage)) (Extensions.services ctx host) defs) s
      ((Extensions.services ctx host).ordinary k.ids pos b args st)
      (e.live (invariant e (Cells e lengths storage)) k (pos+1+args.length) rest) := by
  obtain ⟨count, tags, rfl, width⟩ := joinFields fields
  have entry := handler.ctrl.entry
  have sp := caller.inner.top.trans caller.args.sp
  have := frame.stack.top
  have := handler.space.wire
  have := handler.space.room
  have endPC := ready.state.driver.bounds.2
  simp only [Scope.reader, List.cons_append, List.length_cons, List.length_append] at endPC
  obtain ⟨header, wire, input⟩ := ready.segmentRead entry readerEq
  obtain ⟨_, y, active, checked⟩ := target.enter handler.links.leaf hit frame rd execute
    (by omega) header wire input (by
      change e.caller 11 + e.activation.origin e.dir + (pos+1+((count::tags)++rest).length)
        ≤ ExtensionOp.base t ∨ t 2 ≤ e.caller 11 + e.activation.origin e.dir
      rw [List.length_append, List.length_cons]
      omega)
  let a := ExtensionOp.Join.readTag t m (pos+1+(count::(tags++rest)).length) count (tags++rest)
  have next : WriteState e lengths storage k (pos+1+1) (tags++rest) st a work calls cursor := by
    apply (ready.segmentAdvance handler readerEq).scratch entry handler.space handler.arena
      handler.origin
    intro i outside
    exact store_outside _ _ _ _ _ (by omega)
  have saved : WalkCaller e.domain e.v w t e.caller e.pc a e.site e.owner :=
    caller.keep (fun i live => ExtensionOp.Join.readTag.keep (by omega) (by omega))
  have vector :
      Extensions.StreamingSha.single (count::tags) = false →
      ∀ {n r}, ExtensionOp.Join.Tagged e.domain t r (e.start+154) a count →
        Link.AtPC e.text e.domain s n (ext+140) r a →
      Run (e.model (invariant e (Cells e lengths storage)) (Extensions.services ctx host) defs) s
        ((Extensions.services ctx host).ordinary k.ids pos b (count::tags) st)
        (e.live (invariant e (Cells e lengths storage)) k (pos+1+(count::tags).length) rest) := by
    intro normal n r tagged branch
    obtain ⟨_, v, call, entered⟩ := target.list handler.move.image branch tagged
    have := call.sp
    have := call.buffer
    have := call.destPtr
    have arguments : SegmentArgs e v := by
      refine ⟨call.state.trans machine, call.reader.trans readerEq, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals try unfold SegmentOp.bottom
      all_goals omega
    have run := handler.segmentList segments arguments (by omega) call.fits call.link
      (call.count.trans width) next entered
    rw [show pos+1+1+tags.length = pos+1+(count::tags).length by rw [List.length_cons]; omega] at run
    rw [joinModel ctx host k.ids pos b count tags st family width ready.cells.clean normal]
    exact handler.joinReturn code target layout write saved machine dst call arguments run
  by_cases one : count = 1
  · subst count
    obtain ⟨sel, rfl⟩ := List.length_eq_one_iff.mp (show tags.length = 1 from width.symm)
    obtain ⟨hd, span, source⟩ := next.segmentRead entry readerEq
    obtain ⟨_, _, live, branch⟩ := target.oneSelector handler.move.image checked active
      hd span (sel := sel) source
    by_cases scalar : sel < 128
    · rw [if_pos scalar] at branch
      rw [singleJoinModel ctx host k.ids pos b sel st family scalar ready.cells.clean
        (ready.cells.sourceBound handler.arena _ _)]
      exact handler.joinScalar copy layout write next saved machine readerEq dst live branch
    rw [if_neg scalar] at branch
    exact vector (by simp [Extensions.StreamingSha.single, scalar]) live branch
  obtain ⟨_, _, live, branch⟩ := target.many handler.move.image checked active one
  apply vector _ live branch
  unfold Extensions.StreamingSha.single
  split
  · rename_i eq
    exact (one (List.cons.inj eq).1).elim
  rfl

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
