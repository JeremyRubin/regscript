import ExecJoinCopyCall
import WalkExecAllJoin
import WalkExecAllSegmentCursor
import WalkExecAllExtensionExit

/-! A single scalar JOIN pays no body charge. It still resolves the
  selector and uses the ordinary writer, including its bank checks. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 1800000

open ReleaseBatch ReleaseControl Verifier CSource.Charge

variable {e : Main} {lengths storage slots policy take reader writer cell ext : Nat}
  {site : BatchId.Site} {sites : BaseSites} {defs : List Routine}
  {effects : ReleaseControl.Effects State} {k : Scope} {pos cursor fuel ptr : Nat}
  {b sel : UInt8} {rest xs : Bytes} {work : Work} {calls : UInt32}
  {w t u v : Registers} {m a : RAM} {s : Cpu} {st : State}

variable (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)

include handler

theorem BaseHandler.joinCopyWrite
    (copy : ExtensionOp.Join.CopyCode (loadLinked e.text 0) ext policy)
    (layout : ExtensionOp.Layout (loadLinked e.text 0) ext)
    (write : StepWriter e lengths storage writer)
    (ready : WriteState e lengths storage k pos rest st m work calls cursor)
    (caller : WalkCaller e.domain e.v w t e.caller e.pc m e.site e.owner)
    (machine : v 10 = e.v 10) (dst : v 13 = b.toNat%16)
    (active : ExtensionOp.Join.CopyCall e.domain t v (e.start+154) ext a)
    (safe : ∀ i, ExtensionOp.base t+3800 ≤ i → i < t 2 → m i = a i)
    (span : PolicyOp.Move.AtSpan e.text e.domain s v (ext+130) policy writer m ptr xs)
    (source : SourcePointer e m lengths storage st xs ptr) (bound : xs.length ≤ 520) :
    Run (e.model (invariant e (Cells e lengths storage)) effects defs) s
      (writeValue st b xs) (e.live (invariant e (Cells e lengths storage)) k pos rest) := by
  obtain ⟨n, y, invoke, hit⟩ := span
  have := caller.inner.top.trans caller.args.sp
  have := active.sp
  have := active.stack.top
  have := invoke.sp
  have := invoke.stack.top
  let z := PolicyOp.Move.spanRAM v m ptr xs.length
  have keep (i : Nat) (away : i < PolicyOp.base v+16 ∨ PolicyOp.base v+32 ≤ i) :
      z i = m i := by
    unfold z PolicyOp.Move.spanRAM
    rw [store_outside _ _ _ _ _ (by omega), store_outside _ _ _ _ _ (by omega)]
  have current := ready.scratch (z := z) handler.ctrl.entry handler.space handler.arena handler.origin
    (fun i away => keep i (by omega))
  have saved := caller.keep (a := z) (fun i live => keep i (by omega))
  have dest : WriteCall e s y z writer (policy+760) (b.toNat%16) ptr xs :=
    ⟨PolicyOp.Size.AtWord.fits hit invoke.stack.fits (fun i other =>
      invoke.fixed i (by simp [volatile]; omega) (by omega) (by simp [PolicyOp.slots]; omega)),
      invoke.link, invoke.machine.trans machine, invoke.dest.trans dst, invoke.ptr, invoke.len,
      invoke.value, n, hit⟩
  apply WriteOutcome.finish (write current dest (by omega)
    (source.writerSource ready.cells handler.rom) bound) handler.control handler.ctrl.entry
  intro back r ok returned spills held
  have answer := ExtensionOp.Join.copyReturn invoke handler.move.move.handler
    handler.move.move.entry.toLayout handler.move.image returned (fun i lo hi => held i lo (by omega))
  apply joinStatus handler.links.exit (saved.keep spills)
  apply active.resume copy layout handler.move.image answer
  intro i lo hi
  exact (held i (by omega) (by omega)).trans ((keep i (by omega)).trans (safe i lo hi))

theorem BaseHandler.joinScalar
    (copy : ExtensionOp.Join.CopyCode (loadLinked e.text 0) ext policy)
    (layout : ExtensionOp.Layout (loadLinked e.text 0) ext)
    (write : StepWriter e lengths storage writer)
    (ready : WriteState e lengths storage k pos (sel::rest) st m work calls cursor)
    (caller : WalkCaller e.domain e.v w t e.caller e.pc m e.site e.owner)
    (machine : t 10 = e.v 10) (readerEq : t 11 = e.v 2+10088) (dst : t 13 = b.toNat%16)
    (frame : ExtensionOp.Join.Tagged e.domain t u (e.start+154) m 1)
    (hit : Link.AtPC e.text e.domain s fuel (ext+124) u m) :
    Run (e.model (invariant e (Cells e lengths storage)) effects defs) s
      ((SourceOp.value st.registers st.banks k.ids.head? sel).bind (writeValue st b))
      (e.live (invariant e (Cells e lengths storage)) k (pos+1) rest) := by
  have image := handler.move.image
  have entry := handler.ctrl.entry
  obtain ⟨q, active, start⟩ := copy.enter image hit frame
  have := active.sp
  have := active.stack.top
  have := caller.inner.top.trans caller.args.sp
  have := handler.space.room
  have := entry.high
  have := entry.top
  have := entry.machine
  have mac := active.machine.trans machine
  have rd := active.reader.trans readerEq
  have stack : PolicyOp.Stack e.domain q (ext+130) := by
    refine ⟨active.fits, active.link, by omega, ?_⟩
    intro i lo hi
    unfold PolicyOp.base at lo hi
    exact handler.space.mapped i (by omega) (by omega)
  have := stack.top
  have budget : PolicyOp.VerifyMachine e.domain q m work := by
    have data := handler.extensionVerifyMachine caller machine ready.state.budget
    refine ⟨by omega, ?_, ?_, ?_, ?_, ?_⟩
    all_goals rw [active.machine]
    · exact data.room
    · exact data.mapped
    · exact data.packed
    · exact data.spent
    exact data.left
  have := handler.space.wire
  have := handler.space.rom
  have endPC := ready.state.driver.bounds.2
  simp only [Scope.reader, List.length_cons] at endPC
  obtain ⟨header, wire, input⟩ := ready.segmentRead entry rd
  have rom := ready.state.rom.toRodata
  rw [handler.origin] at rom
  obtain ⟨_, r, call, next, _⟩ := handler.move.move.enter image start stack active.kind budget
    header (by omega) (by omega) wire input (by
      change e.caller 11 + e.activation.origin e.dir + (pos+(sel::rest).length)
        ≤ PolicyOp.base q ∨ q 2 ≤ e.caller 11 + e.activation.origin e.dir
      rw [List.length_cons]
      omega) rom (by omega)
  let z := PolicyOp.verifyRAM q (pos+(sel::rest).length) (sel::rest) m
  have current : WriteState e lengths storage k (pos+1) rest st z work calls cursor :=
    (ready.scratch (z := PolicyOp.saved q m) entry handler.space handler.arena handler.origin
      (fun i away => PolicyOp.saved.keep stack.room (by omega))).segmentAdvance handler rd
  have saved := caller.keep (a := z) (fun i live => PolicyOp.verifyRAM.keep stack (by omega) (by omega))
  have safe (i : Nat) (lo : ExtensionOp.base t+3800 ≤ i) (hi : i < t 2) : z i = m i :=
    PolicyOp.verifyRAM.keep stack (by omega) (by omega)
  have target := call.target.trans mac
  have inside : e.v 2-writerDepth ≤ r 12 ∧ r 12+16 ≤ e.v 2 := by rw [call.out]; omega
  have state := current.state
  rw [handler.origin] at state
  have data := state.operandInputs entry handler.move.constants (by omega)
    (a := z) (fun _ _ _ => rfl) target inside
  have ordinal := current.frames.ordinal current.idle
  have same := RangeWrites.refl e.v z
  cases value : SourceOp.value st.registers st.banks k.ids.head? sel with
  | none =>
    have missing := handler.ctrl.reads current.cells same target inside handler.move.select
      handler.access image next call.args data
    rw [ordinal, value] at missing
    have answer := call.finish (value := none) handler.move.move.handler
      handler.move.move.entry.toLayout image missing
    obtain ⟨_, _, kept, zero, done⟩ := answer
    exact Link.ThroughMemory.done (handler.extensionReject layout saved
      (active.keep kept safe) zero (done.then_tail image (by decide) (copy.resume _)) current.kept)
  | some xs =>
    obtain ⟨p, back, borrow, _, pointer⟩ := current.cells.resolve entry handler.space
      handler.rom handler.arena handler.gap handler.endPtr same ordinal value same target inside
      handler.move.select handler.access image next call.args data
    exact handler.joinCopyWrite copy layout write current saved mac (active.dest.trans dst)
      active safe (call.found handler.move.move.handler image back borrow) pointer
      (current.cells.sourceBound handler.arena _ _ _ value)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
