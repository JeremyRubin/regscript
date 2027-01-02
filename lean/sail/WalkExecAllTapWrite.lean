import WalkExecAllTapState
import ExecTapBoundary

/-! A zero-depth fold reuses its original source. Otherwise the last
  digest is on the TAPBRANCH stack. The writer preserves both frames
  through the return to the instruction dispatch loop. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

open ReleaseBatch ReleaseControl Verifier CSource.Charge

set_option maxRecDepth 32768
set_option maxHeartbeats 1200000

variable {e : Main} {lengths storage slots start policy take reader writer cell ext word : Nat}
  {site : BatchId.Site} {sites : BaseSites} {defs : List Routine}
  {ctx : Extensions.TxGet.Context} {host : ReleaseMachine.Host}
  {k : Scope} {pos cursor fuel : Nat} {b id src sel : UInt8} {args rest xs : Bytes} {work : Work}
  {calls : UInt32} {v w t u : Registers} {a m z : RAM} {s : Cpu} {st : State}
  {bank : ReleaseMachine.Bank} {d : ReleaseDirectory.Bank} {depth first p : Nat}

open ExtensionOp

theorem BaseHandler.tapWrite {sha dst : Nat} {node : Bytes}
    {effects : ReleaseControl.Effects State}
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (layout : ExtensionOp.Layout (loadLinked e.text 0) ext)
    (route : Tap.Route (loadLinked e.text 0) ext start)
    (code : Tap.Code (loadLinked e.text 0) start sites.byte sites.operand word sha writer)
    (write : StepWriter e lengths storage writer)
    (ready : WriteState e lengths storage k pos rest st m work calls cursor)
    (caller : TapCaller e w t v b m)
    (hit : Link.AtPC e.text e.domain s fuel (start+197) u m)
    (output : Tap.Output e.domain v u (ext+435) m dst xs)
    (source : ∀ r, WriterSource e r p node)
    (location : (dst = p ∧ xs = node) ∨ dst = Tap.base v+33) :
    Run (e.model (invariant e (Cells e lengths storage)) effects defs) s
      (writeValue st b xs) (e.live (invariant e (Cells e lengths storage)) k pos rest) := by
  have image := handler.move.image
  let q := put (Tap.outputRegs rv u) 1 (address (start+201))
  have call := (hit.then_tail image (by decide) (code.output rv u)).then_tail image
    (by decide) (RV64.Replay.direct_call code.write _)
  have live : Tap.Frame e.domain v q (ext+435) m := by
    unfold q Tap.outputRegs
    iterate 3 refine Tap.Frame.put ?_ _ _ (by decide)
    exact output.toFrame
  have := caller.caller.inner.top.trans caller.caller.args.sp
  have := caller.frame.stack.top
  have := caller.frame.sp
  have := live.stack.top
  have := live.sp
  have size := output.len
  have invoke : WriteCall e s q m writer (start+201) (b.toNat%16) dst xs := by
    refine ⟨PolicyOp.Size.AtWord.fits call live.stack.fits ?_, rfl, ?_, ?_, output.value,
      output.size, output.src, _, call⟩
    · intro i other
      exact live.fixed i (by simp [volatile]; omega) (by omega) (by simp [Tap.slots]; omega)
    · change rv.plus (u 9) 0 = _
      rw [output.state, ← caller.machine]
      exact Nat.mod_eq_of_lt (live.stack.fits 10)
    change rv.plus (u 8) 0 = _
    rw [output.dst, ← caller.dst]
    exact Nat.mod_eq_of_lt (live.stack.fits 12)
  have valid : WriterSource e q dst xs := by
    rcases location with ⟨rfl, rfl⟩ | rfl
    · exact source q
    exact fun _ => .inl (by omega)
  apply WriteOutcome.finish (write ready invoke (by omega) valid (by omega))
    handler.control handler.ctrl.entry
  intro back r ok returned spills kept
  obtain ⟨_, y, saved, status, done⟩ := returned
  have exit := live.keep saved (a := r) (fun i lo hi => kept i (by omega) (by omega))
  obtain ⟨_, fixed, value, ret⟩ := exit.finish code image
    (done.then_tail image (by decide) (code.done y))
  have frame := caller.frame.keep fixed (a := r) (fun i lo hi => kept i (by omega) (by omega))
  have resume := handler.extensionStatus layout (caller.caller.keep spills) frame
    (ret.then_tail image (by decide) (route.done _))
  rw [value, status] at resume
  exact resume

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
