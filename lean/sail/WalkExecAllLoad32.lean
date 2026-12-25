import WalkExecAllStreamWrite
import WalkExecAllLoadModel
import ExecPolicyLoad32
import ExecPolicyLoad32Write
import WalkExecAllOrdinarySteps

/-! LOAD32 debits before touching the stream. On success it
  consumes four bytes and writes a zero-extended big-endian word. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl Verifier CSource.Charge

variable {e : Main} {k : Scope} {st : State} {s : Cpu} {w t u q : Registers}
  {a z m h : RAM} {lengths storage slots pos cursor ptr fuel pc cost : Nat}
  {b hi lo off sel : UInt8} {work : Work} {calls : UInt32} {args rest xs : Bytes}
  {policy writer cell take reader : Nat} {sites : BaseSites}
  {site : BatchId.Site} {effects : ReleaseControl.Effects State} {defs : List Routine}

variable {byte slice product bank compact : Nat}
  (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
  (packed : PackedCode e.text e.start byte policy slice product bank)
  (route : PolicyOp.Words.Route e.text e.bytes e.addr policy)
  (write : StepWriter e lengths storage writer)

include handler packed route write

theorem BaseHandler.load32
    (code : PolicyOp.Load32.Code (loadLinked e.text 0) policy take)
    (upper : PolicyOp.Load32.Writer (loadLinked e.text 0) policy)
    (store : PolicyOp.Arith.ResultCode (loadLinked e.text 0) e.bytes e.addr policy)
    (model : LoadEffects effects) (family : b.toNat/16 = 11) :
    OrdinaryStep e (Cells e lengths storage) effects defs k pos b [42] rest := by
  intro st s a z work calls cursor w paid
  obtain ⟨t, m, u, _, op, active, data, hit⟩ :=
    handler.streamOp (kind := 42) (rest := rest) packed route family (by decide) paid
  have := active.stack.top
  obtain ⟨view, _, apart⟩ := op.view
  obtain ⟨_, _, nonnull, bytes, _⟩ := op.ready.streamView
  have step := code.run (stream := st.stream) handler.move.move.entry.toLayout
    handler.control.reserve.leaf hit active data view.pointer (view.size.trans view.remaining)
    view.position nonnull bytes (fun i lo hi => apart i lo (by rw [view.remaining]; omega))
  have balance := dispatchState.balance paid.before.balance.symm paid.funded
  rw [model.narrow _ _ _ (dispatchState st) family paid.data.2.clean, load32Result,
    show (dispatchState st).stream = st.stream from rfl]
  split
  · rename_i zero
    rw [if_pos (by omega)] at step
    exact op.reject handler.ctrl.entry handler.control (fun _ _ _ _ => rfl) step
  rename_i funded
  rw [if_neg (by omega)] at step
  split
  · rename_i short
    rw [if_pos short] at step
    exact op.reject handler.ctrl.entry handler.control
      (fun i _ _ fee => receipt_outside _ _ _ _ fee) step
  rename_i enough
  change ¬st.stream.length < 4 at enough
  rw [if_neg enough] at step
  obtain ⟨_, r, live, value, next⟩ := step
  obtain ⟨_, frame, machine, dest, pointer, span, prepared⟩ :=
    upper.run handler.move.image next live.toFrame live.machine live.dest value
  obtain ⟨_, v, call, regs, entered⟩ := PolicyOp.Load32.write store handler.move.move.handler
    handler.move.image prepared frame machine dest pointer span
  have size : (ReleaseWords.word (VM.unsigned (st.stream.take 4).reverse)).length = 8 := by
    simp [ReleaseWords.word]
  refine op.finish (n := 4) (cost := 1) handler paid write (by omega) (by omega) ?_ ?_
    call regs entered ?_ (by omega)
  · exact fun i area pos => (PolicyOp.Arith.output.keep (by omega)).trans
      (PolicyOp.Load32.outside i (by omega) pos)
  · have := data.above
    refine (read_same _ _ (fun i lo hi => PolicyOp.Arith.output.keep (by omega))).trans
      (PolicyOp.Load32.cursor ?_ (by omega))
    exact (read_same _ _ (fun i lo hi => receipt_outside _ _ _ _ (by omega))).trans
      (view.size.trans view.remaining)
  have := call.sp
  have := op.sp
  exact fun _ => .inl (by omega)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
