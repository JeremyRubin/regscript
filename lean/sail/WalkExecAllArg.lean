import WalkExecAllStreamWrite
import WalkExecAllArgModel
import ExecPolicyArg
import WalkExecAllOrdinarySteps

/-! ARG consumes a canonical length and exactly that many bytes.
  Its source still points into the original caller stream. -/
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

theorem BaseHandler.arg
    (code : PolicyOp.Arg.Code e.text policy compact take)
    (model : ArgEffects effects) (family : b.toNat/16 = 11) :
    OrdinaryStep e (Cells e lengths storage) effects defs k pos b [1] rest := by
  intro st s a z work calls cursor w paid
  obtain ⟨t, m, u, _, op, active, data, hit⟩ :=
    handler.streamOp (kind := 1) (rest := rest) packed route family (by decide) paid
  let p := readLE e.initial 8 (e.v 10+40)
  let mid := Compact.after (t 10+40) (PolicyOp.base t+560) p e.length st.stream m
  have := active.stack.top
  have same : StreamStores t mid m :=
    fun i area pos => Compact.outside i pos (by omega)
  have reject := op.reject (s := s) (effects := effects) (defs := defs)
    handler.ctrl.entry handler.control (z := mid) (fun i area pos _ => same i area pos)
  obtain ⟨view, room, apart⟩ := op.view
  have step := code.run handler.move.move.entry.toLayout handler.move.move.handler
    handler.move.image hit active op.op data view room apart
  have balance := dispatchState.balance paid.before.balance.symm paid.funded
  rw [model.run _ _ _ (dispatchState st) family paid.data.2.clean, argResult]
  change Run _ _ ((VM.readCompact st.stream).bind _) _
  cases parsed : VM.readCompact st.stream with
  | none =>
    rw [parsed] at step
    exact reject step
  | some pair =>
    obtain ⟨n, tail⟩ := pair
    rw [parsed] at step
    obtain ⟨_, result⟩ := step
    simp only [Option.bind_some]
    split
    · rename_i short
      rw [if_pos (by omega)] at result
      exact reject result
    rename_i funded
    rw [if_neg (by omega)] at result
    let fee := bodyCost (Batch.unitCost work) (VM.units n)
    have charge := same.charge fee
    split
    · rename_i short
      rw [if_pos short] at result
      exact op.reject handler.ctrl.entry handler.control charge.changes result
    rename_i enough
    rw [if_neg enough] at result
    obtain ⟨advanced, _, v, call, regs, entered⟩ := result
    obtain ⟨size, suffix, _⟩ := loadCompactSpan parsed
    have len := view.remaining
    have count : tail.length = st.stream.length-Wire.compactWidth n := by
      rw [suffix, List.length_drop]
    have eq : tail.drop n = st.stream.drop (Wire.compactWidth n+n) := by
      rw [suffix, List.drop_drop]
    have src : WriterSource e v (p+(e.length-tail.length)) (tail.take n) := by
      intro _
      refine .inr (.inr (.inr (.inl ?_)))
      intro i lo hi
      rw [List.length_take] at hi
      unfold p at lo hi
      exact op.ready.remaining.safe i (by omega) (by omega)
    rw [eq]
    refine op.finish (n := Wire.compactWidth n+n) (cost := VM.units n)
      handler paid write (by omega) (by omega) ?_ (advanced.trans (by omega))
      call regs entered src (by rw [List.length_take]; omega)
    exact fun i area pos => (Take.outside _ _ _ _ _ _ _ _ pos (.inr (by omega))).trans
      (charge i area pos)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
