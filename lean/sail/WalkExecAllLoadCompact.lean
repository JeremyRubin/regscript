import WalkExecAllStreamWrite
import WalkExecAllLoadModel
import ExecPolicyLoadCompact
import ExecPolicyLoad32Write
import WalkExecAllOrdinarySteps

/-! LOADCOMPACT pays one tick through the 32-bit range and two
  beyond it. Noncanonical and incomplete inputs return before the fee. -/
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

theorem BaseHandler.loadCompact
    (code : PolicyOp.LoadCompact.Code e.text policy compact)
    (store : PolicyOp.Arith.ResultCode (loadLinked e.text 0) e.bytes e.addr policy)
    (model : LoadEffects effects)
    (family : b.toNat/16 = 11) :
    OrdinaryStep e (Cells e lengths storage) effects defs k pos b [43] rest := by
  intro st s a z work calls cursor w paid
  obtain ⟨t, m, u, _, op, active, data, hit⟩ :=
    handler.streamOp (kind := 43) (rest := rest) packed route family (by decide) paid
  let p := readLE e.initial 8 (e.v 10+40)
  let mid := Compact.after (t 10+40) (PolicyOp.base t+544) p e.length st.stream m
  have := active.stack.top
  have same : StreamStores t mid m :=
    fun i area pos => Compact.outside i pos (by omega)
  have reject := op.reject (s := s) (effects := effects) (defs := defs) handler.ctrl.entry handler.control
    (z := mid) (fun i area pos _ => same i area pos)
  obtain ⟨view, room, apart⟩ := op.view
  have step := code.run handler.move.move.entry.toLayout handler.move.image hit active data
    view room (fun i lo hi => (apart i lo hi).2)
  have balance := dispatchState.balance paid.before.balance.symm paid.funded
  rw [model.compact _ _ _ (dispatchState st) family paid.data.2.clean, loadCompactResult]
  change Run _ _ ((VM.readCompact st.stream).bind _) _
  cases parsed : VM.readCompact st.stream with
  | none =>
    rw [parsed] at step
    exact reject step
  | some pair =>
    obtain ⟨n, tail⟩ := pair
    rw [parsed] at step
    obtain ⟨advanced, result⟩ := step
    simp only [Option.bind_some]
    split
    · rename_i short
      rw [if_pos (by omega)] at result
      exact reject result
    rename_i funded
    rw [if_neg (by omega)] at result
    obtain ⟨_, r, out, frame, pointer, bytes, written, next⟩ := result
    obtain ⟨_, v, call, regs, entered⟩ := PolicyOp.Load32.write store handler.move.move.handler
      handler.move.image next frame.toFrame frame.machine frame.dest pointer bytes
    obtain ⟨size, suffix, _⟩ := loadCompactSpan parsed
    have len := view.remaining
    have count : tail.length = st.stream.length-Wire.compactWidth n := by
      rw [suffix, List.length_drop]
    let cost := PolicyOp.LoadCompact.fee n
    let fee := bodyCost (Batch.unitCost work) cost
    have changes : StreamStores t out (receipt t m fee) :=
      fun i area pos => (written i (by omega)).trans (same.charge fee i area pos)
    have done : readLE out 8 (t 10+56) = cursor+Wire.compactWidth n := by
      have := data.above
      refine (read_same _ _ ?_).trans (advanced.trans (by omega))
      exact fun i lo hi => (written i (by omega)).trans (receipt_outside _ _ _ _ (by omega))
    have length : (ReleaseWords.word n).length = 8 := by simp [ReleaseWords.word]
    rw [suffix]
    refine op.finish handler paid write (Nat.le_of_not_gt funded) size changes done
      call regs entered ?_ (by omega)
    have := call.sp
    have := op.sp
    exact fun _ => .inl (by omega)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
