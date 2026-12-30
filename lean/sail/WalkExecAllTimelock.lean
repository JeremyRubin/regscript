import WalkExecAllTimelockFinish
import WalkExecAllPolicyFinish
import ExecPolicyTimelockAmount
import ExecPolicyTimelockCheck

/-! Replay the shared timelock path from the effect dispatch through
  amount decoding and the selected absolute or relative check. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl Verifier CSource.Charge

variable {e : Main} {k : Scope} {lengths storage slots pos : Nat} {b kind sel : UInt8}
  {rest : Bytes} {policy writer cell take reader : Nat} {sites : BaseSites}
  {site : BatchId.Site} {effects : ReleaseControl.Effects State} {defs : List Routine}
  {svc : Link.Services}

theorem BaseHandler.timelock
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (read : PolicyOp.Timelock.ReadCode e.text e.bytes e.addr policy sites.operand)
    (decode : PolicyOp.Timelock.AmountCode (loadLinked e.text 0) policy)
    (compare : PolicyOp.Timelock.CheckCode (loadLinked e.text 0) policy)
    (installed : InstalledServices e svc)
    (model : TimelockEffects svc.context effects)
    (family : Effect.handles b) (assigned : ReleaseEffectFields.kind b = some kind)
    (which : kind = 17 ∨ kind = 18 ∨ kind = 28 ∨ kind = 29) :
    OrdinaryStep e (Cells e lengths storage) effects defs k pos b [sel] rest := by
  intro st s a z work calls cursor w paid
  have entered := paid.enterEffect handler.control handler.ctrl.entry handler.space family assigned
  have result := handler.timelockRead read which paid entered
  rw [model.run _ _ _ kind _ (dispatchState st) assigned which paid.data.2.clean, timelockResult]
  change Run _ _ ((SourceOp.value st.registers st.banks k.ids.head? sel).bind fun xs =>
    (PolicyNumber.timelockAmount xs).bind fun n =>
      if PolicyOp.Timelock.allows svc.context kind n then some (dispatchState st) else none) _
  cases found : SourceOp.value st.registers st.banks k.ids.head? sel with
  | none =>
    rw [found] at result
    exact Link.ThroughMemory.done result
  | some xs =>
    rw [found] at result
    obtain ⟨t, m, u, fuel, p, caller, call, spills, _, ready, active, machine, span, _, hit⟩ := result
    obtain ⟨table, ptr, input⟩ := ready.timelockInput installed call.machine
    have layout := handler.move.move.entry.toLayout
    have image := handler.move.image
    have decoded := decode.run layout image hit active machine span ptr call.op
    rw [Option.bind_some]
    cases amount : PolicyNumber.timelockAmount xs with
    | none =>
      rw [amount] at decoded
      exact ready.policyFinish handler (ok := false)
        (caller.verifyStatus handler.control.effect spills decoded)
    | some n =>
      rw [amount] at decoded
      obtain ⟨_, _, frame, pointer, value, op, next⟩ := decoded
      obtain ⟨_, _, restored, bit, done⟩ :=
        compare.run layout image next frame input pointer value op which
      rw [Option.bind_some]
      exact ready.policyFinish handler
        (caller.verifyStatus handler.control.effect spills (restored.answer layout image done bit))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
