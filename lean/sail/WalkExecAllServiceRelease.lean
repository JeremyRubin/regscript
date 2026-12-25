import WalkExecAllRelease
import WalkExecAllServiceInitial
import WalkExecAllCurve
import WalkExecAllSchnorr
import VerifierExecPolicyCurveRead
import VerifierExecPolicyCurveNamed
import VerifierExecPolicyCurveExplicit
import VerifierExecPolicySchnorrRead
import VerifierExecPolicySchnorrLengths
import VerifierExecPolicySchnorrPrice
import VerifierExecPolicySchnorrCall
import VerifierExecPolicySchnorrReturn

/-! Bind both local service steps to the same release image,
  dispatch tables and writer as the ordinary proof. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl Verifier CSource.Charge

variable {domain : Nat → Prop} {v caller : Registers} {pc owner workspace length slots : Nat}
  {width lengths storage : Nat} {work : Work} {initial : RAM} {program : Bytes}
  {dir : ReleaseControl.Directory} {effects : ReleaseControl.Effects State} {defs : List Routine}
  {svc : Link.Services}

/-- Both instructions recover their inputs from the ordinary boundary.
    The caller supplies only the original service table. -/
structure ServiceSteps (e : Main) (svc : Link.Services) (lengths storage : Nat)
    (effects : ReleaseControl.Effects State) (defs : List Routine) : Prop where
  load : ∀ {k pos b args rest st s a z budget calls cursor w},
    Effect.handles b → ReleaseEffectFields.kind b = some 35 →
    ReleaseEffectFields.frame 35 (args ++ rest) = some (.op args rest) →
    Paid e (invariant e (Cells e lengths storage)) k pos b (args ++ rest)
      st s a z budget calls cursor w →
    InstalledServices e svc →
    ServiceRun svc (e.model (invariant e (Cells e lengths storage)) effects defs) s
      (effects.ordinary k.ids pos b args (dispatchState st))
      (e.live (invariant e (Cells e lengths storage)) k (pos+1+args.length) rest)
  signature : ∀ {k pos} {b l r msg : UInt8} {rest st s a z budget calls cursor w}, b.toNat/16 = 11 →
    Paid e (invariant e (Cells e lengths storage)) k pos b ([36,l,r,msg] ++ rest)
      st s a z budget calls cursor w →
    InstalledServices e svc →
    ServiceRun svc (e.model (invariant e (Cells e lengths storage)) effects defs) s
      (effects.ordinary k.ids pos b [36,l,r,msg] (dispatchState st))
      (e.live (invariant e (Cells e lengths storage)) k (pos+1+4) rest)

theorem Setup.serviceSteps
    (env : Setup domain v caller pc program workspace slots width initial work)
    (resident : width = 520)
    (curve : CurveEffects svc.domain effects) (signature : SchnorrEffects svc.schnorr effects) :
    ServiceSteps (releaseMain domain v caller pc owner program dir workspace width length initial work)
      svc lengths storage effects defs := by
  obtain ⟨base,step⟩ := env.handlers (owner := owner) (dir := dir) (length := length)
    (lengths := lengths) (storage := storage) resident
  constructor
  · intro k pos b args rest st s a z budget calls cursor w family assigned framed paid installed
    have entered := paid.enterEffect base.control base.ctrl.entry base.space family assigned
    exact base.loadCurve policy_curve_read policy_curve_named policy_curve_explicit take_leaf
      env.input.nonnull env.apart.wire curve assigned framed paid entered
      (paid.before.services installed)
  intro k pos b l r msg rest st s a z budget calls cursor w family paid installed
  have code : PolicyOp.Schnorr.Code Verifier.code 6361 7620 :=
    ⟨policy_schnorr_lengths, policy_schnorr_price, policy_schnorr_call, policy_schnorr_return,
      policy_unary_code⟩
  exact base.schnorr verifier_replay.packed policy_schnorr_read code policy_put_bool
    (step.value base.control base.ctrl.entry base.space base.arena) signature family paid
    (paid.before.services installed)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
