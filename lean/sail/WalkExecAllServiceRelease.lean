import WalkExecAllRelease
import WalkExecAllHashBody
import WalkExecAllPathBody
import VerifierExecHashPathRead
import VerifierExecHashPathNodeCode
import VerifierExecHashPathFeeCode
import VerifierExecHashPathStartCode
import VerifierExecHashPathLoopCode
import VerifierExecHashPathAddress
import VerifierExecHashPathDigest
import VerifierExecHashPathReturn
import WalkExecAllChainBody
import WalkExecAllSighashBody
import VerifierExecSighashFlag
import VerifierExecSighashCache
import VerifierExecHashChainRead
import VerifierExecHashChainFee
import VerifierExecHashChainDispatch
import VerifierExecHashChainReturn
import VerifierExecHashRoundsFrame
import VerifierExecHashRoundsCode
import VerifierExecHashFrame
import VerifierExecHashSelect
import VerifierExecHashHeader
import VerifierExecHashLength
import VerifierExecHashFee
import VerifierExecHashVectorCall
import VerifierExecHashWrite
import WalkExecAllServiceInitial
import WalkExecAllCurve
import WalkExecAllSchnorr
import WalkExecAllTimelock
import VerifierExecPolicyTimelockRead
import VerifierExecPolicyTimelockAmount
import VerifierExecPolicyTimelockCheck
import VerifierExecPolicyCurveRead
import VerifierExecPolicyCurveNamed
import VerifierExecPolicyCurveExplicit
import VerifierExecPolicySchnorrRead
import VerifierExecPolicySchnorrLengths
import VerifierExecPolicySchnorrPrice
import VerifierExecPolicySchnorrCall
import VerifierExecPolicySchnorrReturn

/-! Bind the operations that read the verifier table to the same release image,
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

theorem Setup.serviceSteps {act : Activation}
    (env : Setup domain v caller pc program workspace slots width initial work)
    (resident : width = 520)
    (curve : CurveEffects svc.domain effects) (signature : SchnorrEffects svc.schnorr effects)
    (locks : TimelockEffects svc.context effects) (digest : HashEffects svc.context effects)
    (chain : ChainEffects svc.context effects)
    (sighash : SighashEffects svc.context (act.origin dir) effects)
    (path : PathEffects svc.context effects) :
    ServiceSteps (releaseAt domain v caller pc owner program dir workspace width length initial work act)
      svc lengths storage effects defs := by
  obtain ⟨base,step⟩ := env.handlers (act := act) (owner := owner) (dir := dir) (length := length)
    (lengths := lengths) (storage := storage) resident
  constructor
  · intro installed k pos b args rest st s a z budget calls cursor w t r m family paid before initial ready
    exact base.hash (start := 4734) hash_layout hash_select hash_header
      ⟨segment_count, segment_layout, segment_charge, segment_select, segment_plural, segment_single⟩
      hash_length hash_fee hash_vector_call hash_write step installed digest family paid before initial ready
  · intro installed
    exact base.path
      ⟨hash_layout, hash_path_start, hash_path_address, hash_path_digest, hash_path_loop,
        hash_path_return, hash_vector_call, hash_write⟩ hash_select hash_path_read
      hash_path_node hash_path_fee step installed path
  · intro installed k pos b args rest st s a z budget calls cursor w t r m family paid before initial ready
    exact base.chain (start := 4734) (helper := 8355)
      ⟨hash_layout, hash_chain_dispatch, hash_chain_return, hash_vector_call, hash_write,
        hash_rounds_layout, hash_rounds_code⟩ hash_select hash_chain_read
      ⟨segment_count, segment_layout, segment_charge, segment_select, segment_plural, segment_single⟩
      hash_chain_fee step installed chain family paid before initial ready
  · intro installed
    exact base.sighash sighash_flag_code sighash_cache_code digits_write_code step installed sighash
  · intro installed k pos b args rest family assigned framed st s a z budget calls cursor w paid
    have entered := paid.enterEffect base.control base.ctrl.entry base.space family assigned
    exact base.loadCurve policy_curve_read policy_curve_named policy_curve_explicit take_leaf
      env.input.nonnull env.apart.wire curve assigned framed paid entered
      (paid.before.services installed)
  · intro installed k pos b kind sel rest family assigned which
    exact base.timelock policy_timelock_read policy_timelock_amount policy_timelock_check
      installed locks family assigned which
  intro installed k pos b l r msg rest family st s a z budget calls cursor w paid
  have code : PolicyOp.Schnorr.Code Verifier.code 6361 7620 :=
    ⟨policy_schnorr_lengths, policy_schnorr_price, policy_schnorr_call, policy_schnorr_return,
      policy_unary_code⟩
  exact base.schnorr verifier_replay.packed policy_schnorr_read code policy_put_bool
    (step.value base.control base.ctrl.entry base.space base.arena) signature family paid
    (paid.before.services installed)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
