import WalkExecAllShaBody
import WalkExecAllRelease
import VerifierExtended
import VerifierExecExtension
import VerifierExecSegmentStream
import VerifierExecStreamChargeCode
import VerifierExecStreamSourceCode
import VerifierExecStreamDigestCode
import VerifierExecStreamFinishCode
import VerifierExecShaResumeCode
import VerifierExecShaUpdateCode

/-! Bind the stream body to the release image, including both linked SHA helpers. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

open BatchId Verifier

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl CSource.Charge
variable {k : Scope} {st : State} {s : Cpu} {w t u : Registers}
  {a m : RAM} {lengths storage slots pos cursor pc : Nat}
  {b : UInt8} {work : Work} {calls : UInt32} {args rest : Bytes}
  {defs : List Routine}
open ExtensionOp ExtensionOp.Stream Extensions.StreamingSha
variable {v : Registers}
variable {domain : Nat → Prop}
variable {svc : Link.Services}

variable {caller : Registers} {owner workspace length : Nat}
  {program : Bytes} {dir : ReleaseControl.Directory} {act : Activation}
  {host : ReleaseMachine.Host}

theorem Setup.streamBody
    (env : Setup domain v caller pc program workspace slots 520 m work)
    (below : 0x1cbb0 ≤ v 2-execStackDepth)
    (good : svc.context.sha256 = Hash.sha256) :
    StreamBody svc
      (releaseAt domain v caller pc owner program dir workspace 520 length m work act)
      lengths storage host defs extensionPC := by
  obtain ⟨base, write⟩ := env.handlers (act := act) (owner := owner) (dir := dir)
    (length := length) (lengths := lengths) (storage := storage) rfl
  have linked : StreamCode code extensionPC 2548 3595 3998 8892 8688 3320 :=
    ⟨extension_layout, extended_stream, stream_source_code, SegmentOp.stream_code,
      stream_charge_code, stream_digest_code, stream_finish_code, sha_resume_code, sha_update_code,
      by decide +kernel⟩
  intro k pos b args rest st s a m work calls cursor w t u family fields installed entry
  exact base.stream (host := host) (defs := defs) linked write rfl below env.external
    good family fields installed entry

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
