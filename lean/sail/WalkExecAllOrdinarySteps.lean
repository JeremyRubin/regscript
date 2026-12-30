import WalkExecAllOrdinary
import WalkExecAllControl
import WalkExecEffectMemory

/-! A funded ordinary body resumes immediately after its scanned
  arguments. This interface is independent of the set of handlers. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl CSource.ReleaseFrame

abbrev OrdinaryStep (e : Main) (data : Payload) (effects : ReleaseControl.Effects State)
    (defs : List Routine) (k : Scope) (pos : Nat) (b : UInt8) (args rest : Bytes) :=
  PaidStep e (invariant e data) effects defs k pos b (args ++ rest)
    (effects.ordinary k.ids pos b args) (e.live (invariant e data) k (pos+1+args.length) rest)

abbrev ServiceOrdinaryStep (svc : Link.Services) (e : Main) (data : Payload)
    (effects : ReleaseControl.Effects State)
    (defs : List Routine) (k : Scope) (pos : Nat) (b : UInt8) (args rest : Bytes) :=
  ServicePaidStep svc e (invariant e data) effects defs k pos b (args ++ rest)
    (effects.ordinary k.ids pos b args) (e.live (invariant e data) k (pos+1+args.length) rest)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
