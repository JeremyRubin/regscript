import VerifierFetch
import Zstd.Paged.EntryVisit
import Zstd.Paged.EntryPlan
import Zstd.Paged.EntryVerifier
import Zstd.Paged.EntryPlanVerifier

/-! The public P2 wrappers either return false or enter the common
    decoder at word ZstdPC.decode. Its return value and all of its RAM changes
    survive the wrapper epilogue. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged

open Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {domain : Nat → Prop} {s : Cpu} {m a z : RAM} {v w t : Registers}
  {mode : Mode} {pc fuel : Nat}

theorem zstdPagedEntry (entry : Ready s v (ptr mode.start)) (ram : Covers s m domain)
    (link : v 1 = address pc) (h : Entry domain mode v)
    (space : mode = .plan → mode.Admit v → Table domain v) :
    Link.ThroughFills text domain (EntryResult text domain mode v m pc) s := by
  cases mode with
  | visit => exact zstd_visit.invoke verifier_image h entry ram link
  | plan => exact zstd_plan.invoke verifier_image h entry ram link (space rfl)

theorem Call.finish (call : Call domain mode v m w a) (h : Entry domain mode v)
    (link : v 1 = address pc) (hit : Link.AtPC text domain s fuel mode.ret t z)
    (hold : Preserved w t) (live : ∀ i, w 13+184 ≤ i → i < v 2 → z i = a i) :
    Returned text domain v pc (t 10) z s := by
  refine call.restore h ?_ verifier_image link hit hold live
  cases mode with
  | visit => exact zstd_visit.pop
  | plan => exact zstd_plan.pop

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged
