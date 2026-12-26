import Zstd.Paged.Visits

/-! A visitor can return directly to the countdown instruction.
    With no call, the linked execution reaches that same point. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged

open Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 500000


variable {domain : Nat → Prop} {s : Cpu} {w v : Registers} {m : RAM}
  {pc dest k : Nat}

def Resume (domain : Nat → Prop) (s : Cpu) (pc : Nat) (w : Registers) (m : RAM) :=
  (Ready s w (ptr pc) ∧ Covers s m domain) ∨ ∃ fuel, Link.AtPC text domain s fuel pc w m

theorem Resume.then_tail (first : Resume domain s pc w m) (pos : 0 < k)
    (step : runSegment code rv k pc w = .tail (address dest) v) :
    ∃ fuel, Link.AtPC text domain s fuel dest v m := by
  rcases first with ⟨ready,ram⟩ | ⟨_,hit⟩
  · refine ⟨k,?_⟩
    apply verifier_image.segment (dest := address dest) (v := v) (after := m) pos ready ram
    change Link.Reaches domain (runSegment code rv k pc w) _ _
    rw [step]
    exact ⟨trivial,rfl⟩
  exact ⟨_,hit.then_tail verifier_image pos step⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged
