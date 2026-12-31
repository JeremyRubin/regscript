import VerifierFetch
import Zstd.Paged.RouteVerifier

/-! Away from a page boundary the linked code can use the current
    pointer directly. Its zero distance is rejected by the same
    decrement and unsigned comparison as in resident mode. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged.Route

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 700000


open Verifier

variable {domain : Nat → Prop} {o : Output} {m a z : RAM} {s : Cpu}
  {w t u r v : Registers} {fuel pos dist len pc : Nat}


def Local (pos lit len dist : Nat) :=
  pos%2048 ≠ 0 ∧ pos%2048+lit+len ≤ 2048 ∧ dist ≤ pos%2048+lit

instance (pos lit len dist : Nat) : Decidable (Local pos lit len dist) := by
  unfold Local
  infer_instance

def Selected (domain : Nat → Prop) (s : Cpu) (w : Registers) (m : RAM) (pos : Nat) :=
  ∃ k t, (∀ i, i ∉ [10,11,12,13] → t i = w i) ∧
    if Local pos (w 22) (w 21) (w 23) then
      t 10 = pos%2048 ∧ t 11 = pos%2048+w 22 ∧ t 12 = 152 ∧
      Link.AtPC text domain s k (if w 23 = 0 then ZstdPC.block+502 else ZstdPC.block+1214) t m
    else Link.AtPC text domain s k (ZstdPC.block+1195) t m

private theorem decrement (x delta : Nat) (small : x < 2^31) (neg : delta = 2^64-1) :
    rv.addWord x delta = (if x = 0 then 2^64-1 else x-1) := by
  change addw x delta = _
  unfold addw sx
  split <;> split <;> omega

private theorem checking (op : Alu) (u : Registers) :
    runSegment code op 2 (ZstdPC.block+1212) u =
      let diff := op.addWord (u 23) (2^64-1)
      if diff ≥ u 11 then .tail (address (ZstdPC.block+502)) (put u 13 diff)
      else .tail (address (ZstdPC.block+1214)) (put u 13 diff) := by
  rw [zstd_paged_route.check]
  rfl

theorem current (hit : Link.AtPC text domain s fuel (ZstdPC.block+1193) t m)
    (same : ∀ i, i ∉ [10,11,12,13] → t i = w i)
    (x : t 10 = pos%2048) (y : t 11 = pos%2048+w 22)
    (here : Local pos (w 22) (w 21) (w 23)) :
    Selected domain s w m pos := by
  have r := hit.then_tail verifier_image (by decide) (zstd_paged_route.current rv t)
  let u := put t 12 (rv.plus 0 152)
  have distance : u 23 = w 23 := same 23 (by decide)
  have available : u 11 = pos%2048+w 22 := y
  have check := checking rv u
  dsimp only at check
  have := here.2
  rw [distance,available,decrement _ _ (by omega) rfl] at check
  refine ⟨fuel+4,put u 13 (if w 23 = 0 then 2^64-1 else w 23-1),?_,?_⟩
  · intro i free
    refine Eq.trans ?_ (same i free)
    simp at free
    simp only [put,u,free,↓reduceIte]
  rw [if_pos here]
  refine ⟨x,y,rfl,?_⟩
  by_cases zero : w 23 = 0
  · rw [if_pos zero,if_pos (by omega)] at check
    rw [if_pos zero,if_pos zero]
    exact r.then_tail verifier_image (by decide) check
  rw [if_neg zero,if_neg (by omega)] at check
  rw [if_neg zero,if_neg zero]
  exact r.then_tail verifier_image (by decide) check


end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Route
