import Zstd.Paged.MatchStable
import RegScript.ZstdPages

/-! Relate the mutable halfwords to the most recent assignment of
    each slot. Only slots that have actually been assigned are read. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 500000


variable {domain : Nat → Prop} {o : Output} {m a bytes initial next : RAM}
  {pos n count dist len : Nat}

def Output.Owners (o : Output) (m : RAM) (count : Nat) :=
  ∀ i, i < count →
    Zstd.owner o.slot (o.slot i) count = some (readLE m 2 (o.owner i))

theorem Output.Owners.same (owners : o.Owners m count)
    (keep : ∀ i, o.ptr+24 ≤ i → i < o.ptr+152 → a i = m i) : o.Owners a count := by
  intro i hi
  have := o.slot_lt i
  rw [owners i hi]
  congr 1
  apply read_same
  unfold owner
  exact fun j lo high => (keep j (by omega) (by omega)).symm

theorem Output.Owners.install (owners : o.Owners m ((pos+2047)/2048))
    (h : o.Layout domain) (atPos : o.At m pos) (live : pos < o.size) :
    o.Owners (o.install m pos) (pos/2048+1) := by
  by_cases boundary : pos%2048 = 0
  · rw [show (pos+2047)/2048 = pos/2048 by omega] at owners
    intro i hi
    rw [Zstd.owner]
    by_cases alias : o.slot (pos/2048) = o.slot i
    · rw [if_pos alias,show o.owner i = o.owner (pos/2048) by unfold owner; rw [alias],
        (atPos.install h live).2]
    have prior : i < pos/2048 := by
      have : i ≠ pos/2048 := by intro eq; exact alias (congrArg o.slot eq.symm)
      omega
    rw [if_neg alias,owners i prior]
    congr 1
    apply read_same
    intro j lo high
    have := o.slot_lt i
    unfold owner at lo high
    rw [Output.install,if_pos boundary,owner,store_outside _ _ _ _ _ (by omega),
      store_outside _ _ _ _ _ (by omega)]
  rw [Output.install,if_neg boundary,← show (pos+2047)/2048 = pos/2048+1 by omega]
  exact owners

theorem Output.Owners.available (owners : o.Owners m (pos/2048+1)) (dist : Nat) :
    Zstd.available o.slot pos dist ↔ readLE m 2 (o.owner ((pos-dist)/2048)) = (pos-dist)/2048 := by
  rw [Zstd.available_iff_owner,owners _ (by omega),Option.some.injEq]

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged
