import InputWitness

/-! Run the public pooled prefix and the complete witness loop, including
  selection and validation of a fourth item when present. -/
namespace RegScript.RV64.SailProof.Input

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier Verifier.Pooled

variable {domain : Nat → Prop} {s : Cpu} {m a : RAM} {w t r : Registers}
  {base callback stream len wire bytes c n p k fuel total : Nat}
variable {annex : Option (List UInt8)}
variable {control : List UInt8} {ticks : UInt32} {refs : Pointers}

def physical (len sent n : Nat) (annex : Option (List UInt8)) :=
  1 + itemSize len + itemSize sent + itemSize n + annexCost annex

theorem PooledBounds.witness (h : PooledBounds domain base r)
    (ready : Ready s r (ptr 5)) (ram : Covers s m domain)
    (input : Witness domain base r m refs len bytes control annex ticks)
    (streamFits : 1 + itemSize len ≤ 4000000)
    (decoded : bytes ≤ 4000000) (sent : r 14 ≤ 4000000) :
    let size := physical len (r 14) control.length annex
    if size ≤ 4000000 ∧ annexOK annex = true then
      ∃ w a, FrameWrites base a (initialized m r) ∧
        AtControl domain s base r w (address refs.callback) size refs.wire bytes
          refs.control control.length refs.annex (annex.getD []).length a
    else Rejected domain s r := by
  have before := input.keep h.top (FrameWrites.refl base _)
  have beginLoop := h.enter ready ram (before.prefix streamFits decoded sent)
  dsimp only [physical] at beginLoop ⊢
  split at beginLoop
  · rename_i high
    rw [if_neg (by omega)]
    exact beginLoop
  rename_i fits
  obtain ⟨u, a, same, loop⟩ := beginLoop
  have data := input.keep h.top same
  have done := loop.measure data.third data.extra (Nat.le_of_not_gt fits)
  dsimp only at done
  split at done
  · rename_i valid
    obtain ⟨v, selected⟩ := done
    have := data.arraySafe.stack
    have check := selected.select data.program data.third data.extra (by omega) data.payload
    split at check
    · rename_i tag
      rw [if_pos ⟨valid, tag⟩]
      obtain ⟨w, z, kept, result⟩ := check
      exact ⟨w, z, kept.trans same, result⟩
    rename_i tag
    rw [if_neg (fun eq => tag eq.2)]
    exact check
  rename_i large
  rw [if_neg (fun eq => large eq.1)]
  exact done

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Input
