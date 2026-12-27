import InputWitnessEntry
import InputLoopRun
import InputLoopRejectRun

/-! The two legal witness shapes run the sizing loop once or twice.
  Even the last CompactSize byte can push the total past the cap. -/
namespace RegScript.RV64.SailProof.Input

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier Verifier.Pooled

variable {domain : Nat → Prop} {s : Cpu} {m a : RAM} {w t r : Registers}
  {base callback stream len wire bytes c n p k fuel total : Nat}
variable {annex : Option (List UInt8)}

def annexCost (annex : Option (List UInt8)) := annex.elim 0 (fun a => itemSize a.length)

def AnnexItem (domain : Nat → Prop) (m : RAM) (r : Registers) (p : Nat)
    (annex : Option (List UInt8)) :=
  match annex with
  | none => r 13 = 3 ∧ p = 0
  | some data => r 13 = 4 ∧ WitnessItem domain m (r 12+48) p data.length

theorem AnnexItem.count (item : AnnexItem domain m r p annex) : r 13 = 3 ∨ r 13 = 4 := by
  cases annex
  · exact .inl item.1
  exact .inr item.1

structure AtSelection (domain : Nat → Prop) (s : Cpu) (base : Nat) (r w : Registers)
    (callback total : Nat) (m : RAM) : Prop where
  hit : ∃ fuel, Link.AtPC text domain s fuel (inputBase+85) w m
  frame : PooledStack domain base r m
  fixed : Fixed base (args r) w
  live : WitnessArgs (args r) w callback
  sum : w 29 = total

theorem AtLoop.measure (h : AtLoop domain s base r w callback total m)
    (control : WitnessItem domain m (r 12+32) c n)
    (extra : AnnexItem domain m r p annex) (small : total ≤ 4000000) :
    let size := total + itemSize n + annexCost annex
    if size ≤ 4000000 then ∃ t, AtSelection domain s base r t callback size m
    else Rejected domain s r := by
  obtain ⟨_, pos⟩ := h.hit
  have items : w 12 = r 12 := h.live.items
  have count : w 13 = r 13 := h.live.count
  have slot : WitnessItem domain m (w 12+32) c n := by rw [items]; exact control
  have sum := h.sum
  dsimp only
  by_cases ok : total + itemSize n ≤ 4000000
  · cases annex with
    | none =>
      have len : w 13 = 3 := count.trans extra.1
      have cost : annexCost none = 0 := rfl
      rw [cost, Nat.add_zero, if_pos ok]
      obtain ⟨k, t, next, held, args, size⟩ := input_loop.three verifier_image pos h.fixed
        h.high h.cap len slot (by omega)
      rw [sum] at size
      exact ⟨t, ⟨k, next⟩, h.frame, held, h.live.keep args, size⟩
    | some data =>
      have len : w 13 = 4 := count.trans extra.1
      have last : WitnessItem domain m (w 12+48) p data.length := by rw [items]; exact extra.2
      rw [show annexCost (some data) = itemSize data.length from rfl]
      split
      · rename_i enough
        obtain ⟨k, t, next, held, args, size⟩ := input_loop.four verifier_image pos h.fixed
          h.high h.cap len slot last (by omega)
        rw [sum] at size
        exact ⟨t, ⟨k, next⟩, h.frame, held, h.live.keep args, size⟩
      rename_i exceeds
      have bad : BadItem domain m (w 12+48) (w 29 + itemSize n) data.length :=
        ⟨last.mapped, last.room, last.length, .inr (.inr (by omega))⟩
      obtain ⟨_, _, out, held⟩ := input_loop.rejectAnnex verifier_image pos h.fixed
        h.high h.cap len slot (by omega) bad
      exact h.frame.reject out held
  rw [if_neg (by omega)]
  have bad : BadItem domain m (w 12+32) (w 29) n :=
    ⟨slot.mapped, slot.room, slot.length, .inr (.inr (by omega))⟩
  obtain ⟨_, _, out, held⟩ := input_loop.rejectControl verifier_image pos h.fixed h.high h.cap
    (by rw [count]; exact extra.count) (by omega) bad
  exact h.frame.reject out held

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Input
