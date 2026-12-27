import InputReserveFrameCode
import InputReserveReader

/-! Recover the original call registers after reservation, including
  all saved state carried across header parsing. -/
namespace RegScript.RV64.SailProof.Input

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

namespace Reservation

variable {domain : Nat → Prop} {s : Cpu} {m a z : RAM} {w t r u : Registers}
  {pc fuel f src len total cost : Nat} {bs : List UInt8} {v : Option Nat}

private theorem inside : ∀ x ∈ savedRegs, x.2+8 ≤ 160 := by decide
private theorem lower : ∀ x ∈ savedRegs, 56 ≤ x.2 := by decide

structure Active (r w : Registers) (f : Nat) : Prop where
  sp : w 2 = f
  fixed : ∀ i, volatile i = false → i ≠ 2 → i ∉ savedRegs.map Prod.fst → w i = r i

theorem Active.set {d x : Nat} (h : Active r w f)
    (free : d ∈ savedRegs.map Prod.fst ∨ volatile d = true) : Active r (put w d x) f := by
  have ne : 2 ≠ d := by
    intro eq
    subst d
    exact (by decide : ¬ (2 ∈ savedRegs.map Prod.fst ∨ volatile 2 = true)) free
  refine ⟨(if_neg ne).trans h.sp, ?_⟩
  intro i quiet other apart
  rw [put, if_neg (show i ≠ d by rintro rfl; simp [apart,quiet] at free)]
  exact h.fixed i quiet other apart

theorem Active.keep (h : Active r w f) (held : Held w t) : Active r t f := by
  refine ⟨(held 2 (by decide) (by decide) rfl).trans h.sp, ?_⟩
  intro i quiet other apart
  have ne : i ≠ 1 ∧ i ≠ 27 := by simp [savedRegs] at apart; omega
  exact (held i ne.1 ne.2 quiet).trans (h.fixed i quiet other apart)

def Outside (f : Nat) (m a : RAM) := ∀ i, i < f ∨ f+160 ≤ i → a i = m i

structure Frame (domain : Nat → Prop) (r : Registers) (f : Nat) (m a : RAM) : Prop where
  stack : f+160 = r 2
  room : r 2 < 2^64
  mapped : Mapped domain 160 f
  same : Outside f m a
  words : ∀ x ∈ savedRegs, readLE a 8 (f+x.2) = r x.1

theorem Frame.keep (h : Frame domain r f m a) (ch : Changes f a z) : Frame domain r f m z := by
  refine {h with same := fun i apart => (ch i (by omega)).trans (h.same i apart), words := ?_}
  intro x mem
  have := lower x mem
  exact (read_same _ _ fun i lo _ => ch i (by omega)).trans (h.words x mem)

theorem Frame.store {ptr x : Nat} (h : Frame domain r f m a) (above : f+160 ≤ ptr) :
    Frame domain r f (storeLE m 4 ptr x) (storeLE a 4 ptr x) := by
  refine {h with same := ?_, words := ?_}
  · intro i away
    simp only [storeLE, h.same i away]
  intro y mem
  have := inside y mem
  exact (read_disjoint _ _ _ _ _ _ (by omega)).trans (h.words y mem)

theorem Frame.openCall
    (hit : Link.AtPC text domain s fuel 48 r m)
    (top : f+160 = r 2) (mapped : Mapped domain 160 f) (fits : ∀ i, r i < 2^64) :
    ∃ a, Frame domain r f m a ∧ Link.AtPC text domain s (fuel+14) (48+14) (put r 2 f) a := by
  have := fits 2
  refine ⟨applyStores (Spill.saves r f savedRegs) m, ⟨top, fits 2, mapped, ?_,
    Link.saved_words fits inside (by decide)⟩, ?_⟩
  · intro i outside
    apply Spill.untouched_byte
    intro x mem
    have := inside x mem
    omega
  apply hit.then_segment verifier_image (k := 14) (by decide)
  have c : FrameCode (loadLinked text 0) := frame_code
  have sp : rv.plus (r 2) (2^64-160) = f := by
    change (r 2 + (2^64-160)) % 2^64 = f
    omega
  rw [c.push, sp]
  exact Link.Reaches.save (by omega) inside (Link.Reaches.tail _ _ _ _)

theorem Frame.exit
    (h : Frame domain r f m a) (live : Active r w f)
    (hit : Link.AtPC text domain s fuel (48+27) w a)
    (link : r 1 = address pc) :
    ∃ u, Preserved r u ∧ u 10 = w 10 ∧ Link.AtPC text domain s (fuel+15) pc u a := by
  apply frame_code.pop.run verifier_image hit (by rw [live.sp, h.stack]) h.room link
    (by decide) (by decide) (by decide) live.fixed
  intro x mem
  have := inside x mem
  rw [live.sp]
  exact ⟨this, fun i lo hi => h.mapped i (by omega) (by omega), h.words x mem⟩

end Reservation

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Input
