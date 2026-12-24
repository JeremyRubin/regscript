import InputWitnessCode
import InputAuthMemory
import InputDebitLayout

/-! Recover the delayed verify_input stack saves. The prefix may
  change temporary registers, but every spill comes from the caller. -/
namespace RegScript.RV64.SailProof.Input

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {m a : RAM}
  {w t caller : Registers} {base start pc fuel wire bytes len ptr n : Nat}

def spillRAM (m : RAM) (base : Nat) (w : Registers) :=
  applyStores (Spill.saves w base slots) m

private theorem spillBounds : ∀ x ∈ slots, x.2+8 ≤ 496 := by decide

theorem spillRAM.keep : FrameWrites base (spillRAM m base w) m := by
  intro k away
  apply Spill.untouched_byte
  intro x mem
  have := spillBounds x mem
  omega

private theorem pushed.sp (top : base+496 = caller 2) (kept : Preserved caller w)
    (room : caller 2 < 2^64) : pushed rv w 2 = base := by
  have reg (op : Alu) : pushed op w 2 = op.plus (w 2) (2^64-496) := rfl
  simp only [reg, rv, add, kept 2 rfl]
  rw [show caller 2 + (2^64-496) = base+2^64 by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt (by omega)]

private theorem spillRAM.words (kept : Preserved caller w) (bounds : ∀ i, w i < 2^64) :
    ∀ x ∈ slots, readLE (spillRAM m base w) 8 (base+x.2) = caller x.1 := by
  intro x mem
  have quiet : ∀ y ∈ slots, volatile y.1 = false := by decide
  exact (Link.saved_words bounds spillBounds (by decide) x mem).trans (kept _ (quiet x mem))

theorem CountCode.push (code : CountCode (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+50) w m)
    (kept : Preserved caller w) (fits : ∀ i, caller i < 2^64)
    (link : caller 1 = address pc) (stack : Mapped domain 496 base)
    (top : base+496 = caller 2) :
    Link.AtPC text domain s (fuel+8) (start+58) (pushed rv w) (spillRAM m base w) ∧
      Stack domain base caller pc (spillRAM m base w) ∧ Fixed base caller (pushed rv w) := by
  have := fits 2
  have sp := pushed.sp top kept (fits 2)
  have bounds (i : Nat) : w i < 2^64 := by
    by_cases reg : 0 < i ∧ i < 32
    · exact authWord hit i reg
    rw [kept i (by simp [volatile]; omega)]
    exact fits i
  refine ⟨?_, ⟨top, fits 2, link, stack, ?_⟩, ⟨sp, ?_⟩⟩
  · apply hit.then_segment image (by decide)
    rw [code.save]
    dsimp only
    rw [sp]
    exact Link.Reaches.save (size := 496) (by omega) spillBounds (Link.Reaches.tail _ _ _ _)
  · exact spillRAM.words kept bounds
  intro i quiet ne _
  rw [pushed, put, if_neg ne]
  exact kept _ quiet

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Input
