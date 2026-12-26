import InputAuthLeaf
import InputDebit

/-! Malformed lengths fail without loading the tag. A mismatched
  leaf tag returns false before the authentication call. -/
namespace RegScript.RV64.SailProof.Input

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {m a : RAM}
  {w t caller : Registers} {pc base start fuel callback user wire bytes : Nat} {ticks : UInt32}

def ControlRejected (text : List Nat) (domain : Nat → Prop) (s : Cpu)
    (base start : Nat) (caller : Registers) (m : RAM) : Prop :=
  ∃ n t, Link.AtPC text domain s n (start+194) t m ∧ Fixed base caller t ∧ t 17 = 0

theorem AuthLeafCode.badLength (code : AuthLeafCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+105) w m)
    (fixed : Fixed base caller w) (fail : ¬ (w 14 ≤ 4097 ∧ w 14 % 32 = 1)) :
    ControlRejected text domain s base start caller m := by
  have limit := code.bound rv w
  dsimp only at limit
  by_cases high : controlBound rv w 13 < w 14
  · rw [if_pos high] at limit
    refine ⟨_, _, hit.then_tail image (by decide) limit, ?_, rfl⟩
    unfold controlBound
    iterate 3 refine Fixed.write ?_ _ _ (by decide)
    exact fixed
  rw [if_neg high] at limit
  have next := hit.then_tail image (by decide) limit
  have mask := code.mask rv (controlBound rv w)
  dsimp only at mask
  have bad : controlRegs w 13 ≠ controlRegs w 30 := by
    intro eq
    exact fail ⟨Nat.le_of_not_gt high, (Nat.and_two_pow_sub_one_eq_mod (w 14) 5).symm.trans eq⟩
  unfold controlRegs at bad
  rw [if_pos bad] at mask
  exact ⟨_, _, next.then_tail image (by decide) mask, fixed.control, rfl⟩

theorem AuthLeafCode.badTag {deque helper : Nat} (code : AuthLeafCode (loadLinked text 0) start)
    (debit : DebitCode (loadLinked text 0) start deque helper)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+105) w m)
    (fixed : Fixed base caller w) (bound : w 14 ≤ 4097) (size : w 14 % 32 = 1)
    (mapped : Mapped domain 1 (w 5)) (bad : readLE m 1 (w 5) ≠ 0xdb) :
    ControlRejected text domain s base start caller m := by
  have next := code.control image hit bound size
  have tagged := code.readTag image next mapped (b := readLE m 1 (w 5)) rfl
  rw [if_pos bad] at tagged
  exact ⟨_, _, tagged.then_tail image (by decide) (debit.reject rv _),
    (fixed.control.tag _).write 17 _ rfl, rfl⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Input
