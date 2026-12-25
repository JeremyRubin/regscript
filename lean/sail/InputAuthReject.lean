import InputAuthLeaf
import InputDebit

/-! Malformed lengths fail without loading the tag. For every tag other
  than the declared leaf, even a successful bitmap test leads to failure
  when the caller supplies a pool pointer. -/
namespace RegScript.RV64.SailProof.Input

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {m a : RAM}
  {w t caller : Registers} {pc base start fuel callback user wire bytes : Nat} {ticks : UInt32}

def ControlRejected (text : List Nat) (domain : Nat → Prop) (s : Cpu)
    (base start : Nat) (caller : Registers) (m : RAM) : Prop :=
  ∃ n t, Link.AtPC text domain s n (start+262) t m ∧ Fixed base caller t ∧ t 17 = 0

theorem AuthLeafCode.badLength (code : AuthLeafCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+110) w m)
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
  have bad : controlRegs w 13 ≠ controlRegs w 29 := by
    intro eq
    exact fail ⟨Nat.le_of_not_gt high, (Nat.and_two_pow_sub_one_eq_mod (w 14) 5).symm.trans eq⟩
  unfold controlRegs at bad
  rw [if_pos bad] at mask
  exact ⟨_, _, next.then_tail image (by decide) mask, fixed.control, rfl⟩

theorem AuthLeafCode.badTag {deque helper : Nat} (code : AuthLeafCode (loadLinked text 0) start)
    (auth : AuthCode (loadLinked text 0) start)
    (debit : DebitCode (loadLinked text 0) start deque helper)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+110) w m)
    (fixed : Fixed base caller w) (bound : w 14 ≤ 4097) (size : w 14 % 32 = 1)
    (mapped : Mapped domain 1 (w 6)) (bad : readLE m 1 (w 6) ≠ 0xdb) (pool : w 15 ≠ 0) :
    ControlRejected text domain s base start caller m := by
  have next := code.control image hit bound size
  let t := tagIndex rv (controlRegs w) (readLE m 1 (w 6))
  have tagged : Link.AtPC text domain s (fuel+12)
      (if t 29 < t 13 then start+262 else start+122) t m := by
    exact code.readIndex image next mapped rfl
  have live : Fixed base caller t := fixed.control.tag _
  by_cases high : t 29 < t 13
  · rw [if_pos high] at tagged
    exact ⟨_, _, tagged, live, rfl⟩
  rw [if_neg high] at tagged
  have bit := code.bitmap rv t
  dsimp only at bit
  by_cases missing : tagBitmap rv t 13 = 0
  · rw [if_pos missing] at bit
    exact ⟨_, _, tagged.then_tail image (by decide) bit, live.bitmap, rfl⟩
  rw [if_neg missing] at bit
  have bitmap := tagged.then_tail image (by decide) bit
  let u := tagBitmap rv t
  have funded := auth.pooled rv u
  rw [if_neg (show u 15 ≠ 0 from pool)] at funded
  have check := bitmap.then_tail image (by decide) funded
  have branch := auth.declared rv u
  dsimp only at branch
  rw [if_pos (show u 9 ≠ leafRegs rv u 13 from bad)] at branch
  have rejected := check.then_tail image (by decide) branch
  refine ⟨_, _, rejected.then_tail image (by decide) (debit.reject rv _), ?_, rfl⟩
  exact (live.bitmap.write 13 _ (by decide)).write 17 _ (by decide)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Input
