import InputAuthLeafCode
import InputAuthMemory

/-! The declared leaf passes the tag check. The result retains the
  physical byte count, span arguments, callback, workspace and pool. -/
namespace RegScript.RV64.SailProof.Input

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {m a : RAM}
  {w t caller : Registers} {pc base start fuel callback user wire bytes : Nat} {ticks : UInt32}

def controlRegs (w : Registers) := controlMask rv (controlBound rv w)
def declaredRegs (w : Registers) := tagRegs rv (controlRegs w) 0xdb

theorem Fixed.control (fixed : Fixed base caller w) : Fixed base caller (controlRegs w) := by
  unfold controlRegs controlMask controlBound
  iterate 5 refine Fixed.write ?_ _ _ (by decide)
  exact fixed

theorem Fixed.tag (fixed : Fixed base caller w) (b : Nat) :
    Fixed base caller (tagRegs rv w b) := by
  exact (fixed.write 13 b rfl).write 17 _ rfl

theorem AuthLeafCode.control (code : AuthLeafCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+105) w m)
    (bound : w 14 ≤ 4097) (size : w 14 % 32 = 1) :
    Link.AtPC text domain s (fuel+7) (start+112) (controlRegs w) m := by
  have limit := code.bound rv w
  dsimp only at limit
  have small : ¬ controlBound rv w 13 < w 14 := Nat.not_lt.mpr bound
  rw [if_neg small] at limit
  have next := hit.then_tail image (by decide) limit
  have mask := code.mask rv (controlBound rv w)
  dsimp only at mask
  have eq : controlRegs w 13 = controlRegs w 30 :=
    (Nat.and_two_pow_sub_one_eq_mod (w 14) 5).trans size
  unfold controlRegs at eq
  have aligned : ¬ (controlMask rv (controlBound rv w) 13 ≠
      controlMask rv (controlBound rv w) 30) := fun ne => ne eq
  rw [if_neg aligned] at mask
  exact next.then_tail image (by decide) mask

theorem AuthLeafCode.readTag (code : AuthLeafCode (loadLinked text 0) start)
    (image : Link.Image text) (next : Link.AtPC text domain s fuel (start+112) w m)
    (mapped : Mapped domain 1 (w 5)) {b : Nat} (tag : readLE m 1 (w 5) = b) :
    Link.AtPC text domain s (fuel+3) (if b ≠ 0xdb then start+193 else start+115)
      (tagRegs rv w b) m := by
  apply next.then_segment image (by decide)
  rw [code.tag, show rv.plus (w 5) 0 = w 5 from Nat.mod_eq_of_lt (authWord next 5 (by decide))]
  refine Link.Reaches.load mapped tag ?_
  dsimp only
  rw [show tagRegs rv w b 17 = 0xdb from rfl]
  split <;> exact Link.Reaches.tail _ _ _ _

theorem AuthLeafCode.run (code : AuthLeafCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+105) w m)
    (fixed : Fixed base caller w) (bound : w 14 ≤ 4097) (size : w 14 % 32 = 1)
    (mapped : Mapped domain 1 (w 5)) (leaf : readLE m 1 (w 5) = 0xdb) :
    Link.AtPC text domain s (fuel+10) (start+115) (declaredRegs w) m ∧
      Fixed base caller (declaredRegs w) := by
  have next := code.control image hit bound size
  have tagged := code.readTag image next mapped leaf
  rw [if_neg (by decide)] at tagged
  exact ⟨tagged, fixed.control.tag 0xdb⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Input
