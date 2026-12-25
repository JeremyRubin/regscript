import InputAuthLeafCode
import InputAuthMemory

/-! The declared leaf passes both bitmap tests. The result retains the
  physical byte count, span arguments, callback, workspace and pool. -/
namespace RegScript.RV64.SailProof.Input

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {m a : RAM}
  {w t caller : Registers} {pc base start fuel callback user wire bytes : Nat} {ticks : UInt32}

def controlRegs (w : Registers) := controlMask rv (controlBound rv w)
def declaredRegs (w : Registers) := tagBitmap rv (tagIndex rv (controlRegs w) 0xdb)

theorem Fixed.control (fixed : Fixed base caller w) : Fixed base caller (controlRegs w) := by
  unfold controlRegs controlMask controlBound
  iterate 5 refine Fixed.write ?_ _ _ (by decide)
  exact fixed

theorem Fixed.tag (fixed : Fixed base caller w) (b : Nat) :
    Fixed base caller (tagIndex rv w b) := by
  refine ⟨fixed.sp, ?_⟩
  intro i quiet ne free
  have temp : i ≠ 9 ∧ i ≠ 13 ∧ i ≠ 17 ∧ i ≠ 29 := by
    simp [volatile] at quiet
    simp [slots] at free
    omega
  simp only [tagIndex, put, temp, ↓reduceIte]
  exact fixed.held i quiet ne free

theorem Fixed.bitmap (fixed : Fixed base caller w) : Fixed base caller (tagBitmap rv w) := by
  unfold tagBitmap
  iterate 4 refine Fixed.write ?_ _ _ (by decide)
  exact fixed

theorem AuthLeafCode.control (code : AuthLeafCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+110) w m)
    (bound : w 14 ≤ 4097) (size : w 14 % 32 = 1) :
    Link.AtPC text domain s (fuel+7) (start+117) (controlRegs w) m := by
  have limit := code.bound rv w
  dsimp only at limit
  have small : ¬ controlBound rv w 13 < w 14 := Nat.not_lt.mpr bound
  rw [if_neg small] at limit
  have next := hit.then_tail image (by decide) limit
  have mask := code.mask rv (controlBound rv w)
  dsimp only at mask
  have eq : controlRegs w 13 = controlRegs w 29 :=
    (Nat.and_two_pow_sub_one_eq_mod (w 14) 5).trans size
  unfold controlRegs at eq
  have aligned : ¬ (controlMask rv (controlBound rv w) 13 ≠
      controlMask rv (controlBound rv w) 29) := fun ne => ne eq
  rw [if_neg aligned] at mask
  exact next.then_tail image (by decide) mask

private theorem accepted (code : AuthLeafCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+122) w m)
    (index : w 13 = 0) :
    Link.AtPC text domain s (fuel+5) (start+127) (tagBitmap rv w) m := by
  have bit := code.bitmap rv w
  dsimp only at bit
  have present : tagBitmap rv w 13 ≠ 0 := by
    change (rv.plus 0x10004000 1 >>> (w 13 % 64)) &&& 1 ≠ 0
    rw [index, Nat.and_two_pow_sub_one_eq_mod _ 1, Nat.shiftRight_eq_div_pow]
    decide
  rw [if_neg present] at bit
  exact hit.then_tail image (by decide) bit

theorem AuthLeafCode.readIndex {b : Nat} (code : AuthLeafCode (loadLinked text 0) start)
    (image : Link.Image text) (next : Link.AtPC text domain s fuel (start+117) w m)
    (mapped : Mapped domain 1 (w 6)) (tag : readLE m 1 (w 6) = b) :
    let t := tagIndex rv w b
    Link.AtPC text domain s (fuel+5) (if t 29 < t 13 then start+262 else start+122) t m := by
  dsimp only
  apply next.then_segment image (k := 5) (by decide)
  rw [code.index, show rv.plus (w 6) 0 = w 6 from Nat.mod_eq_of_lt (authWord next 6 (by decide))]
  refine Link.Reaches.load mapped tag ?_
  dsimp only
  by_cases high : tagIndex rv w b 29 < tagIndex rv w b 13
  · rw [if_pos high, if_pos high]
    exact Link.Reaches.tail _ _ _ _
  rw [if_neg high, if_neg high]
  exact Link.Reaches.tail _ _ _ _

private theorem indexZero (w : Registers) : tagIndex rv w 0xdb 13 = 0 := by
  change (0xdb+(2^64-0xdb)) % 2^64 = 0
  decide

theorem AuthLeafCode.run (code : AuthLeafCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+110) w m)
    (fixed : Fixed base caller w) (bound : w 14 ≤ 4097) (size : w 14 % 32 = 1)
    (mapped : Mapped domain 1 (w 6)) (leaf : readLE m 1 (w 6) = 0xdb) :
    Link.AtPC text domain s (fuel+17) (start+127) (declaredRegs w) m ∧
      Fixed base caller (declaredRegs w) ∧ declaredRegs w 9 = 0xdb := by
  have next := code.control image hit bound size
  have zero := indexZero (controlRegs w)
  have tagged := code.readIndex image next mapped leaf
  dsimp only at tagged
  rw [zero, if_neg (Nat.not_lt_zero _)] at tagged
  exact ⟨accepted code image tagged zero, (fixed.control.tag 0xdb).bitmap, rfl⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Input
