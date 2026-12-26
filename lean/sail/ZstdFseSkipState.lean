import Link.Image

/-! A zero frequency is followed by a two-bit skip. If fewer than two
  bits are available, append the next input byte above the cached bit.
  A skip of three requests another field. -/
namespace RegScript.RV64.SailProof.ZstdOp.Fse

noncomputable section

structure SkipInput (domain : Nat → Prop) (w : Registers) : Prop where
  one : w 5 = 1
  three : w 6 = 3
  bound : w 22 ≤ 53
  cached : w 30 ≤ 7
  bits : w 18 < 2^(w 30)
  ptr : w 21 < 2^64
  left : w 9 < 2^64
  input : w 30 < 2 → w 9 ≠ 0 → w 21 ≠ 0 → Mapped domain 1 (w 21) ∧ w 21+1 < 2^64

def skipWord (w : Registers) (m : RAM) :=
  if w 30 < 2 then readLE m 1 (w 21) * 2^(w 30) + w 18 else w 18

def skipExit (w : Registers) (m : RAM) :=
  if w 30 < 2 ∧ (w 9 = 0 ∨ w 21 = 0) then 21
  else if skipWord w m % 4 + w 22 ≥ w 15 then 20
  else if skipWord w m % 4 = 3 then 166 else 163

theorem skipExit_cases (w : Registers) (m : RAM) :
    skipExit w m = 20 ∨ skipExit w m = 21 ∨ skipExit w m = 163 ∨ skipExit w m = 166 := by
  unfold skipExit
  repeat' split
  all_goals simp

structure SkipReady (w t : Registers) : Prop where
  bound : t 22 < t 15
  mono : w 22 ≤ t 22
  cached : t 30 < 8
  bits : t 18 < 2^(t 30)
  endPtr : t 21 + t 9 = w 21 + w 9
  ptr : w 21 ≤ t 21

structure SkipResult (w : Registers) (m : RAM) (t : Registers) : Prop where
  kept : ∀ i, i ≠ 9 → i ≠ 11 → i ≠ 18 → i ≠ 21 → i ≠ 22 → i ≠ 30 → t i = w i
  reject : skipExit w m = 21 → t 11 = 0
  progress : skipExit w m = 166 → w 22 < t 22
  success : (skipExit w m = 163 ∨ skipExit w m = 166) → SkipReady w t
  values : (skipExit w m = 163 ∨ skipExit w m = 166) →
    t 22 = skipWord w m % 4 + w 22 ∧ t 18 = skipWord w m / 4 ∧
    t 30 = (if w 30 < 2 then w 30+8 else w 30) - 2 ∧
    t 21 = (if w 30 < 2 then w 21+1 else w 21)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Fse
