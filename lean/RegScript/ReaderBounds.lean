import RegScript.ReaderPrograms

/-! Natural arithmetic agrees with the reader expressions only within
range. Keep ordinary expressions in the nonnegative signed 32-bit range.
A digit shifted after an explicit uint32_t cast may use all 32 bits. -/
namespace RegScript.RestrictedC

private def Scalar.safe (env : α → Nat) : Scalar α → Prop
  | .var v => env v < 2^31
  | .lit n => n < 2^31
  | .to32 e => e.safe env
  | .bin op a b =>
    let x := a.eval env
    let y := b.eval env
    a.safe env ∧ b.safe env ∧
      match op with
      | .sub => y ≤ x
      | .mul => x * y < 2^31
      | .div => y ≠ 0
      | .band => True
      | .shr => y < 32
      | .shl => y < 32 ∧ x <<< y < (match a with | .to32 _ => 2^32 | _ => 2^31)

private def Test.safe (env : α → Nat) : Test α → Prop
  | .cmp _ a b => a.safe env ∧ b.safe env
  | .both l r => l.safe env ∧ r.safe env

private def SlotProgram.safe (p : SlotProgram) (slots page word : Nat) : Prop :=
  let arg : PageArg → Nat := fun | .page => page | .slots => slots
  let bit := p.bit.eval arg
  p.direct.safe arg ∧
    if p.direct.eval arg then p.early.safe arg else
      p.bit.safe arg ∧ p.offset.safe (fun _ => bit) ∧ p.condition.safe (fun _ => bit) ∧
        p.result.safe (fun | .bit => bit | .word => word)

/-- The page is present even if only its first byte fits. A single
byte and a little-endian pair both give words below 65536. -/
theorem pageSlot_safe {i word : Nat} (present : i * 2048 < 4000000) (small : word < 2^16) :
    pageSlot.safe 64 i word := by
  simp only [SlotProgram.safe, pageSlot, Test.safe, Test.eval, Scalar.safe, Scalar.eval]
  simp only [Comparison.test, decide_eq_true_eq]
  have mask : (i - 64) * 6 &&& 7 ≤ 7 := Nat.and_le_right
  by_cases early : i < 64 <;> simp [early] <;> omega

private def Body.safe (env : Digit → Nat) : Body → Prop
  | .rejectIf t next => t.safe env ∧ (t.eval env = false → next.safe env)
  | .whenTrue t body => t.safe env ∧ (t.eval env = true → body.safe env)
  | .insert e next => e.safe env ∧ e.eval env < 2^32 ∧ next.safe env
  | .accept => True

/-- Every iteration tests its high digit before the shift. OR-ing the
result with a uint32_t keeps the accumulator in range (Nat.or_lt_two_pow). -/
theorem uleb32_safe (i : Nat) (b : Fin 256)
    (round : i ≤ (uleb32.last - uleb32.first) / uleb32.step) :
    let shift := uleb32.first + i * uleb32.step
    shift ≤ uleb32.last ∧ shift + uleb32.step < 2^32 ∧
      uleb32.body.safe (fun | .shift => shift | .byte => b.val) := by
  simp only [uleb32, Body.safe, Test.safe, Scalar.safe, Test.eval, Scalar.eval] at round ⊢
  simp only [Comparison.test, Bool.and_eq_false_iff, decide_eq_false_iff_not]
  have mask : b.val &&& 127 ≤ 127 := Nat.and_le_right
  have fits : i * 7 ≠ 28 ∨ ¬ b.val > 15 → (b.val &&& 127) <<< (i * 7) < 2^32 := by
    intro passed
    rw [Nat.shiftLeft_eq]
    by_cases last : i * 7 = 28
    · have small : b.val &&& 127 ≤ b.val := Nat.and_le_left
      rw [last]
      omega
    · have bound := Nat.mul_le_mul mask (Nat.pow_le_pow_right (by decide : 0 < 2)
        (show i * 7 ≤ 21 by omega))
      omega
  simp [show i * 7 ≤ 28 by omega]
  grind

end RegScript.RestrictedC
