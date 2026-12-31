import ExecSegmentDescriptors
import ExecJoinRead

/-! JOIN reads a length for every span. Only nonempty spans need a
  source outside the writable frame and the meter. -/
namespace RegScript.RV64.SailProof.ExtensionOp.Join

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {valid : Nat → Nat → Prop} {v : Registers}
  {m : RAM} {i : Nat} {xs : List Bytes}

private theorem itemsFromDescriptors
    (table : SegmentOp.Descriptors domain m (base v+1240+16 * i) xs valid)
    (safe : ∀ p len, valid p len → len ≠ 0 →
      (p+len ≤ base v ∨ v 2 ≤ p) ∧ SourceOp.MeterClear (v 10) p len) :
    Items domain v m i xs := by
  induction xs generalizing i with
  | nil => exact True.intro
  | cons x xs ih =>
    obtain ⟨p, ptr, size, borrowed, bound, ok⟩ := table 0 x rfl
    simp only [Nat.mul_zero, Nat.add_zero] at ptr size
    refine ⟨bound, ?_, fun ne => ⟨p, ptr, borrowed, safe p _ ok ne⟩, ih ?_⟩
    · rw [show base v+1248+16 * i = base v+1240+16 * i+8 by omega]
      exact size
    rw [show base v+1240+16*(i+1) = base v+1240+16 * i+16 by omega]
    exact table.tail

theorem Parts.ofDescriptors
    (table : SegmentOp.Descriptors domain m (base v+1240) xs valid)
    (count : readLE m 8 (base v+3288) = xs.length) (bound : xs.length ≤ 64)
    (safe : ∀ p len, valid p len → len ≠ 0 →
      (p+len ≤ base v ∨ v 2 ≤ p) ∧ SourceOp.MeterClear (v 10) p len) :
    Parts domain v m xs :=
  ⟨bound, count, itemsFromDescriptors (v := v) (i := 0) table safe⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ExtensionOp.Join
