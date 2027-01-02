import WalkExecAllAluModel
import WalkExecUnaryCode

/-! The unary table and selector escape decode to the same logical
policy fields as the wire interpreter. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl CSource.Charge

variable {b tag : UInt8} {tail : Bytes}

def unaryArgs (op sel fmt : UInt8) : Bytes :=
  if op = 45 ∨ op = 46 then [op,sel,fmt] else [op,sel]

def UnaryEffects (effects : ReleaseControl.Effects State) :=
  ∀ (ords : List Nat) (pos : Nat) (b tag : UInt8) (tail : Bytes) (st : State),
    b.toNat / 16 = 13 → 80 ≤ tag.toNat → Unary.Width tag tail →
    effects.ordinary ords pos b (tag::tail) st =
      if tag%16 = 15 ∧ tail.headD 0 < 15 then none
      else effects.ordinary ords pos (policyHeader b)
        (unaryArgs (Unary.kind tag) (Unary.selector tag tail) (Unary.format tag)) st

theorem unaryCases (high : 80 ≤ tag.toNat) :
    let op := Unary.kind tag
    op = 10 ∨ op = 11 ∨ op = 40 ∨ op = 41 ∨ op = 44 ∨ op = 45 ∨ op = 46 :=
  (show ∀ i : Fin 256, 80 ≤ i.val → let op := Unary.kind (UInt8.ofFin i)
    op = 10 ∨ op = 11 ∨ op = 40 ∨ op = 41 ∨ op = 44 ∨ op = 45 ∨ op = 46
    by decide +kernel) tag.toFin high

private theorem unaryFields (family : b.toNat / 16 = 13) (high : 80 ≤ tag.toNat)
    (width : Unary.Width tag tail) :
    Extensions.Packing.operands b (tag::tail) =
      if tag%16 = 15 ∧ tail.headD 0 < 15 then none
      else some (policyHeader b,
        unaryArgs (Unary.kind tag) (Unary.selector tag tail) (Unary.format tag)) := by
  have short : b ≠ 0x54 := by rintro rfl; contradiction
  simp only [Extensions.Packing.operands, short, family, ↓reduceIte]
  have rows : tag/16 = 5 ∨ tag/16 = 6 ∨ tag/16 = 7 ∨ tag/16 = 8 ∨ tag/16 = 9 ∨
      tag/16 = 10 ∨ tag/16 = 11 ∨ tag/16 = 12 ∨ tag/16 = 13 ∨ tag/16 = 14 ∨ tag/16 = 15 :=
    (show ∀ i : Fin 256, 80 ≤ i.val → let r := UInt8.ofFin i / 16
      r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 ∨ r = 12 ∨ r = 13 ∨
      r = 14 ∨ r = 15 by decide +kernel) tag.toFin high
  have low : tag%16 = 15 ∨ tag%16 < 15 :=
    (show ∀ i : Fin 256, let x := UInt8.ofFin i % 16
      x = 15 ∨ x < 15 by decide +kernel) tag.toFin
  have other : ¬ tag/16 < 3 ∧ tag/16 ≠ 3 :=
    (show ∀ i : Fin 256, 80 ≤ i.val → let x := UInt8.ofFin i / 16
      ¬ x < 3 ∧ x ≠ 3 by decide +kernel) tag.toFin high
  have header : 0xb0+b%16 = policyHeader b :=
    (show ∀ i : Fin 256, let x := UInt8.ofFin i
      0xb0+x%16 = policyHeader x by decide +kernel) b.toFin
  -- Expose just the first branch of the private decoder.
  conv => lhs; whnf
  simp only [show UInt8.decLt (tag/16) 3 = .isFalse other.1 from Subsingleton.elim _ _,
    header, other.2, ↓reduceIte]
  rcases low with escaped | small
  · unfold Unary.Width at width
    rw [if_pos escaped] at width
    obtain ⟨sel,rfl⟩ := List.length_eq_one_iff.mp width
    by_cases bad : sel < 15
    · have invalid : ¬ sel ≥ 15 := by
        simp only [ge_iff_le, UInt8.lt_iff_toNat_lt, UInt8.le_iff_toNat_le] at bad ⊢
        omega
      simp [escaped, guard, bad, invalid]
    have valid : sel ≥ 15 := by
      simp only [ge_iff_le, UInt8.lt_iff_toNat_lt, UInt8.le_iff_toNat_le] at bad ⊢
      omega
    simp [escaped, guard, valid, bad, Unary.selector]
    rcases rows with h|h|h|h|h|h|h|h|h|h|h <;>
      simp only [Unary.kind, Unary.format, h] <;> rfl
  have direct : tag%16 ≠ 15 := by intro h; rw [h] at small; contradiction
  simp [direct, small, Unary.selector]
  rcases rows with h|h|h|h|h|h|h|h|h|h|h <;>
    simp only [Unary.kind, Unary.format, h] <;> rfl


theorem UnaryEffects.release (ctx : Extensions.TxGet.Context) (host : ReleaseMachine.Host)
    (dir : ReleaseControl.Directory) : UnaryEffects ((Extensions.services ctx host).located dir) := by
  intro ords pos b tag tail st family high width
  have plain : Extensions.opcode b (tag::tail) = none := by
    have empty : Extensions.opcode b [] = none :=
      (show ∀ i : Fin 256, let h := UInt8.ofFin i
        h.toNat / 16 = 13 → Extensions.opcode h [] = none by decide +kernel) b.toFin family
    have clear : ¬(0x38 ≤ tag ∧ tag ≤ 0x3e) ∧ tag / 16 ≠ 4 :=
      (show ∀ i : Fin 256, 80 ≤ i.val → let t := UInt8.ofFin i
        ¬(0x38 ≤ t ∧ t ≤ 0x3e) ∧ t / 16 ≠ 4 by decide +kernel) tag.toFin high
    simpa [Extensions.opcode, family, clear.1, clear.2] using empty
  have any {op : UInt8} (ordinary : op ≠ 36 ∧ op ≠ 50) (xs : Bytes) :
      Extensions.opcode (policyHeader b) (op::xs) = none ∧
      Extensions.Packing.operands (policyHeader b) (op::xs) = some (policyHeader b, op::xs) := by
    have fam := (policyHeader_fields b).1
    have other : policyHeader b ≠ 0x54 := by intro h; rw [h] at fam; contradiction
    have empty : Extensions.opcode (policyHeader b) [] = none :=
      (show ∀ i : Fin 256, let h := UInt8.ofFin i
        h.toNat / 16 = 11 → Extensions.opcode h [] = none by decide +kernel)
        (policyHeader b).toFin fam
    constructor
    · simpa [Extensions.opcode, fam, ordinary.2] using empty
    simp [Extensions.Packing.operands, fam, other, ordinary.1]
  have ordinary : Unary.kind tag ≠ 36 ∧ Unary.kind tag ≠ 50 := by
    rcases unaryCases high with h|h|h|h|h|h|h <;> rw [h] <;> decide
  simp only [ReleaseControl.Effects.located, Extensions.services, plain,
    unaryFields family high width, unaryArgs]
  split
  · rfl
  split <;> simp only [(any ordinary _).1, (any ordinary _).2] <;> rfl

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
