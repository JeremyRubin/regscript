import ExecSliceDecodeCompact
import ExecSliceCanonical

/-! Relate the directly decoded register fields to the ordinary machine's
expanded operands. Register 15 is invalid as a non-program source. -/
namespace RegScript.RV64.SailProof.SliceOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 300000

open ReleaseSliceFields Extensions.Packing

variable {f : Fields} {a b r s n : UInt8} {raw : Bytes}

private theorem bitTag (r : UInt8) (reg : r < 15) :
    let tag := (0x30 + r : UInt8)
    tag.toNat / 16 % 4 = 3 ∧ tag.toNat < 128 ∧
    tag &&& 15 = r ∧ (tag == 143 || tag == 207) = false ∧
    (tag &&& 64 != 0) = false ∧ decide (tag ≥ 128) = false :=
  (show ∀ i : Fin 256, let x := UInt8.ofFin i
    x < 15 → let tag := 0x30 + x
    tag.toNat / 16 % 4 = 3 ∧ tag.toNat < 128 ∧
    tag &&& 15 = x ∧ (tag == 143 || tag == 207) = false ∧
    (tag &&& 64 != 0) = false ∧ decide (tag ≥ 128) = false by decide +kernel) r.toFin reg

private theorem bitFields_eq (reg : r < 15) (small : n.toNat ≤ 56) (s : UInt8) :
    ReleaseSliceFields.decode .short [0x30+r,s,n] =
      some ⟨s.toNat,n.toNat,8,r,false,false,false⟩ := by
  obtain ⟨tag, low, sel, prog, index, unit⟩ := bitTag r reg
  have diff : 2^3 ≠ inferred (0x30+r).toNat n.toNat := by
    rw [inferred, if_neg (Nat.not_le.mpr low)]
    omega
  simp only [ReleaseSliceFields.decode, tag, guard, if_neg (by decide : ¬ (3:Nat) = 0),
    if_pos (Or.inr diff : (3:Nat) = 0 ∨ _)]
  change some (Fields.mk s.toNat n.toNat 8 ((0x30+r) &&& 15)
    ((0x30+r) == 143 || (0x30+r) == 207) ((0x30+r) &&& 64 != 0) (decide (0x30+r ≥ 128))) = _
  rw [sel, prog, index, unit]

private theorem indexTag (r : UInt8) (reg : r < 15) (bytes : Bool) :
    let tag := (if bytes then 0xc0 else 0x40) + r
    tag.toNat / 16 % 4 = 0 ∧ (tag.toNat ≥ 128 ↔ bytes = true) ∧
    tag &&& 15 = r ∧ (tag == 143 || tag == 207) = false ∧
    (tag &&& 64 != 0) = true ∧ decide (tag ≥ 128) = bytes :=
  (show ∀ i : Fin 256, let x := UInt8.ofFin i
    x < 15 → ∀ b : Bool, let tag := (if b then 0xc0 else 0x40) + x
    tag.toNat / 16 % 4 = 0 ∧ (tag.toNat ≥ 128 ↔ b = true) ∧
    tag &&& 15 = x ∧ (tag == 143 || tag == 207) = false ∧
    (tag &&& 64 != 0) = true ∧ decide (tag ≥ 128) = b by decide +kernel) r.toFin reg bytes

private theorem indexFields_eq (reg : r < 15) (positive : 0 < n.toNat) (bytes : Bool) :
    ReleaseSliceFields.decode .short [(if bytes then 0xc0 else 0x40)+r,0,n] =
      some ⟨0,n.toNat,(if bytes then n.toNat else (n.toNat+7)/8),r,false,true,bytes⟩ := by
  let t := (if bytes then 0xc0 else 0x40)+r
  obtain ⟨tag, high, sel, prog, index, unit⟩ := indexTag r reg bytes
  have width : inferred t.toNat n.toNat = if bytes then n.toNat else (n.toNat+7)/8 := by
    unfold inferred t
    simp only [high, Nat.max_eq_right (by omega : 1 ≤ (n.toNat+7)/8)]
  simp only [ReleaseSliceFields.decode, tag, guard]
  change some (Fields.mk 0 n.toNat (inferred t.toNat n.toNat) (t &&& 15)
    (t == 143 || t == 207) (t &&& 64 != 0) (decide (t ≥ 128))) = _
  rw [width]
  unfold t
  rw [sel, prog, index, unit]

private theorem field_eq (a b : UInt8) :
    ((a / 16 % 4) * 16 + b % 16).toNat = field a b := by
  simp only [UInt8.toNat_add, UInt8.toNat_mul, UInt8.toNat_mod, UInt8.toNat_div,
    UInt8.reduceToNat, field]
  omega

private theorem fullAlias (full : ¬ sliceTag a = true)
    (spec : ReleaseSliceFields.decode .short [a,s,n] = some f) :
    invalid .short a f = shortSlice a s n := by
  have noncompact : a.toNat % 16 = 15 → a.toNat < 64 ∨ 128 ≤ a.toNat :=
    (show ∀ i : Fin 256, ¬ sliceTag (UInt8.ofFin i) = true →
      i.val % 16 = 15 → i.val < 64 ∨ 128 ≤ i.val by decide +kernel) a.toFin full
  have fields : f.start = s.toNat ∧ f.length = n.toNat := by
    simp only [ReleaseSliceFields.decode, bind, Option.bind_eq_some_iff] at spec
    obtain ⟨_, _, hit⟩ := spec
    cases hit
    exact ⟨rfl,rfl⟩
  have low : a%16 = 15 ↔ a.toNat%16 = 15 := by
    rw [← UInt8.toNat_inj, UInt8.toNat_mod]; rfl
  unfold invalid shortSlice
  rw [if_neg (by decide : ¬ formCode .short ≠ 48)]
  by_cases sentinel : a.toNat%16 = 15
  · rw [if_pos sentinel, if_pos (low.mpr sentinel), decide_eq_false_iff_not]
    have := noncompact sentinel
    omega
  rw [if_neg sentinel, if_neg (mt low.mp sentinel)]
  apply Bool.eq_iff_iff.mpr
  simp only [bitAlias, indexAlias, fields.1, fields.2, Bool.or_eq_true, Bool.and_eq_true,
    beq_iff_eq, decide_eq_true_eq, UInt8.le_iff_toNat_le, UInt8.lt_iff_toNat_lt,
    ← UInt8.toNat_inj, UInt8.toNat_div, UInt8.reduceToNat]
  omega

inductive Normalized (raw : Bytes) (f : Fields) : Prop where
  | valid (args : Bytes) (packed : slice raw = some args)
      (decoded : ReleaseSliceFields.decode .short args = some f)
      (ok : invalid .short (raw.headD 0) f = false)
  | invalidEncoding (packed : slice raw = none)
      (bad : invalid .short (raw.headD 0) f = true)
  | invalidSource (packed : slice raw = none)
      (source : f.selector = 15) (scalar : f.program = false)

private theorem compactAlias (tag : sliceTag a) (b : UInt8) :
    invalid .short a (compactFields a b) =
      decide (64 ≤ a.toNat ∧ a.toNat < 128 ∧ ¬ (2 ≤ field a b ∧ field a b ≤ 56)) := by
  have low : a.toNat % 16 = 15 :=
    (show ∀ i : Fin 256, sliceTag (UInt8.ofFin i) → i.val % 16 = 15 by decide +kernel) a.toFin tag
  rw [invalid, if_neg (by decide : ¬ formCode .short ≠ 48), if_pos low]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, compactFields]
  repeat' first | omega | split | simp

private theorem normalizedPair (tag : sliceTag a) (b : UInt8) :
    Normalized [a,b] (compactFields a b) := by
  let k := (a/16%4)*16+b%16
  have val : k.toNat = field a b := field_eq a b
  have limit := field_lt a b
  have check : invalid .short ([a,b].headD 0) (compactFields a b) =
      decide (64 ≤ a.toNat ∧ a.toNat < 128 ∧ ¬ (2 ≤ field a b ∧ field a b ≤ 56)) :=
    compactAlias tag b
  by_cases reg : b/16 < 15
  case neg =>
    have sel : b/16 = 15 :=
      (show ∀ i : Fin 256, let x := UInt8.ofFin i; ¬ x/16 < 15 → x/16 = 15
        by decide +kernel) b.toFin reg
    refine .invalidSource ?_ ?_ ?_
    · simp [slice, guard, reg, failure]
    · unfold compactFields; repeat' first | exact sel | split
    unfold compactFields; repeat' first | rfl | split
  by_cases bit : a < 64
  · have small : a.toNat < 64 := bit
    refine .valid [0x30+b/16,k,1] ?_ ?_ ?_
    · simp [slice, guard, reg, bit, k]
    · rw [bitFields_eq reg (by decide : (1:UInt8).toNat ≤ 56), val]
      simp only [compactFields, if_pos small]; rfl
    rw [check, decide_eq_false_iff_not]; omega
  have first : ¬ a.toNat < 64 := bit
  by_cases bits : a < 128
  · have low : a.toNat < 128 := bits
    have range : 2 ≤ k ∧ k ≤ 56 ↔ 2 ≤ field a b ∧ field a b ≤ 56 := by
      simp [UInt8.le_iff_toNat_le, val]
    by_cases fits : 2 ≤ field a b ∧ field a b ≤ 56
    · refine .valid [0x30+b/16,0,k] ?_ ?_ ?_
      · have size : 2 ≤ (a/16%4)*16+b%16 ∧ (a/16%4)*16+b%16 ≤ 56 := range.mpr fits
        simp only [slice, guard, reg, bit, bits, size, ↓reduceIte]; rfl
      · rw [bitFields_eq reg (show k.toNat ≤ 56 from val.symm ▸ fits.2), val]
        simp only [compactFields, if_neg first, if_pos low]; rfl
      rw [check, decide_eq_false_iff_not]; omega
    refine .invalidEncoding ?_ ?_
    · have bad : ¬ (2 ≤ (a/16%4)*16+b%16 ∧ (a/16%4)*16+b%16 ≤ 56) := mt range.mp fits
      simp only [slice, guard, reg, bit, bits, bad, ↓reduceIte]; rfl
    rw [check, decide_eq_true_eq]; omega
  have high : ¬ a.toNat < 128 := bits
  have lo := field_ge a b tag (by omega)
  have enough : 15 ≤ k := by rw [UInt8.le_iff_toNat_le]; change 15 ≤ k.toNat; omega
  have size : (k-15).toNat = field a b - 15 := by
    rw [UInt8.toNat_sub_of_le _ _ enough, val]; rfl
  have pos : 0 < (k-15).toNat := by omega
  refine .valid [(if a < 192 then 0x40 else 0xc0)+b/16,0,k-15] ?_ ?_ ?_
  · simp only [slice, guard, reg, bit, bits, ↓reduceIte]; rfl
  · simp only [compactFields, if_neg first, if_neg high]
    by_cases nibble : a < 192
    · have narrow : a.toNat < 192 := nibble
      rw [if_pos nibble, if_pos narrow]
      have result := indexFields_eq reg pos false
      rw [size, if_neg (by decide : ¬ false = true), show field a b-15+7 = field a b-8 by omega] at result
      exact result
    have wide : ¬ a.toNat < 192 := nibble
    rw [if_neg nibble, if_neg wide]
    have result := indexFields_eq reg pos true
    rw [size] at result
    exact result
  rw [check, decide_eq_false_iff_not]; omega

theorem normalized (spec : decodeWire .short raw = some f) : Normalized raw f := by
  unfold decodeWire at spec
  split at spec
  · rename_i tag
    split at spec <;> try contradiction
    cases spec
    exact normalizedPair tag _
  rename_i full
  rcases raw with _ | ⟨a, _ | ⟨s, _ | ⟨n, _ | ⟨_, _⟩⟩⟩⟩ <;> try contradiction
  have law : invalid .short ([a,s,n].headD 0) f = shortSlice a s n := fullAlias full spec
  cases alias : shortSlice a s n with
  | true =>
    exact .invalidEncoding (by simp [slice, guard, alias, failure]) (law.trans alias)
  | false =>
    exact .valid [a,s,n] (by simp [slice, guard, alias]) spec (law.trans alias)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.SliceOp
