import ExecPolicyScriptEncodeCode

/-! The first three bit operations compute unsigned magnitude,
  including the most negative signed 64-bit value. -/
namespace RegScript.RV64.SailProof.PolicyOp.ScriptEncode

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open VM.CPolicyEncode

private theorem top : (0x8000000000000000 : UInt64).toNat = 2^63 := rfl

theorem sign (x : UInt64) :
    rv.signedKey x.toNat < rv.signedKey 0 ↔ negative x = true := by
  have h := signedKey_eq x.toBitVec
  rw [BitVec.toInt_eq_toNat_cond] at h
  have := x.toNat_lt
  change (rv.signedKey x.toNat : Int) =
    (if 2*x.toNat < 2^64 then (x.toNat : Int) else (x.toNat : Int) - 2^64) + 2^63 at h
  rw [show rv.signedKey 0 = 2^63 from rfl]
  simp only [negative, ge_iff_le, decide_eq_true_eq, UInt64.le_iff_toNat_le, top]
  split at h <;> omega

theorem signedByte (d : Nat) (small : d < 256) :
    rv.signedKey (rv.signed 8 d) < rv.signedKey 0 ↔ ¬d < 128 :=
  (show ∀ i : Fin 256, rv.signedKey (rv.signed 8 i.val) < rv.signedKey 0 ↔ ¬i.val < 128
    by decide +kernel) ⟨d, small⟩

theorem signValue (x : UInt64) :
    rv.byte (rv.left (rv.right x.toNat 63) 7) = (signByte (negative x)).toNat := by
  have := x.toNat_lt
  simp only [signByte, negative, ge_iff_le, decide_eq_true_eq, UInt64.le_iff_toNat_le, top]
  change rv.byte (rv.left (x.toNat >>> 63) 7) = _
  rw [Nat.shiftRight_eq_div_pow]
  split
  · rw [show x.toNat / 2^63 = 1 by omega]
    rfl
  rw [show x.toNat / 2^63 = 0 by omega]
  rfl

theorem magnitudeValue (x : UInt64) :
    rv.minus (rv.xor x.toNat (srai x.toNat 63)) (srai x.toNat 63) = (magnitude x).toNat := by
  have bound := x.toNat_lt
  have mask : srai x.toNat 63 = if negative x then 2^64-1 else 0 := by
    simp only [srai, BitVec.toNat_sshiftRight, BitVec.msb_eq_decide, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt bound, Nat.shiftRight_eq_div_pow, negative, ge_iff_le, decide_eq_true_eq,
      UInt64.le_iff_toNat_le, top]
    split <;> omega
  rw [mask, magnitude]
  split
  · have flipped : rv.xor x.toNat (2^64-1) = 2^64-1-x.toNat := by
      have h := BitVec.toNat_not (x := x.toBitVec)
      rw [BitVec.not_def, BitVec.toNat_xor, BitVec.toNat_allOnes, Nat.xor_comm] at h
      exact h
    rw [flipped, UInt64.toNat_sub, UInt64.toNat_zero]
    simp only [rv, sub]
    omega
  simp only [rv, sub, Nat.xor_zero]
  omega

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.ScriptEncode
