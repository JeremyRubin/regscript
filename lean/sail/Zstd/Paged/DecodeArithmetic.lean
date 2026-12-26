import Zstd.Paged.DecodeLoop

/-! The compiler tests the packed 24-bit header directly. The unsigned
    interval includes all eight flag combinations of sizes 1 to 16384. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged.Decode

open Verifier
open WordEncoding (Byte)

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {data x n : Nat} {a : RAM}

theorem rawHeader (a : RAM) (data : Nat) :
    readLE a 3 data = (a data).toNat + 256*((a (data+1)).toNat + 256*(a (data+2)).toNat) := by
  simp only [readLE, Nat.mul_zero, Nat.add_zero]

private theorem extractKind (b : Nat) : rv.right (rv.left b 61) 62 = kind b := by
  change (slli b 61 >>> 62) = _
  rw [slli, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, kind]
  omega

theorem kindField (a : RAM) (data : Nat) :
    rv.right (rv.left (a data).toNat 61) 62 = kind (readLE a 3 data) := by
  rw [extractKind, rawHeader, kind, kind]
  omega

theorem lastField (a : RAM) (data : Nat) :
    (a data).toNat%2 = readLE a 3 data%2 := by
  rw [rawHeader]
  omega

theorem packed (a : RAM) (data : Nat) :
    rv.join (rv.join (rv.left (a (data+1)).toNat 8) (rv.left (a (data+2)).toNat 16))
      (a data).toNat = readLE a 3 data := by
  let lo := (a data).toNat
  let mid := (a (data+1)).toNat
  let hi := (a (data+2)).toNat
  have low : lo < 256 := UInt8.toNat_lt _
  have middle : mid < 256 := UInt8.toNat_lt _
  have top : hi < 256 := UInt8.toNat_lt _
  change (slli mid 8 ||| slli hi 16) ||| lo = _
  have m : slli mid 8 = mid <<< 8 := Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega)
  have h : slli hi 16 = hi <<< 16 := Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega)
  rw [rawHeader,m,h,Nat.or_comm (mid <<< 8),Nat.or_assoc,
    ← Nat.shiftLeft_add_eq_or_of_lt (show lo < 2^8 from low),
    ← Nat.shiftLeft_add_eq_or_of_lt (by rw [Nat.shiftLeft_eq]; omega : mid <<< 8 + lo < 2^16)]
  rw [Nat.shiftLeft_eq,Nat.shiftLeft_eq]
  unfold lo mid hi
  omega

theorem sizeGate (fits : x < 256^3) :
    rv.plus x (2^64-131080) < 2^64-131072 ↔ ¬(0 < size x ∧ size x ≤ 16384) := by
  change (x+(2^64-131080))%2^64 < _ ↔ _
  unfold size
  omega

theorem wordDiff {n pos : Nat} (small : n ≤ 4000000) (bound : pos ≤ n) :
    rv.subWord (rv.signed 32 n) (rv.signed 32 pos) = n-pos := by
  change subw (sx 32 n) (sx 32 pos) = _
  rw [sx, if_pos (by omega), sx, if_pos (by omega), subw, sx, if_pos (by omega)]
  omega

theorem wordDec {delta : Nat} (pos : 0 < n) (small : n ≤ 4000000)
    (neg : delta = 2^64-1) : rv.addWord n delta = n-1 := by
  change addw n delta = _
  unfold addw sx
  split <;> omega

theorem lowBit (n : Nat) : rv.mask n 1 = n%2 := by
  exact Nat.and_two_pow_sub_one_eq_mod n 1

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Decode
