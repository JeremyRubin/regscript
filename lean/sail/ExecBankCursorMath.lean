import ExecBankCursorCode
import RegScript.ReleaseBatch

/-! Unsigned absolute indices and signed zigzag cursor deltas. -/
namespace RegScript.RV64.SailProof.BankOp.Cursor

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch

variable {selector n prev id pool : Nat}

def target (selector prev n : Nat) : Int :=
  if selector%2 = 1 then nextAge prev n else (n : Int)

def resolved (selector prev n count : Nat) : Option Nat :=
  let x := target selector prev n
  if 0 ≤ x ∧ x.toNat < count then some x.toNat else none

theorem twice (n : Nat) (small : n ≤ 255) :
    rv.leftWord (rv.signed 32 n) 1 = 2*n := by
  simp only [rv, sllw, slli, sx, Nat.shiftLeft_eq, show 1%32 = 1 from rfl]
  split <;> split <;> omega

theorem slot (positive : selector ≠ 0) (small : selector ≤ 510) :
    rv.shift (rv.plus (rv.signed 32 selector) (2^64-1)) 1 = (selector-1)/2 := by
  change srlw (add (sx 32 selector) (2^64-1)) 1 = _
  unfold srlw add sx
  rw [Nat.shiftRight_eq_div_pow, show 2^(1%32) = (2 : Nat) from rfl, if_pos (by omega : selector < 2^(32-1))]
  split <;> omega

theorem unsigned (fits : n < 2^32) :
    rv.right (rv.left (rv.signed 32 n) 32) 32 = n := by
  simp only [rv, sx, slli, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  split <;> omega

theorem rowOffset (small : id < 64) (room : pool+1592 ≤ 2^64) :
    rv.plus pool (rv.minus (rv.right (rv.left id 32) 27) (rv.right (rv.left id 32) 29)) =
      pool+24 * id := by
  have offset : rv.minus (rv.right (rv.left id 32) 27) (rv.right (rv.left id 32) 29) = 24 * id :=
    (show ∀ i : Fin 64, rv.minus (rv.right (rv.left i.val 32) 27)
      (rv.right (rv.left i.val 32) 29) = 24 * i.val by decide +kernel) ⟨id, small⟩
  rw [offset]
  exact Nat.mod_eq_of_lt (by omega)

private theorem sign (n : Nat) (fits : n < 2^64) :
    rv.signedKey n < rv.signedKey 0 ↔ 2^63 ≤ n := by
  have h := signedKey_eq (BitVec.ofNat 64 n)
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits] at h
  rw [show rv.signedKey 0 = 2^63 from rfl]
  split at h <;> omega

private theorem invert (n : Nat) (small : n < 2^64) : rv.xor n (2^64-1) = 2^64-1-n := by
  have eq := congrArg BitVec.toNat (BitVec.xor_allOnes (x := BitVec.ofNatLT n small))
  rw [BitVec.toNat_xor, BitVec.toNat_allOnes, BitVec.toNat_not, BitVec.toNat_ofNatLT] at eq
  exact eq

/-- Shrinking to a logical word removes sign extension before the half
    distance. The low bit shifted through the sign bit chooses its complement. -/
theorem distance (bound : n < 2^32) (fits : prev < 2^32) :
    let high := rv.left (rv.signed 32 n) 63
    let result := rv.plus (rv.xor (rv.shift (rv.signed 32 n) 1) (srai high 63)) prev
    (rv.signedKey result < rv.signedKey 0 ↔ nextAge prev n < 0) ∧
      (0 ≤ nextAge prev n → result = (nextAge prev n).toNat) := by
  intro high result
  have half : rv.shift (rv.signed 32 n) 1 = n/2 := by
    simp only [rv, srlw, sx, Nat.shiftRight_eq_div_pow, show 1%32 = 1 from rfl]
    split <;> split <;> omega
  have mask : high = if n%2 = 0 then 0 else 2^63 := by
    simp only [high, rv, sx, slli, Nat.shiftLeft_eq]
    split <;> split <;> omega
  rw [sign result (Nat.mod_lt _ (by decide : (0 : Nat) < 2^64))]
  dsimp only [result]
  rw [half, mask]
  unfold nextAge delta
  split
  · rw [show srai 0 63 = 0 by decide]
    simp only [rv, Nat.xor_zero, add]
    omega
  rw [show srai (2^63) 63 = 2^64-1 by decide, invert _ (by omega)]
  simp only [rv, add]
  omega

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BankOp.Cursor
