import SourceBorrow
import RegScript.Common

/-! The prologue clears an eight-byte counter. Since the stop operand
  is a byte, each iteration needs to replace only the last live byte. -/
namespace RegScript.RV64.SailProof.HashOp.Rounds

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {p width i : Nat} {a m : RAM}

def Counter (m : RAM) (p width : Nat) :=
  ∀ j, j+1 < width → readLE m 1 (p+j) = 0

private theorem zeroByte {n j : Nat} (zero : readLE m n p = 0) (small : j < n) :
    readLE m 1 (p+j) = 0 := by
  induction n generalizing p j with
  | zero => omega
  | succ n ih =>
    rw [readLE] at zero
    cases j with
    | zero =>
      simp only [Nat.add_zero, readLE]
      omega
    | succ j =>
      rw [show p+j.succ = p+1+j by omega]
      exact ih (by omega) (by omega)

theorem Counter.initial (zero : readLE m 8 p = 0) (bound : width ≤ 8) :
    Counter m p width :=
  fun _ hi => zeroByte zero (by omega)

theorem Counter.keep (counter : Counter m p width)
    (same : ∀ k, p ≤ k → k+1 < p+width → a k = m k) :
    Counter a p width := by
  intro j hi
  exact (read_same _ _ fun k lo endAt => same k (by omega) (by omega)).trans (counter j hi)

def setCounter (m : RAM) (p width i : Nat) :=
  storeLE m 1 (p+(width-1)) i

theorem Counter.set (counter : Counter m p width) :
    Counter (setCounter m p width i) p width :=
  counter.keep (fun k lo hi => store_outside _ _ _ _ _ (by omega))

theorem Counter.bytes (counter : Counter m p width) (small : i < 256)
    (room : p+width < 2^64) (mapped : Mapped domain width p) :
    SourceOp.Borrow domain (setCounter m p width i) p (VM.bigEndian i width) := by
  have len : (VM.bigEndian i width).length = width := by simp [VM.bigEndian]
  refine ⟨by rw [len]; exact room, by rw [len]; exact mapped, ?_⟩
  intro j b found
  obtain ⟨hj, eq⟩ := List.getElem?_eq_some_iff.mp found
  have live : j < width := by omega
  have byte : b = UInt8.ofNat (i >>> (8*(width-1-j))) := by
    rw [← eq]
    simp [VM.bigEndian, List.getElem_reverse, Nat.sub_sub]
  rw [byte]
  by_cases last : j = width-1
  · subst j
    simp only [Nat.sub_self, Nat.mul_zero, Nat.shiftRight_zero]
    exact (read_store _ _ _ _ small).trans (Nat.mod_eq_of_lt small).symm
  have shift : i >>> (8*(width-1-j)) = 0 := by
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.div_eq_of_lt (Nat.lt_of_lt_of_le small
      (show 2^8 ≤ 2^(8*(width-1-j)) from Nat.pow_le_pow_right (by decide) (by omega)))
  rw [shift]
  exact counter.set j (by omega)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.HashOp.Rounds
