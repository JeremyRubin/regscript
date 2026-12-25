import ExecPolicyScriptDecodeMath
import RegScript.PolicyNumberMinimal

/-! Connect the five-byte inline decoder to the canonical Script number
  and the nonnegative amount accepted by the interpreter. -/
namespace RegScript.RV64.SailProof.PolicyOp.Timelock

noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

open ScriptDecode

variable {domain : Nat → Prop} {s : Cpu} {v w : Registers} {m : RAM} {text : List Nat}
  {policy pc fuel p table i acc n : Nat} {kind b top : UInt8} {xs : Bytes} {neg : Bool}


def signedAmount (neg : Bool) (n : Nat) : Option Nat :=
  if neg = true ∧ n ≠ 0 then none else some n

private theorem magnitudeNat (xs : Bytes) (top : UInt8) :
    xs.reverse.foldl (fun n b => n * 256 + b.toNat) (top.toNat%128) = magnitude xs top := by
  induction xs with
  | nil => simp [magnitude]
  | cons b xs ih =>
    rw [List.reverse_cons, List.foldl_append, ih, magnitude]
    simp [Nat.mul_comm, Nat.add_comm]

theorem amountLast (xs : Bytes) (top : UInt8) (size : xs.length ≤ 4) :
    PolicyNumber.timelockAmount (xs ++ [top]) =
      if PolicyNumber.minimal (xs ++ [top]) then
        signedAmount (decide (128 ≤ top.toNat)) (magnitude xs top)
      else none := by
  have width : (xs ++ [top]).length ≤ 5 := by simp; omega
  simp only [PolicyNumber.timelockAmount, guard, width, ↓reduceIte, Bool.and_eq_true,
    decide_eq_true_eq, beq_iff_eq, ← PolicyNumber.minimal_iff, bind, Option.bind, pure]
  have decode : PolicyNumber.decode (xs ++ [top]) =
      if 128 ≤ top.toNat then -(magnitude xs top : Int) else (magnitude xs top : Int) := by
    simp only [PolicyNumber.decode, List.reverse_append, List.reverse_singleton,
      List.cons_append, List.nil_append, magnitudeNat]
    rfl
  rw [decode]
  by_cases minimal : PolicyNumber.minimal (xs ++ [top]) = true
  · by_cases high : 128 ≤ top.toNat
    · by_cases zero : magnitude xs top = 0
      · simp [high, minimal, signedAmount, zero]
      simp [high, minimal, signedAmount, zero, failure]
    simp [high, minimal, signedAmount]
  simp [minimal, failure]

theorem amountSigned (n : Nat) (size : n < 2^64) :
    rv.signedKey n < rv.signedKey 0 ↔ 2^63 ≤ n := by
  have h := signedKey_eq (BitVec.ofNat 64 n)
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt size] at h
  rw [show rv.signedKey 0 = 2^63 from rfl]
  split at h <;> omega

theorem amountSignByte (top : UInt8) :
    rv.ltU (rv.signedKey (srai (rv.left top.toNat 56) 56)) (rv.signedKey 0) =
      (decide (128 ≤ top.toNat)).toNat :=
  (show ∀ d : Fin 256, rv.ltU (rv.signedKey (srai (rv.left d.val 56) 56)) (rv.signedKey 0) =
    (decide (128 ≤ d.val)).toNat by decide +kernel) top.toFin

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Timelock
