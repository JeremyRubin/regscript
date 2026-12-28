import RegScript.Nano.Symbolic.Load
import RegScript.Nano.Symbolic.Arithmetic

namespace RegScript.NanoBase.Symbolic.Frame
open Std.Tactic.BVDecide ShaMessage

def lowByte (x : BVExpr 64) : ByteExpr := .extract 0 8 x

def higher (x : BVExpr 64) : BVExpr 64 := .extract 8 64 x

theorem higher_eq (env : BVExpr.Assignment) (x : BVExpr 64) :
    (value64 env (higher x)).toNat = (value64 env x).toNat / 256 := by
  have h := (x.eval env).isLt
  simp only [higher, value64, UInt64.toNat_ofBitVec, BVExpr.eval_extract,
    BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) h)

def magnitude : Nat → BVExpr 64 → Value → Paths Value
  | 0, _, acc => .done acc
  | n+1, x, acc => .split (below x 1) (.done acc)
      (magnitude n (higher x) (acc ++ [lowByte x]))

theorem magnitude_eq (env : BVExpr.Assignment) (n : Nat) (x : BVExpr 64) (acc : Value)
    (fit : (value64 env x).toNat < 256^n) :
    ((magnitude n x acc).eval env).map (readValue env) =
      some (readValue env acc ++ ReleaseWords.magnitudeLE (value64 env x).toNat) := by
  induction n generalizing x acc with
  | zero =>
    rw [Nat.pow_zero] at fit
    rw [show (value64 env x).toNat = 0 by omega, ReleaseWords.magnitudeLE.eq_def]
    simp [magnitude, Paths.eval]
  | succ n ih =>
    rw [Nat.pow_succ] at fit
    simp only [magnitude, Paths.eval, below_eq _ 1 (by decide)]
    rw [ReleaseWords.magnitudeLE.eq_def]
    split
    · rw [if_pos (by omega), List.append_nil]; rfl
    · rw [if_neg (by omega), ih _ _ (by rw [higher_eq]; exact (Nat.div_lt_iff_lt_mul (by decide)).mpr fit),
        higher_eq]
      simp only [readValue, List.map_append, List.map_cons, List.map_nil, List.append_assoc,
        List.cons_append, List.nil_append]
      rfl

def signedDigits (neg : Bool) : Nat → BVExpr 64 → Value → Paths Value
  | 0, _, _ => .reject
  | n+1, x, acc =>
    let sign := literal (if neg then 128 else 0)
    .split (below x 128) (.done (acc ++ [.bin (lowByte x) .or sign]))
      (.split (below x 256) (.done (acc ++ [lowByte x, sign]))
        (signedDigits neg n (higher x) (acc ++ [lowByte x])))

theorem signedDigits_eq (env : BVExpr.Assignment) (neg : Bool) (n : Nat)
    (x : BVExpr 64) (acc : Value) (fit : (value64 env x).toNat < 256^n) (pos : 0 < n) :
    ((signedDigits neg n x acc).eval env).map (readValue env) =
      some (readValue env acc ++ PolicyNumber.encodeMagnitude (value64 env x).toNat neg) := by
  induction n generalizing x acc with
  | zero => omega
  | succ n ih =>
    rw [Nat.pow_succ] at fit
    simp only [signedDigits, Paths.eval, below_eq _ 128 (by decide), below_eq _ 256 (by decide)]
    rw [PolicyNumber.encodeMagnitude.eq_def]
    dsimp only
    split
    · simp only [Option.map_some, readValue, List.map_append, List.map_cons, List.map_nil]
      cases neg <;> rfl
    split
    · simp only [Option.map_some, readValue, List.map_append, List.map_cons, List.map_nil]
      cases neg <;> rfl
    have hn : 0 < n := by
      apply Nat.pos_of_ne_zero
      intro h
      rw [show n = 0 by omega] at fit
      omega
    rw [ih _ _ (by rw [higher_eq]; exact (Nat.div_lt_iff_lt_mul (by decide)).mpr fit) hn,
      higher_eq]
    simp only [readValue, List.map_append, List.map_cons, List.map_nil, List.append_assoc,
      List.cons_append, List.nil_append]
    rfl

def signedWord (x : BVExpr 64) : Paths Value :=
  .split (.literal (.bin x .eq (.const 0))) (.done [])
    (.split (below x (2^63)) (signedDigits false 8 x [])
      (signedDigits true 8 (minus (.const 0) x) []))

theorem signedWord_eq (env : BVExpr.Assignment) (x : BVExpr 64) :
    ((signedWord x).eval env).map (readValue env) =
      some (VM.CPolicyEncode.encodeBits (value64 env x)) := by
  have zero : (show Predicate from .literal (.bin x .eq (.const 0))).eval env = true ↔
      value64 env x = 0 := by
    change (x.eval env == 0#64) = true ↔ _
    rw [beq_iff_eq, ← UInt64.toBitVec_inj]
    rfl
  have digits (neg : Bool) (w : BVExpr 64) :=
    signedDigits_eq env neg 8 w [] (value64 env w).toNat_lt (by decide)
  have minusZero : value64 env (minus (.const 0) x) = 0 - value64 env x := by
    rw [value64, minus_eq]; rfl
  simp only [signedWord, Paths.eval, zero, below_eq _ (2^63) (by decide),
    VM.CPolicyEncode.encodeBits]
  split
  · rfl
  rw [← VM.CPolicyEncode.chunks_eq]
  have neg : VM.CPolicyEncode.negative (value64 env x) = true ↔
      ¬ (value64 env x).toNat < 2^63 := by
    rw [VM.CPolicyEncode.negative, decide_eq_true_eq, Nat.not_lt]
    exact UInt64.le_iff_toNat_le
  unfold VM.CPolicyEncode.magnitude
  split
  · rename_i h
    rw [Bool.eq_false_iff.mpr (mt neg.mp (fun no => no h))]
    exact digits false x
  · rename_i h
    rw [neg.mpr h, ← minusZero]
    exact digits true _

end RegScript.NanoBase.Symbolic.Frame
