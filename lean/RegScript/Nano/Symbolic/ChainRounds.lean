import RegScript.Nano.Symbolic.HashVector
import RegScript.Nano.Values.ReductionStep

namespace RegScript.NanoBase.Symbolic.Frame
open Std.Tactic.BVDecide ShaMessage

def selectBytes (p : BVExpr 1) (a b : Value) : Value :=
  List.zipWith (HeaderFacts.select p) a b

theorem selectBytes_eq (env : BVExpr.Assignment) (p : BVExpr 1) (a b : Value)
    (same : a.length = b.length) :
    readValue env (selectBytes p a b) =
      if CompiledMerkle.flag env p then readValue env a else readValue env b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all [selectBytes, readValue]
  | cons x xs ih =>
    cases b with
    | nil => simp at same
    | cons y ys =>
      have step : byte env (HeaderFacts.select p x y) =
          if CompiledMerkle.flag env p then byte env x else byte env y := by
        simp only [byte, HeaderFacts.select_eq]
        split <;> rfl
      rw [selectBytes, List.zipWith_cons_cons, ← selectBytes]
      change byte env _ :: readValue env _ = _
      rw [step, ih ys (by simpa using same)]
      split <;> rfl

/-- Each public counter has one hash circuit. Earlier rounds pass the
node through unchanged when the start index comes from witness wires. -/
def chainRounds (pre : Value) (width size : Nat) (start : BVExpr 64) :
    Nat → Nat → Value → Value
  | _, 0, v => v
  | i, n+1, v =>
    let digest := hashN size (pre ++ (VM.bigEndian i width).map literal ++ v)
    let skip := ReductionStep.less (.const (BitVec.ofNat 64 i)) start
    chainRounds pre width size start (i+1) n (selectBytes skip v digest)

theorem chainRounds_eq {ctx : VM.Context} (sha : ctx.sha256 = Hash.sha256)
    (env : BVExpr.Assignment) (pre : Value) (width size : Nat) (start : BVExpr 64)
    (i n : Nat) (v : Value) (len : v.length = size) (small : size ≤ 32)
    (bound : i+n ≤ 255) :
    VM.chainRounds ctx (readValue env pre) width size (max i (start.eval env).toNat)
      (i+n - max i (start.eval env).toNat) (readValue env v) =
      some (readValue env (chainRounds pre width size start i n v)) := by
  induction n generalizing i v with
  | zero =>
    rw [show i+0-max i (start.eval env).toNat = 0 by omega]
    rfl
  | succ n ih =>
    let input := pre ++ (VM.bigEndian i width).map literal ++ v
    let digest := hashN size input
    let skip := ReductionStep.less (.const (BitVec.ofNat 64 i)) start
    have dlen : digest.length = size := by
      simp only [digest, hashN, List.length_take, digestExpr_length, Nat.min_eq_left small]
    have out := ih (i+1) (selectBytes skip v digest)
      (by simp [selectBytes, len, dlen]) (by omega)
    have flag : CompiledMerkle.flag env skip = decide (i < (start.eval env).toNat) := by
      rw [ReductionStep.less_eq, BVExpr.eval_const, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [selectBytes_eq env skip v digest (len.trans dlen.symm), flag] at out
    rw [chainRounds]
    by_cases earlier : i < (start.eval env).toNat
    · simp only [earlier, decide_true, ↓reduceIte] at out
      rw [show i+n.succ = i+1+n by omega,
        show max i (start.eval env).toNat = max (i+1) (start.eval env).toNat by omega]
      exact out
    · simp only [earlier, decide_false, Bool.false_eq_true, ↓reduceIte,
        show max (i+1) (start.eval env).toNat = i+1 by omega, Nat.add_sub_cancel_left] at out
      have input_eq : readValue env input =
          readValue env pre ++ VM.bigEndian i width ++ readValue env v := by
        simp only [input, readValue, List.map_append]
        rw [show ((VM.bigEndian i width).map literal).map (byte env) = _ from
          literal_eq env (VM.bigEndian i width)]
      rw [Nat.max_eq_left (by omega), Nat.add_sub_cancel_left, VM.chainRounds,
        ← input_eq, hashN_eq sha]
      exact out

end RegScript.NanoBase.Symbolic.Frame
