import RegScript.Nano.Symbolic.Compact
import RegScript.ReleasePolicy

namespace RegScript.NanoBase.Symbolic.Frame
open Std.Tactic.BVDecide

/-- Each public length fixes the number of output wires and the next stream cursor. -/
def lengths (x : BVExpr 64) (k : Nat → Paths State) : Nat → Paths State
  | 0 => .reject
  | n+1 => .split (.literal (.bin x .eq (.const (BitVec.ofNat 64 n)))) (k n) (lengths x k n)

theorem lengths_eq (env : BVExpr.Assignment) (x : BVExpr 64) (k : Nat → Paths State)
    (n : Nat) (fit : n ≤ 2^64) :
    (lengths x k n).eval env =
      if (value64 env x).toNat < n then (k (value64 env x).toNat).eval env else none := by
  induction n with
  | zero => simp [lengths, Paths.eval]
  | succ n ih =>
    have test : (show Predicate from .literal (.bin x .eq (.const (BitVec.ofNat 64 n)))).eval env =
        true ↔ (value64 env x).toNat = n := by
      change (x.eval env == BitVec.ofNat 64 n) = true ↔ _
      rw [beq_iff_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      rfl
    simp only [lengths, Paths.eval, test, ih (by omega)]
    split
    · rename_i h; rw [h, if_pos (by omega)]
    · split <;> split <;> first | rfl | omega

def literalBody (dst n : Nat) : Handler :=
  charge (VM.units n) (stream n fun v => lastStep (write dst v))

def streamLiteral (dst : Nat) : Handler :=
  compactStream fun x args s =>
    lengths x (fun n => literalBody dst n args s) (min 520 s.stream.length + 1)

private theorem literalLengths (env : BVExpr.Assignment) (dst : Nat) (x : BVExpr 64)
    (args : List UInt8) (s : State) :
    (lengths x (fun n => literalBody dst n args s) (min 520 s.stream.length + 1)).eval env =
      if (value64 env x).toNat ≤ 520 then
        (literalBody dst (value64 env x).toNat args s).eval env else none := by
  rw [lengths_eq env _ _ _ (by omega)]
  split
  · rw [if_pos (by omega)]
  · split
    · have short : ¬ (value64 env x).toNat ≤ s.stream.length := by omega
      simp only [literalBody, charge, debit, Paths.eval_bind]
      cases (s.remaining.charge (VM.units (value64 env x).toNat)).eval env <;>
        simp [stream, short, Paths.eval, pure]
    · rfl

theorem streamLiteral_eq (env : BVExpr.Assignment) (host : ReleaseMachine.Host)
    (os : List Nat) (op : UInt8) (dst : Nat) (notInline : op ≠ 0) :
    Correct env host.context (streamLiteral dst)
      (ReleaseMachine.runArm false host os op dst .literal) := by
  simp only [streamLiteral, ReleaseMachine.runArm, Bool.false_eq_true, ↓reduceIte,
    beq_iff_eq, notInline, CSource.ReleaseEffects.choose_eq, ReleaseMachine.effects]
  apply compactStream_eq
  intro x args s t h
  rw [literalLengths]
  by_cases valid : (value64 env x).toNat ≤ 520
  · rw [if_pos valid]
    simp only [guard, valid, ↓reduceIte, pure_bind]
    exact (charge_eq _ (stream_eq _ (fun v => writeLast_eq dst v))) args s t h
  · rw [if_neg valid]
    simp only [guard, valid, ↓reduceIte]
    exact .none

end RegScript.NanoBase.Symbolic.Frame
