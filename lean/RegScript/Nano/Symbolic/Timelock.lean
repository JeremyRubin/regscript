import RegScript.Nano.Symbolic.Unpack

namespace RegScript.NanoBase.Symbolic.Frame
open Std.Tactic.BVDecide ShaMessage VM.CTimelock

def amount (v : Value) : Paths (BVExpr 64) :=
  if v.length ≤ 5 then do
    let x ← unpack 0 v
    .split (below x (2^63)) (.done x) .reject
  else .reject

theorem amount_eq (env : BVExpr.Assignment) (v : Value) :
    ((amount v).eval env).map (value64 env) = amountBits (readValue env v) := by
  simp only [amount, amountBits, guard, show (readValue env v).length = v.length from
    List.length_map _]
  split
  · have view (x : BVExpr 64) : (below x (2^63)).eval env = true ↔
        VM.CPolicyEncode.negative (value64 env x) = false := by
      rw [below_eq _ _ (by decide), VM.CPolicyEncode.negative, decide_eq_false_iff_not,
        ge_iff_le, UInt64.le_iff_toNat_le, Nat.not_le]
      rfl
    rw [Paths.eval_bind]
    have same := unpack_eq env 0 v
    simp only [ReleaseWords.unpack, guard] at same
    cases d : VM.CPolicyWord.decodeBits (readValue env v) with
    | none =>
      rw [d] at same
      cases u : (unpack 0 v).eval env <;> rw [u] at same
      · rfl
      · contradiction
    | some w =>
      rw [d] at same
      simp only [bind, pure, Option.bind_some] at same ⊢
      by_cases canon : readValue env v = VM.CPolicyEncode.encodeBits w
      · rw [if_pos canon] at same
        cases u : (unpack 0 v).eval env <;> rw [u] at same
        · contradiction
        · simp only [Option.map_some, Option.some.injEq, Option.bind_some] at same
          simp only [Option.bind_some, Paths.eval, view, same, canon, beq_self_eq_true,
            Bool.and_true, Bool.not_eq_true']
          split <;> simp only [Option.map_some, same, Option.map_none] <;> rfl
      · rw [if_neg canon] at same
        have ne : (VM.CPolicyEncode.encodeBits w == readValue env v) = false := by
          simp [Ne.symm canon]
        simp only [ne, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        cases u : (unpack 0 v).eval env <;> rw [u] at same
        · rfl
        · contradiction
  · rfl


def timeTest (ctx : VM.Context) (mode : Mode) (x : BVExpr 64) : Predicate :=
  let l := ctx.lockTime.toNat
  let s := ctx.sequence.toNat
  match mode with
  | .height => both (.const (s != 0xffffffff && l < 500000000)) (below x (l+1))
  | .time => both (.const (s != 0xffffffff))
      (both (.not (below x 500000000)) (below x (l+1)))
  | .blocks | .intervals =>
    both (.const ((ctx.version % (2^32)).toNat ≥ 2 && s < 2^31 &&
      s.testBit 22 == (mode.op == 0x1d))) (below x (s%65536+1))

def checkTime (ctx : VM.Context) (mode : Mode) (v : Value) : Paths Unit := do
  let x ← amount v
  .split (timeTest ctx mode x) (.done ()) .reject

theorem checkTime_eq (ctx : VM.Context) (mode : Mode) (v : Value) (env : BVExpr.Assignment) :
    (checkTime ctx mode v).eval env = VM.timelock ctx mode.op (readValue env v) := by
  rw [checkTime, Paths.eval_bind, VM.timelock, VM.CTimelock.amount_eq, ← amount_eq]
  cases (amount v).eval env with
  | none => rfl
  | some x =>
    have l := ctx.lockTime.toNat_lt
    have s := ctx.sequence.toNat_lt
    have le (n : Nat) (fit : n+1 < 2^64) : (below x (n+1)).eval env = true ↔
        (value64 env x).toNat ≤ n := by rw [below_eq _ _ fit, Nat.lt_succ_iff]
    have conj (p q : Predicate) : (both p q).eval env = (p.eval env && q.eval env) := rfl
    have const (b : Bool) : (show Predicate from .const b).eval env = b := rfl
    have high : (show Predicate from .not (below x 500000000)).eval env = true ↔
        500000000 ≤ (value64 env x).toNat := by
      change (!(below x 500000000).eval env) = true ↔ _
      rw [Bool.not_eq_true', ← Bool.not_eq_true, below_eq _ _ (by decide), Nat.not_lt]
    cases mode <;>
      simp only [Option.map_some, bind, Option.bind_some, timeTest, Mode.op, Paths.eval,
        conj, const, high, Bool.and_eq_true, decide_eq_true_eq,
        guard, le ctx.lockTime.toNat (by omega), le (ctx.sequence.toNat%65536) (by omega)]
    all_goals repeat' first | rfl | split | grind

def timelock (ctx : VM.Context) (os : List Nat) (mode : Mode) : Handler :=
  operand os fun v => result (checkTime ctx mode v) fun _ => lastStep Paths.done

theorem timelock_eq (env : BVExpr.Assignment) (host : ReleaseMachine.Host)
    (os : List Nat) (mode : Mode) (dst : Nat) :
    Correct env host.context (timelock host.context os mode)
      (ReleaseMachine.runArm false host os mode.op dst .timelock) := by
  have step (v : Value) :
      Correct env host.context (result (checkTime host.context mode v) fun _ => lastStep Paths.done)
        (liftM (VM.timelock host.context mode.op (readValue env v))) := by
    have ok : ((checkTime host.context mode v).eval env).map id =
        VM.timelock host.context mode.op (readValue env v) := by
      simp only [Option.map_id, checkTime_eq, id_eq]
    have done : Correct env host.context (lastStep Paths.done) (pure ()) :=
      lastStep_eq fun _ _ _ h => .some h
    have rel := result_eq (g := fun u => pure u) _ _ ok (fun _ => done)
    rw [bind_pure] at rel
    exact rel
  have base := operand_eq os (g := fun bs => liftM (VM.timelock host.context mode.op bs)) step
  cases mode <;> exact base

end RegScript.NanoBase.Symbolic.Frame
