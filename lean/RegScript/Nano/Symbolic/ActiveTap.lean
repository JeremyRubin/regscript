import RegScript.Nano.Symbolic.ActiveBank
import RegScript.Nano.Symbolic.PredicateBit

namespace RegScript.NanoBase.Symbolic.Frame
open Std.Tactic.BVDecide ShaMessage Extensions

variable {env : BVExpr.Assignment} {ctx : VM.Context}

private def lex : Value → Value → Predicate
  | [], [] | _::_, [] => .const false
  | [], _::_ => .const true
  | x::xs, y::ys =>
    .gate .or (.literal (.bin x .ult y)) (both (.literal (.bin x .eq y)) (lex xs ys))

private theorem lex_eq (env : BVExpr.Assignment) (xs ys : Value) :
    (lex xs ys).eval env = true ↔ readValue env xs < readValue env ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [lex, readValue]
  | cons x xs ih =>
    cases ys with
    | nil => simp [lex, readValue]
    | cons y ys =>
      simp [lex, both, Gate.eval, BVPred.eval, ih, readValue, List.cons_lt_cons_iff,
        byte, BitVec.ult]
      rfl

/-- Select the sorted concatenation on wires before hashing, so either
ordering for a witness pair uses the very same compression circuit. -/
private def parent (a b : Value) : Value :=
  let t := (Hash.sha256 "TapBranch".toUTF8.data.toList).map literal
  let pair := selectBytes (predicateBit (lex a b)) (a ++ b) (b ++ a)
  digestExpr (t ++ t ++ pair)

private theorem parent_eq (env : BVExpr.Assignment) (a b : Value) :
    readValue env (parent a b) = TapPath.parent (readValue env a) (readValue env b) := by
  have pair := selectBytes_eq env (predicateBit (lex a b)) (a ++ b) (b ++ a)
    (by simp [Nat.add_comm])
  simp only [predicateBit_eq, lex_eq] at pair
  unfold readValue at pair
  simp only [parent, readValue, digestExpr_eq, List.map_append,
    pair, TapPath.parent, Host.tagged, List.map_map, Function.comp_def, byte, literal]
  split <;> rename_i h <;> simp [h]

private theorem fold_eq (env : BVExpr.Assignment) (hs : List Value) (node : Value) :
    readValue env (hs.foldl parent node) =
      (hs.map (readValue env)).foldl TapPath.parent (readValue env node) := by
  induction hs generalizing node with
  | nil => rfl
  | cons h hs ih => rw [List.map_cons, List.foldl_cons, List.foldl_cons, ih, parent_eq]

/-- All admissible prefix lengths share the same sequence of parent
hashes. The selected length determines both the root and the live suffix. -/
def tapBranch (dst : Register) (node : Value) (id : Nat) (x : BVExpr 64) : Handler :=
  withBank id fun b =>
  let roots := (b.values.take 128).scanl parent node
  indexed x roots.length fun n =>
    ensure (fixed32 b ∧ node.length = 32 ∧ n ≤ 128 ∧ n ≤ b.values.length) <|
    charge (Compute.path 128 n 0) <|
    ensure ((b.values.take n).all fun h => h.length == 32) <|
    counted n (Compute.blocks 128 * n) <|
    replaceBank id {b with values := b.values.drop n} <|
    lastStep (write dst.val (roots[n]?.getD []))

theorem tapBranch_eq (dst : Register) (node : Value) (id : Nat) (x : BVExpr 64) :
    Correct env ctx (tapBranch dst node id x)
      (TapPath.tapBranch dst (readValue env node) id (value64 env x).toNat) := by
  unfold tapBranch TapPath.tapBranch
  refine withBank_eq id fun b => ?_
  let applyCount (n : Nat) : ReleaseMachine.Op Unit := do
    let bank := b.read env
    guard (TapPath.fixed32 bank ∧ (readValue env node).length = 32 ∧
      n ≤ 128 ∧ n ≤ bank.values.length)
    ReleaseMachine.debit (Compute.path 128 n 0)
    let hs := bank.values.take n
    guard (hs.all fun h => h.length == 32)
    ReleaseMachine.hashCount n (Compute.blocks 128 * n)
    ReleaseMachine.setBank id {bank with values := bank.values.drop n}
    ReleaseMachine.write dst.val (hs.foldl TapPath.parent (readValue env node))
  refine indexed_eq x _ (g := applyCount) ?_ ?_
  · intro n size
    simp only [List.length_scanl, List.length_take] at size
    simp only [applyCount, Bank.read, readValue, List.length_map, ← List.map_take, List.all_map,
      Function.comp_def, ← List.map_drop, List.getElem?_scanl, List.length_take,
      if_pos (show n ≤ min 128 b.values.length by omega), List.take_take,
      Nat.min_eq_left (show n ≤ 128 by omega), Option.getD_some]
    refine ensure_eq _ fun _ => charge_eq _ <| ensure_eq _ fun _ =>
      counted_eq n (Compute.blocks 128 * n) <| replaceBank_eq id {b with values := b.values.drop n} ?_
    have step := writeLast_eq (ctx := ctx) (env := env) dst.val
      ((b.values.take n).foldl parent node)
    rw [fold_eq] at step
    exact step
  · intro n large
    simp only [List.length_scanl, List.length_take] at large
    simp only [applyCount, Bank.read, List.length_map, guard,
      show ¬ (n ≤ 128 ∧ n ≤ b.values.length) by omega, and_false, ↓reduceIte]
    rfl

end RegScript.NanoBase.Symbolic.Frame
