import RegScript.Nano.Symbolic.State
import RegScript.Nano.Values.ReductionStep

namespace RegScript.NanoBase.Symbolic.Select
open Std.Tactic.BVDecide ShaMessage ReleaseControl

-- OR the condition bytes before testing for zero. Every changed wire
-- shares this one bit, including changes to the condition register.
private def combine : Value → ByteExpr
  | [] => .const 0
  | x::xs => .bin x .or (combine xs)

def bit (v : Value) : BVExpr 1 := ReductionStep.less (.const 0) (combine v)

theorem bit_eq (env : BVExpr.Assignment) (v : Value) :
    CompiledMerkle.flag env (bit v) = (nonzero v).eval env := by
  rw [bit, ReductionStep.less_eq]
  induction v with
  | nil => rfl
  | cons x xs ih =>
    simp only [combine, BVExpr.eval_bin, BVBinOp.eval_or, nonzero, BVLogicalExpr.eval_gate,
      Gate.eval, BVLogicalExpr.eval_not, BVLogicalExpr.eval_literal, BVPred.eval,
      BVExpr.eval_const] at *
    rw [← ih]
    apply Bool.eq_iff_iff.mpr
    simp [Nat.pos_iff_ne_zero]
    rw [show (x.eval env).toNat = 0 ↔ x.eval env = 0#8 from by rw [← BitVec.toNat_inj]; rfl]

private def mux (p : BVExpr 1) (a b : ByteExpr) : ByteExpr :=
  if a = b then a else HeaderFacts.select p a b

def value (p : BVExpr 1) (a b : Value) := List.zipWith (mux p) a b

theorem value_eq (env : BVExpr.Assignment) (p : BVExpr 1) (a b : Value)
    (same : a.length = b.length) :
    readValue env (value p a b) =
      if CompiledMerkle.flag env p then readValue env a else readValue env b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all [value, readValue]
  | cons x xs ih =>
    cases b with
    | nil => simp at same
    | cons y ys =>
      rw [value, List.zipWith_cons_cons, ← value]
      change byte env _ :: readValue env _ = _
      rw [ih ys (by simpa using same)]
      simp only [readValue, List.map_cons, byte, mux]
      split
      · subst y; split <;> rfl
      · rw [HeaderFacts.select_eq]; split <;> rfl

deriving instance DecidableEq for Bank

-- The bank directory stays public. Only cells with identical positions
-- and widths can share a continuation without a symbolic address.
private def layout (b : Bank) := (b.shape, b.values.map List.length)

private def mergeBank (p : BVExpr 1) (a b : Bank) : Bank :=
  if a = b then a else
    ⟨a.shape, a.values.zipWith (fun x y => if x = y then x else value p x y) b.values⟩

private theorem zip_read {α β γ : Type} (layout : α → β) (read : α → γ)
    (combine : α → α → α) (c : Bool)
    (ok : ∀ a b, layout a = layout b → read (combine a b) = if c then read a else read b)
    (xs ys : List α) (same : xs.map layout = ys.map layout) :
    (xs.zipWith combine ys).map read = if c then xs.map read else ys.map read := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at same
    | cons y ys =>
      simp only [List.map_cons, List.cons.injEq] at same
      rw [List.zipWith_cons_cons, List.map_cons, ok x y same.1, ih ys same.2]
      split <;> rfl

private theorem bank_eq (env : BVExpr.Assignment) (p : BVExpr 1)
    (a b : Bank) (same : layout a = layout b) :
    (mergeBank p a b).read env =
      if CompiledMerkle.flag env p then a.read env else b.read env := by
  unfold mergeBank
  split
  · subst b; simp
  · simp only [layout, Prod.mk.injEq] at same
    have cells := zip_read List.length (readValue env)
      (fun x y => if x = y then x else value p x y) (CompiledMerkle.flag env p)
      (by
        intro x y len
        split
        · subst y; simp
        · exact value_eq env p x y len) _ _ same.2
    simp only [Bank.read, cells, same.1]
    split <;> rfl

private def compatible (a b : State) :=
  a.curve = b.curve ∧ a.ages = b.ages ∧ a.stream.length = b.stream.length ∧
  a.banks.map layout = b.banks.map layout ∧
  ∀ r, (a.registers r).length = (b.registers r).length

private instance (a b : State) : Decidable (compatible a b) := by
  unfold compatible
  infer_instance

private def merge (p : BVExpr 1) (a b : State) : State :=
  let regs := Vector.ofFn fun r : Register => value p (a.registers r) (b.registers r)
  {a with registers := fun r => regs[r.val]
          banks := a.banks.zipWith (mergeBank p) b.banks
          stream := if a.stream = b.stream then a.stream else value p a.stream b.stream
          remaining := Ticks.select p a.remaining b.remaining
          dispatched := HeaderFacts.select p a.dispatched b.dispatched
          hashCalls := HeaderFacts.select p a.hashCalls b.hashCalls
          hashBlocks := HeaderFacts.select p a.hashBlocks b.hashBlocks}

private theorem merge_eq (env : BVExpr.Assignment) (ctx : VM.Context)
    (p : BVExpr 1) (a b : State) (t : ReleaseMachine.State) (same : compatible a b)
    (h : Represents env ctx (if CompiledMerkle.flag env p then a else b) t) :
    Represents env ctx (merge p a b) t := by
  obtain ⟨curve, ages, stream, banks, lengths⟩ := same
  have data := zip_read layout (Bank.read env) (mergeBank p) (CompiledMerkle.flag env p)
    (bank_eq env p) _ _ banks
  have unread : readValue env (merge p a b).stream =
      if CompiledMerkle.flag env p then readValue env a.stream else readValue env b.stream := by
    simp only [merge]
    split
    · rename_i eq; simp [eq]
    · exact value_eq env p _ _ stream
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, h.cache, h.code, ?_, ?_, ?_⟩
  · intro r
    simp only [merge, Vector.getElem_ofFn, Fin.eta, value_eq env p _ _ (lengths r)]
    split at h <;> rename_i arm <;> simp only [arm, ↓reduceIte] <;> exact h.registers r
  · simp only [merge, data]
    split at h <;> rename_i arm <;> simp only [arm, ↓reduceIte] <;> exact h.banks
  · change a.ages = _
    split at h
    · exact h.ages
    · exact ages.trans h.ages
  · rw [unread]
    split at h <;> rename_i arm <;> simp only [arm, ↓reduceIte] <;> exact h.stream
  · simp only [merge, Ticks.select_eq]
    split at h <;> rename_i arm <;> simp only [arm, ↓reduceIte] <;> exact h.remaining
  · change a.curve = _
    split at h
    · exact h.curve
    · exact curve.trans h.curve
  · simp only [merge, HeaderFacts.select_eq]
    split at h <;> rename_i arm <;> simp only [arm, ↓reduceIte] <;> exact h.dispatched
  · simp only [merge, HeaderFacts.select_eq]
    split at h <;> rename_i arm <;> simp only [arm, ↓reduceIte] <;> exact h.hashCalls
  · simp only [merge, HeaderFacts.select_eq]
    split at h <;> rename_i arm <;> simp only [arm, ↓reduceIte] <;> exact h.hashBlocks

-- Only credit an immediate vector hash when its direct register inputs
-- differ and both preimages already contain symbolic bytes. Selecting
-- between constant preimages would defeat SHA constant folding.
private def sharedHash (a b : State) : List Instr → Bool
  | .atom _ (.ordinary head (field :: args)) :: _ =>
    if head.toNat / 16 != 1 || field.toNat >>> 5 != args.length then false else
    let inputs := args.filterMap fun sel =>
      if h : sel.toNat < 15 then some (⟨sel.toNat,h⟩ : Register) else none
    let dynamic := fun s : State => inputs.any fun r =>
      (s.registers r).any fun x => match x with | .const _ => false | _ => true
    dynamic a && dynamic b && inputs.any fun r => decide (a.registers r ≠ b.registers r)
  | _ => false

-- Only specialize a short terminal sequence of comparisons, optionally
-- preceded by a vector hash. A branch, loop, call or unknown suffix must
-- not multiply the number of continuations. Scan at most eight opcodes.
private def comparisons : Nat → List Instr → Option Nat
  | _, [] => some 0
  | n+1, .atom _ (.ordinary head args) :: rest => do
    guard (head.toNat / 16 = 12)
    return 2 * args.length + (← comparisons n rest)
  | _, _ => none

private def terminalCost (rest : List Instr) (a b : State) : Option Nat :=
  match rest with
  | [] => none
  | .atom _ (.ordinary head _) :: tail =>
    if head.toNat / 16 = 1 then do
      let checks ← comparisons 7 tail
      return if sharedHash a b rest then 1024 + checks else 0
    else comparisons 8 rest
  | _ => none

private def worthwhile (rest : List Instr) (v : Value) (a b : State) : Bool :=
  match terminalCost rest a b with
  | none => true
  | some credit =>
    let changed := (List.finRange 15).foldl (fun count r =>
      count + ((a.registers r).zipWith (fun x y => decide (x ≠ y)) (b.registers r)).count true) 0
    changed == 0 || v.length + 10 + 3 * changed ≤ credit

-- A failed guard has no continuation. Collect a unique live result
-- without requiring either arm to succeed for every witness.
private def live : Paths State → Option State
  | .done s => some s
  | .split _ path .reject => live path
  | .split _ .reject path => live path
  | _ => none

private theorem live_eq (env : BVExpr.Assignment) (path : Paths State)
    (found : live path = some s) (ok : path.eval env = some t) : s = t := by
  induction path with
  | reject => contradiction
  | done => exact (Option.some.inj found).symm.trans (Option.some.inj ok)
  | split p a b ha hb =>
    cases a <;> cases b <;> simp only [live, Paths.eval] at found ok <;>
      first | contradiction | split at ok <;> first | contradiction | exact ha found ok | exact hb found ok

private def protect (p : Predicate) (a b : Paths State) (s : State) : Paths State :=
  match a,b with
  | .done _, .done _ => .done s
  | _, _ => .split ((Paths.split p a b).accept fun _ => .const true) (.done s) .reject

private theorem protect_eq (env : BVExpr.Assignment) (p : Predicate)
    (a b : Paths State) (s : State) :
    (protect p a b s).eval env = ((Paths.split p a b).eval env).map (fun _ => s) := by
  unfold protect
  split
  · simp only [Paths.eval]; split <;> rfl
  · rw [Paths.eval, Paths.accept_eq]
    cases (Paths.split p a b).eval env <;> rfl

def join : Control.Join State := fun rest v p yes no =>
  let yes := yes ()
  let no := no ()
  match live yes, live no with
  | some a, some b =>
    if p = nonzero v ∧ compatible a b ∧ worthwhile rest v a b then
      protect p yes no (merge (bit v) a b)
    else .split p yes no
  | _, _ => .split p yes no

theorem join_eq (env : BVExpr.Assignment) (ctx : VM.Context) :
    Control.Joins env (Represents env ctx) join := by
  intro rest v p yes no t h
  dsimp only [join]
  generalize yes () = a₁, no () = b₁ at h ⊢
  split
  · rename_i a b ha hb
    split
    · rename_i ok
      obtain ⟨rfl, same, _⟩ := ok
      rw [protect_eq]
      cases e : (Paths.split (nonzero v) a₁ b₁).eval env <;> rw [e] at h
      · exact h
      · rename_i s
        cases h with
        | some rep =>
          apply Option.Rel.some
          apply merge_eq env ctx _ a b _ same
          rw [Paths.eval, ← bit_eq] at e
          split at e
          · rename_i c; rw [if_pos c, live_eq env a₁ ha e]; exact rep
          · rename_i c; rw [if_neg c, live_eq env b₁ hb e]; exact rep
    · exact h
  · exact h

end RegScript.NanoBase.Symbolic.Select
