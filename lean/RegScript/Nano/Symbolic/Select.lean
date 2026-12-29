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

private def compatible (a b : State) :=
  a.remaining = b.remaining ∧ a.curve = b.curve ∧ a.ages = b.ages ∧
  a.stream = b.stream ∧ a.banks = b.banks ∧
  ∀ r, (a.registers r).length = (b.registers r).length

private instance (a b : State) : Decidable (compatible a b) := by
  unfold compatible
  infer_instance

private def merge (p : BVExpr 1) (a b : State) : State :=
  let regs := Vector.ofFn fun r : Register => value p (a.registers r) (b.registers r)
  {a with registers := fun r => regs[r.val]}

private theorem merge_eq (env : BVExpr.Assignment) (ctx : VM.Context)
    (p : BVExpr 1) (a b : State) (t : ReleaseMachine.State) (same : compatible a b)
    (h : Represents env ctx (if CompiledMerkle.flag env p then a else b) t) :
    Represents env ctx (merge p a b) t := by
  obtain ⟨rem, curve, ages, stream, banks, lengths⟩ := same
  have regs : ∀ r, readValue env ((merge p a b).registers r) = t.registers r := by
    intro r
    simp only [merge, Vector.getElem_ofFn, Fin.eta, value_eq env p _ _ (lengths r)]
    cases flag : CompiledMerkle.flag env p <;>
      simp only [flag, Bool.false_eq_true, ↓reduceIte] at h ⊢ <;> exact h.registers r
  cases a
  cases b
  simp only at rem curve ages stream banks
  subst_vars
  split at h <;> exact {h with registers := regs}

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

-- Look ahead at most eight instructions. Each split adds four gates
-- and duplicates the suffix. Count two rows per equality byte and
-- stop at unknown work. Never recursively inspect either branch body.
private def savings : Nat → List Instr → Nat
  | n+1, .branch _ _ _ :: rest => 4 + 2 * savings n rest
  | n+1, .atom _ (.ordinary head args) :: rest =>
    if head.toNat / 16 = 12 then 2 * args.length + savings n rest else 0
  | _, _ => 0

-- A single OR reduction, zero test and shared mask, then two ANDs
-- and an OR per changed byte. Equal wires need no selector.
private def worthwhile (rest : List Instr) (v : Value) (a b : State) : Bool :=
  let changed := (List.finRange 15).foldl (fun count r =>
    count + ((a.registers r).zipWith (fun x y => decide (x ≠ y)) (b.registers r)).count true) 0
  let credit := if sharedHash a b rest then 1024 else savings 8 rest
  changed == 0 || v.length + 10 + 3 * changed ≤ credit

def join : Control.Join State := fun rest v p yes no =>
  match yes, no with
  | .done a, .done b =>
    if p = nonzero v ∧ compatible a b ∧ worthwhile rest v a b then
      .done (merge (bit v) a b)
    else .split p yes no
  | _, _ => .split p yes no

theorem join_eq (env : BVExpr.Assignment) (ctx : VM.Context) :
    Control.Joins env (Represents env ctx) join := by
  intro rest v p yes no t h
  cases yes <;> cases no <;> try exact h
  rename_i a b
  unfold join
  simp only
  split
  · rename_i ok
    obtain ⟨rfl, same, _⟩ := ok
    simp only [Paths.eval, ← bit_eq] at h
    rw [← apply_ite some] at h
    cases h with
    | some rel => exact .some (merge_eq env ctx _ a b _ same rel)
  · exact h

end RegScript.NanoBase.Symbolic.Select
