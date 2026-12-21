import RegScript.Nano.Circuit.Machine
import Std.Tactic.BVDecide.Bitblast.BVExpr.Circuit.Lemmas

/-! Lower the standard library's verified bit-blaster to a NanoBase
program. Each DAG node has a positive and a negative register so every
inverted edge is a fixed wire. Compilation takes the graph alone. -/
namespace RegScript.NanoBase.Circuit
open Std.Sat
variable [DecidableEq α] [Hashable α] (g : AIG α)

private abbrev width := 2*g.decls.size
private abbrev Node := Fin g.decls.size

private def pin (i : Node g) (inv : Bool) : Fin (width g) :=
  ⟨2*i.val+inv.toNat, by cases inv <;> have := i.isLt <;> simp_all [width] <;> omega⟩

private theorem pin_inj (i j : Node g) (a b : Bool) :
    pin g i a = pin g j b ↔ i = j ∧ a = b := by
  cases a <;> cases b <;> simp [pin, Fin.ext_iff] <;> omega

private def row (j : Fin (width g)) : Node g :=
  ⟨j.val / 2, by have := j.isLt; unfold width at this; omega⟩

private def polarity (j : Fin (width g)) := decide (j.val%2 = 1)

private theorem row_pin (i : Node g) (b : Bool) : row g (pin g i b) = i := by
  apply Fin.ext; cases b <;> simp [row, pin] <;> omega

private theorem polarity_pin (i : Node g) (b : Bool) : polarity g (pin g i b) = b := by
  cases b <;> simp [pin, polarity, Nat.mul_comm 2]

private theorem pin_row (j : Fin (width g)) : pin g (row g j) (polarity g j) = j := by
  apply Fin.ext; unfold pin row polarity
  by_cases b : j.val%2 = 1 <;> simp [b] <;> omega

private def invertedGate (i : Node g) : Body (width g) :=
  match h : g.decls[i] with
  | .false => .literal (pin g i true) true
  | .atom _ => .nand (pin g i true) (pin g i false) (pin g i false)
  | .gate l r =>
    have dag := g.hdag i.isLt h
    .nand (pin g i true) (pin g ⟨l.gate, by omega⟩ l.invert) (pin g ⟨r.gate, by omega⟩ r.invert)

private def evaluateGate (i : Node g) : Body (width g) :=
  .seq (invertedGate g i) (.nand (pin g i false) (pin g i true) (pin g i true))

private def compileRows : Nat → Body (width g)
  | 0 => .skip
  | k+1 => if h : k < g.decls.size then .seq (compileRows k) (evaluateGate g ⟨k,h⟩) else compileRows k

/-- Construct straight-line code from its last gate back to its first.
Both generation and the hot execution path tail-call on the remainder. -/
private def prependRows : Nat → Body (width g) → Body (width g)
  | 0, next => next
  | k+1, next => if h : k < g.decls.size then prependRows k (.seq (evaluateGate g ⟨k,h⟩) next)
    else prependRows k next

private theorem prepend_eq (k : Nat) (next : Body (width g)) (f : Frame (width g)) :
    run (prependRows g k next) f = (run (compileRows g k) f).bind (run next) := by
  induction k generalizing next with
  | zero => rfl
  | succ k ih =>
    by_cases h : k < g.decls.size
    · simp only [prependRows, compileRows, h, ↓reduceDIte, ih, run, Option.bind_assoc]
    · simp [prependRows, compileRows, h, ih]

def compile := prependRows g g.decls.size .skip

private theorem compile_rows (f : Frame (width g)) :
    run (compile g) f = run (compileRows g g.decls.size) f := by
  rw [compile, prepend_eq]
  cases run (compileRows g g.decls.size) f <;> rfl

/-- Only input nodes receive data. All internal and negative registers
start at zero. Gate indices and input locations depend on the graph. -/
def atomAt (j : Fin (width g)) : Option α :=
  match g.decls[row g j] with
  | .atom a => if polarity g j then none else some a
  | _ => none

def inputs (assign : α → Bool) : Frame (width g) := fun j => (atomAt g j).elim false assign

private def expected (assign : α → Bool) (k : Nat) : Frame (width g) := fun j =>
  let i := row g j
  if i.val < k then AIG.denote assign ⟨g, ⟨i.val, polarity g j, i.isLt⟩⟩ else inputs g assign j

private theorem read_pin (assign : α → Bool) (k : Nat) (i : Node g) (b : Bool) :
    expected g assign k (pin g i b) =
      if i.val < k then AIG.denote assign ⟨g, ⟨i.val,b,i.isLt⟩⟩ else inputs g assign (pin g i b) := by
  simp [expected, row_pin, polarity_pin]

private theorem gate_eq (assign : α → Bool) (i : Node g) :
    run (evaluateGate g i) (expected g assign i.val) = some (expected g assign (i.val+1)) := by
  have neg : run (invertedGate g i) (expected g assign i.val) =
      some (fun j => if j = pin g i true then AIG.denote assign ⟨g, ⟨i.val,true,i.isLt⟩⟩
        else expected g assign i.val j) := by
    unfold invertedGate
    split
    · rename_i h
      simp [run, AIG.denote_idx_false h]
    · rename_i a h
      simp [run, read_pin, inputs, atomAt, row_pin, polarity_pin, h, AIG.denote_idx_atom h]
    · rename_i l r h
      have dag := g.hdag i.isLt h
      simp [run, read_pin, dag.1, dag.2, AIG.denote_idx_gate h]
  rw [evaluateGate, run, neg, Option.bind_some]
  simp only [run, ite_true, Bool.and_self, Option.some.injEq]
  funext j
  generalize hj : row g j = n
  generalize hb : polarity g j = inv
  have loc := pin_row g j
  rw [hj, hb] at loc
  rw [← loc]
  by_cases same : n = i
  · cases inv <;> simp [read_pin, pin_inj, same]
  · have different : n.val ≠ i.val := fun h => same (Fin.ext h)
    have bound : n.val < i.val + 1 ↔ n.val < i.val := by omega
    simp [read_pin, pin_inj, same, bound]

private theorem rows_eq (assign : α → Bool) (k : Nat) (hk : k ≤ g.decls.size) :
    run (compileRows g k) (inputs g assign) = some (expected g assign k) := by
  induction k with
  | zero =>
    simp only [compileRows, run, Option.some.injEq]
    funext j; simp [expected]
  | succ k ih =>
    simp only [compileRows, show k < g.decls.size by omega, ↓reduceDIte, run,
      ih (by omega), Option.bind_some]
    exact gate_eq g assign ⟨k, by omega⟩

theorem compile_succeeds (assign : α → Bool) :
    (run (compile g) (inputs g assign)).isSome := by
  rw [compile_rows, rows_eq g assign _ (Nat.le_refl _)]
  rfl

def result (ref : g.Ref) : Fin (width g) := pin g ⟨ref.gate, ref.hgate⟩ ref.invert

theorem compile_eq (ref : g.Ref) (assign : α → Bool) :
    (run (compile g) (inputs g assign)).map (fun f => f (result g ref)) =
      some (AIG.denote assign ⟨g, ref⟩) := by
  rw [compile_rows, rows_eq g assign _ (by omega)]
  obtain ⟨j,inv,h⟩ := ref
  simp [result, read_pin, h]

open Std.Tactic.BVDecide

/-- Every predicate in Lean's bit-vector expression language has a closed
NanoBase implementation. This includes multiplication, signed comparison,
division, remainder and shifts at arbitrary static widths. -/
theorem bitblast_eq (expr : BVLogicalExpr) (assign : BVExpr.Assignment) :
    let circuit := expr.bitblast
    (run (compile circuit.aig) (inputs circuit.aig assign.toAIGAssignment)).map
      (fun f => f (result circuit.aig circuit.ref)) = some (expr.eval assign) := by
  dsimp only
  rw [compile_eq, ← BVLogicalExpr.denote_bitblast]

def predicate (expr : BVLogicalExpr) (assign : BVExpr.Assignment) : Bool :=
  let circuit := expr.bitblast
  let input := inputs circuit.aig assign.toAIGAssignment
  let pin := result circuit.aig circuit.ref
  ((runVector (compile circuit.aig) (Vector.ofFn input)).map (fun v => v[pin])).getD false

theorem predicate_eq (expr : BVLogicalExpr) (assign : BVExpr.Assignment) :
    predicate expr assign = expr.eval assign := by
  have h := bitblast_eq expr assign
  dsimp only at h
  unfold predicate
  rw [← show readVector (Vector.ofFn (inputs expr.bitblast.aig assign.toAIGAssignment)) =
      inputs expr.bitblast.aig assign.toAIGAssignment by funext i; simp [readVector], ← runVector_eq] at h
  simpa [Option.map_map, Function.comp_def, readVector] using congrArg (fun x => x.getD false) h

end RegScript.NanoBase.Circuit
