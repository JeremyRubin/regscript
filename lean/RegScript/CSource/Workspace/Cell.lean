import RegScript.CSource.Workspace.Resize

namespace RegScript.CSource.Workspace.Overflow
open RestrictedC.Verifier RestrictedC.Verifier.Workspace

structure Result where
  cell : Option Nat
  pool : Pool

/-- The index is an element offset, and the table must be live. -/
private def address (a : Allocator) (s : State) (e : Expr) : Option Nat := do
  let .index "uint8_t *" ptr index := e | none
  let .table ← eval a s ptr | none
  let .num i ← eval a s index | none
  return i

private def read (a : Allocator) (s : State) (t : Pool) (e : Expr) : Option (Option Nat) := do
  let .load src := e | none
  t.cells[← address a s src]?

private def recorded (t : Pool) (i fresh : Nat) (ptr : Value) : Option Pool :=
  match ptr with
  | .base _ => some {t with cells := t.cells.set i (some fresh)}
  | .null => some {t with cells := t.cells.set i none}
  | _ => none

/-- A successful malloc supplies a new cell identity. Only the index
table changes, even when an operand borrows another cell. -/
private def store (a : Allocator) (s : State) (t : Pool) (fresh : Nat)
    (stmt : Stmt) : Option Pool := do
  let .eval (.op "=" "uint8_t *" dst rhs) := stmt | none
  let j ← address a s dst
  guard (j < t.cells.length)
  recorded t j fresh (← eval a s rhs)

private def setError (a : Allocator) (s : State) (t : Pool) (stmt : Stmt) : Option Pool := do
  let .next after ← execute a s stmt | none
  let .num e ← after.fields.lookup "error" | none
  return {t with error := e.toUInt32}

/-- Evaluate all three subscript loads independently. A failed cell
allocation returns a C null pointer inside a completed evaluation. -/
def access (a : Allocator) (t : Pool) (bytes : Nat) (i : UInt32) (fresh : Nat) :
    Option Result := do
  let p ← Clang.read importedOverflow
  let s ← enter p t bytes i
  let .block [_,.branch (.unary "!" "int" first) (.block [assign,check]) .absent,
    .ret last] := p.body | none
  let .branch (.unary "!" "int" second) mark .absent := check | none
  let after ← match ← read a s t first with
    | some _ => pure t
    | none => do
      let updated ← store a s t fresh assign
      match ← read a s updated second with
      | some _ => pure updated
      | none => setError a s updated mark
  return ⟨← read a s after last,after⟩

set_option maxRecDepth 8192

private def onTable (t : Pool) (i fresh : Nat) (ptr : Value) : Option Result := do
  let after ← match ← t.cells[i]? with
    | some _ => pure t
    | none => do
      let updated ← (do
        guard (i < t.cells.length)
        let value ← convertValue .bit "uint8_t *" ptr
        recorded t i fresh value)
      match ← updated.cells[i]? with
      | some _ => pure updated
      | none => some updated.failed
  return ⟨← after.cells[i]?,after⟩

private theorem loaded (a : Allocator) (t : Pool) (bytes : Nat) (i : UInt32) (fresh : Nat)
    (inside : i.toNat < t.cells.length) :
    access a t bytes i fresh = onTable t i.toNat fresh
      (if a.malloc (t.width.toNat % 2^64) then .base (t.width.toNat % 2^64) else .null) := by
  rw [access,overflow_recovered]
  cases t with
  | mk slots width cells error =>
    cases cells with
    | nil => simp at inside
    | cons => rfl

def Pool.insert (t : Pool) (i fresh : Nat) : Pool :=
  {t with cells := t.cells.set i (some fresh)}

def allocate (a : Allocator) (t : Pool) (i fresh : Nat) : Result :=
  if a.malloc t.width.toNat then ⟨some fresh,t.insert i fresh⟩
  else ⟨none,t.failed⟩

theorem access_eq (a : Allocator) (t : Pool) (bytes : Nat) (i : UInt32) (fresh : Nat)
    (inside : i.toNat < t.cells.length) :
    access a t bytes i fresh = some
      (match t.cells[i.toNat] with
       | some old => ⟨some old,t⟩
       | none => allocate a t i.toNat fresh) := by
  have width := t.width.toNat_lt
  rw [loaded a t bytes i fresh inside,Nat.mod_eq_of_lt (by omega : t.width.toNat < 2^64)]
  cases got : t.cells[i.toNat] with
  | some old => simp [onTable,List.getElem?_eq_getElem inside,got]
  | none =>
    have same : t.cells.set i.toNat none = t.cells := by
      rw [← got,List.set_getElem_self]
    cases h : a.malloc t.width.toNat <;>
      simp [onTable,allocate,h,recorded,convertValue,guard,inside,
        got,same,Pool.insert,Pool.failed]

end RegScript.CSource.Workspace.Overflow
