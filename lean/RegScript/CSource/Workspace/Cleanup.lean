import RegScript.CSource.Workspace.Recover
import RegScript.CSource.Workspace.Values

namespace RegScript.CSource.Workspace
open RestrictedC.Verifier RestrictedC.Verifier.Workspace

inductive Event where
  | release (ptr : Value)
  | callback (fields : Store)
  deriving Repr

/-- The optional backend can report a storage failure during cleanup.
The return expression observes this final status. -/
structure Cleanup where
  callback : Store → UInt32

abbrev Effect := State × List Event

mutual
  def cleanup (a : Allocator) (c : Cleanup) (s : State) : Stmt → Option Effect
    | .absent => some (s,[])
    | .block xs => effects a c s xs
    | .branch test pos neg => do
      if (← eval a s test).truth then cleanup a c s pos else cleanup a c s neg
    | .eval (.call "void" (.convert .function _ (.fn "free" _)) [.convert .bit "void *" ptr]) => do
      let v ← eval a s ptr
      match v with
      | .base _ | .null => return (s,[.release v])
      | _ => none
    | .eval (.call "void" (.convert .unqual _ (.arrow "finish" _ ptr)) [arg]) => do
      let .external ← eval a s ptr | none
      let .base _ ← eval a s arg | none
      let error := (c.callback s.fields).toNat
      return ({s with fields := writeField "error" (.num error) s.fields},[.callback s.fields])
    | _ => none
  def effects (a : Allocator) (c : Cleanup) (s : State) : List Stmt → Option Effect
    | [] => some (s,[])
    | x :: xs => do
      let (t,first) ← cleanup a c s x
      let (u,rest) ← effects a c t xs
      return (u,first ++ rest)
end

structure Result (α : Type) where
  value : α
  fields : Store
  trace : List Event

def call (a : Allocator) (c : Cleanup) (bytes : Nat) (fields : Store) (p : Program) :
    Option (Result Value) := do
  let s ← parameters p [.base bytes]
  let .block body := p.body | none
  let .ret ret ← body.getLast? | none
  let (t,trace) ← effects a c {s with fields} body.dropLast
  return ⟨← eval a t ret,t.fields,trace⟩

def finish (a : Allocator) (c : Cleanup) (bytes : Nat) (fields : Store) : Option (Result Value) := do
  call a c bytes fields (← Clang.read importedFinish)

def query (a : Allocator) (c : Cleanup) (bytes : Nat) (fields : Store) : Option (Result Value) := do
  call a c bytes fields (← Clang.read importedError)

def destroy (a : Allocator) (c : Cleanup) (ptr : Value) : Option (List Event) := do
  let p ← Clang.read importedDestroy
  let s ← parameters p [ptr]
  return (← cleanup a c s p.body).2

theorem destroy_eq (a : Allocator) (c : Cleanup) (size : Option Nat) :
    let ptr := (size.map Value.base).getD .null
    destroy a c ptr = some [.release ptr] := by
  dsimp only
  rw [destroy,destroy_recovered]
  cases size <;> rfl

theorem query_eq (a : Allocator) (c : Cleanup) (bytes : Nat) (fields : Store) (error : Nat)
    (present : fields.lookup "error" = some (.num error)) :
    query a c bytes fields = some ⟨.num error,fields,[]⟩ := by
  rw [query,error_recovered]
  change (do
    let e ← (fields.lookup "error").bind (convertValue .unqual "RsWorkspaceError")
    return (⟨e,fields,[]⟩ : Result Value)) = _
  rw [present]
  rfl

end RegScript.CSource.Workspace
