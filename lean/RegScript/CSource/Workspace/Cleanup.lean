import RegScript.CSource.Workspace.Recover
import RegScript.CSource.Workspace.Values

namespace RegScript.CSource.Workspace
open RestrictedC.Verifier RestrictedC.Verifier.Workspace

inductive Event where
  | release (ptr : Value)
  | callback (fields : Store)
  deriving Repr

/-- Each non-null cell denotes a separate allocation. A callback may
update the error field, which the return expression reads afterwards. -/
structure Cleanup where
  cells : List (Option Nat)
  callback : Store → UInt32

def cellPtr : Option Nat → Value
  | none => .null
  | some id => .cell id

abbrev Effect := State × List Event

/-- The induction variable is local to the loop. Check the three uses
of it and evaluate the initial index, bound and table pointer before
interpreting the selected suffix in ascending subscript order. -/
private def freeLoop (a : Allocator) (c : Cleanup) (s : State) (init : Stmt)
    (test inc : Expr) (body : Stmt) : Option Effect := do
  let .declare [⟨name,"size_t",some first,none,false⟩] := init | none
  let .op "<" "int" (.load (.var lhs "size_t")) limit := test | none
  let .unary "++" "size_t" (.var counter "size_t") := inc | none
  let .eval (.call "void" (.convert .function _ (.fn "free" _))
      [.convert .bit "void *" (.load (.index "uint8_t *" ptr (.load (.var index "size_t"))))]) :=
    body | none
  guard (name == lhs && name == counter && name == index)
  let .num start ← eval a s first | none
  let .num n ← eval a s limit | none
  let .table ← eval a s ptr | none
  guard (n = c.cells.length ∧ n < 2^64)
  return (s,(c.cells.drop start).map (fun v => .release (cellPtr v)))

mutual
  def cleanup (a : Allocator) (c : Cleanup) (s : State) : Stmt → Option Effect
    | .absent => some (s,[])
    | .block xs => effects a c s xs
    | .branch test pos neg => do
      if (← eval a s test).truth then cleanup a c s pos else cleanup a c s neg
    | .forLoop init test inc body => freeLoop a c s init test inc body
    | .eval (.call "void" (.convert .function _ (.fn "free" _)) [.convert .bit "void *" ptr]) => do
      let v ← eval a s ptr
      match v with
      | .base _ | .null | .table => return (s,[.release v])
      | _ => none
    | .eval (.call "void" (.convert .unqual _ (.arrow "finish" _ ptr)) [arg]) => do
      let .external ← eval a s ptr | none
      let .base _ ← eval a s arg | none
      let error := (c.callback s.fields).toNat
      return ({s with fields := writeField "error" (.num error) s.fields},[.callback s.fields])
    | stmt@(.eval (.op "=" _ _ _)) => do
      let .next t ← execute a s stmt | none
      return (t,[])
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
