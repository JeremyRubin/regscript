import RegScript.CSource.Workspace.Growth

namespace RegScript.CSource.Workspace.Overflow
open RestrictedC.Verifier RestrictedC.Verifier.Workspace

abbrev Realloc := Value → Nat → Bool

inductive Resize where
  | failed (pool : Pool)
  | ready (pool : Pool)

def Pool.pointer (t : Pool) : Value := if t.cells.isEmpty then .null else .table

def Pool.extended (t : Pool) (n : Nat) : Pool :=
  {t with cells := t.cells ++ List.replicate (n - t.cells.length) none}

def Pool.failed (t : Pool) : Pool := {t with error := 1}

/-- On LP64 the operand of sizeof has type uint8_t *. Its lvalue
is unevaluated, so the uninitialized local is never read. -/
private def request (a : Allocator) (realloc : Realloc) (st : State) (stmt : Stmt) :
    Option Value := do
  let .declare [⟨"cells","uint8_t **",some (.convert .bit "uint8_t **" call),none,false⟩] :=
    stmt | none
  let .call "void *" (.convert .function _ (.fn "realloc" _))
    [.convert .bit "void *" old,size] := call | none
  let .op "*" "unsigned long" count
    (.sizeOfExpr (.group (.unary "*" "uint8_t *" (.load (.var "cells" "uint8_t **"))))) :=
    size | none
  let ptr ← eval a st old
  let .num n ← eval a st count | none
  return if realloc ptr ((n * 8) % 2^64) then .table else .null

/-- Interpret the null-fill loop as a suffix of new pointer slots.
The old prefix is the data preserved by successful realloc. -/
private def zeroSuffix (a : Allocator) (t : Pool) (st : State) (loop : Stmt) : Option Pool := do
  let .forLoop (.declare [⟨name,"size_t",some first,none,false⟩])
      (.op "<" "int" (.load (.var lhs "size_t")) limit)
      (.unary "++" "size_t" (.var inc "size_t"))
      (.eval (.op "=" "uint8_t *" (.index "uint8_t *" ptr (.load (.var index "size_t")))
        (.convert .nullPtr "uint8_t *" .null))) := loop | none
  guard (name == lhs && name == inc && name == index)
  let .table ← eval a st ptr | none
  let .num start ← eval a st first | none
  let .num stop ← eval a st limit | none
  guard (start = t.cells.length ∧ start ≤ stop ∧ stop < 2^64)
  return t.extended stop

private def finishResize (a : Allocator) (t : Pool) (s : State) (ptr : Value)
    (test loop table count : Stmt) : Option Resize := do
  let st := {s with locals := ("cells",ptr) :: s.locals}
  match ← execute a st test with
  | .returned .null after =>
    let .num e ← after.fields.lookup "error" | none
    return .failed {t with error := e.toUInt32}
  | .next after =>
    let result ← zeroSuffix a t after loop
    let .next final ← sequence a after [table,count] | none
    let .num n ← final.fields.lookup "overflow_capacity" | none
    let .table ← final.fields.lookup "overflow" | none
    guard (n = result.cells.length)
    return .ready result
  | _ => none

def resize (a : Allocator) (realloc : Realloc) (t : Pool) (bytes : Nat) (i : UInt32)
    (n : Nat) : Option Resize := do
  let p ← Clang.read importedOverflow
  let start ← enter p t bytes i
  let s := {start with locals := [("capacity",.num n)]}
  let .block [.branch _ (.block growth) .absent,_,_] := p.body | none
  let [allocation,test,loop,table,count] := growth.drop 5 | none
  let ptr ← request a realloc s allocation
  finishResize a t s ptr test loop table count

set_option maxRecDepth 8192

private def afterRequest (a : Allocator) (t : Pool) (bytes : Nat) (i : UInt32) (n : Nat)
    (ptr : Value) : Option Resize := do
  let st ← enter (code rsOverflowData) t bytes i
  let .block [.branch _ (.block growth) .absent,_,_] := (code rsOverflowData).body | none
  let [test,loop,table,count] := growth.drop 6 | none
  finishResize a t {st with locals := [("capacity",.num n)]} ptr test loop table count

private theorem request_eq (a : Allocator) (realloc : Realloc) (t : Pool)
    (bytes : Nat) (i : UInt32) (n : Nat) :
    resize a realloc t bytes i n = afterRequest a t bytes i n
      (if realloc t.pointer ((n * 8) % 2^64) then .table else .null) := by
  rw [resize,overflow_recovered]
  rfl

theorem extension (t : Pool) (n : Nat) (grow : t.cells.length ≤ n) :
    (t.extended n).cells.length = n ∧
    (∀ j < t.cells.length, (t.extended n).cells[j]? = t.cells[j]?) ∧
    (∀ j, t.cells.length ≤ j → j < n → (t.extended n).cells[j]? = some none) := by
  simp only [Pool.extended,List.length_append,List.length_replicate]
  refine ⟨by omega, fun _ h => List.getElem?_append_left h, ?_⟩
  intro j lo hi
  rw [List.getElem?_append_right lo,List.getElem?_replicate]
  exact if_pos (by omega)

private theorem success (a : Allocator) (t : Pool) (bytes : Nat) (i : UInt32) (n : Nat)
    (grow : t.cells.length ≤ n) (fits : n < 2^64) :
    afterRequest a t bytes i n .table = some (.ready (t.extended n)) := by
  let clear : Option Pool := do
    guard (t.cells.length = t.cells.length ∧ t.cells.length ≤ n ∧ n < 2^64)
    return t.extended n
  have exactFill : clear = some (t.extended n) := by simp [clear,grow,fits,guard]
  have len := (extension t n grow).1
  change (do
    let result ← clear
    guard (n = result.cells.length)
    return Resize.ready result) = _
  rw [exactFill]
  simp [len,guard]

theorem resize_eq (a : Allocator) (realloc : Realloc) (t : Pool) (bytes : Nat)
    (i : UInt32) (n : Nat) (grow : t.cells.length ≤ n) (bound : n ≤ 1000) :
    resize a realloc t bytes i n = some
      (if realloc t.pointer (n * 8) then .ready (t.extended n) else .failed t.failed) := by
  rw [request_eq,Nat.mod_eq_of_lt (by omega : n * 8 < 2^64)]
  split
  · exact success a t bytes i n grow (by omega)
  · rfl

end RegScript.CSource.Workspace.Overflow
