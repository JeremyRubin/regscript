import RegScript.CSource.Workspace.Recover
import RegScript.CSource.Workspace.Values

namespace RegScript.CSource.Workspace
open RestrictedC.Verifier RestrictedC.Verifier.Workspace

def parameters (fn : Program) (args : List Value) : Option State := do
  guard (fn.params.length = args.length)
  return {params := (fn.params.map Binding.name).zip args}

/-- Evaluate the actual arguments in the caller and bind them to the
allocator's declared parameter names, in order. -/
def invoke (a : Allocator) (n : Nat) (caller callee : Program) : Option Flow := do
  let s ← parameters caller [.num n]
  let .block [.ret (.call "RsWorkspace *" (.convert .function _ (.fn name _)) args)] :=
    caller.body | none
  guard (name = callee.name)
  let start ← parameters callee (← args.mapM (eval a s))
  execute a start callee.body

def create (a : Allocator) (prealloc : UInt64) : Option Flow := do
  invoke a prealloc.toNat (← Clang.read importedMemory) (← Clang.read importedAlloc)

def start (n : Nat) : State :=
  {params := [("prealloc",.num n), ("width",.num 520), ("external",.null), ("state_size",.num 0)]}

def initialFields (slots : Nat) : Store :=
  [("overflow",.null), ("overflow_capacity",.num 0), ("cell_width",.num 520),
   ("resident_slots",.num slots), ("error",.num 0), ("external_state",.null), ("external",.null)]

def allocated (n slots bytes : Nat) (ptr : Value) : State :=
  {start n with locals := [("w",ptr),("bytes",.num bytes),("slots",.num slots)]}

set_option maxRecDepth 8192

theorem call_eq (a : Allocator) (prealloc : UInt64) :
    create a prealloc = execute a (start prealloc.toNat) (code rsWorkspaceAlloc).body := by
  rw [create,memory_recovered,alloc_recovered]
  rfl

private def tailOf (p : Program) (n : Nat) : List Stmt :=
  match (code p).body with
  | .block xs => xs.drop n
  | _ => []

private def afterGuard (a : Allocator) (n : Nat) (tooBig : Bool) :=
  (if (Value.num tooBig.toNat).truth then some (Flow.returned .null (start n))
   else some (.next (start n))).bind fun
    | .next s => sequence a s (tailOf rsWorkspaceAlloc 1)
    | .returned v s => some (.returned v s)

private theorem guard_eq (a : Allocator) (prealloc : UInt64) :
    create a prealloc = afterGuard a prealloc.toNat (decide (prealloc.toNat > 1000)) := by
  rw [call_eq]
  rfl

theorem too_large (a : Allocator) (prealloc : UInt64) (big : prealloc.toNat > 1000) :
    create a prealloc = some (.returned .null (start prealloc.toNat)) := by
  rw [guard_eq,decide_eq_true big]
  rfl

private def afterMalloc (a : Allocator) (n slots bytes : Nat) (ptr : Value) :=
  (do
    let w ← convertValue .bit "RsWorkspace *" ptr
    return Flow.next (allocated n slots bytes w)).bind fun
      | .next s => sequence a s (tailOf rsWorkspaceAlloc 5)
      | .returned v s => some (.returned v s)

private def wordSlots (n : Nat) := (15 + n % 2^32) % 2^32
private def wordBytes (a : Allocator) (slots : Nat) :=
  (a.header + ((slots % 2^64) * 520) % 2^64) % 2^64

private theorem request (a : Allocator) (n : Nat) :
    let slots := wordSlots n
    let bytes := wordBytes a slots
    let size := (bytes + 0) % 2^64
    afterGuard a n false =
      afterMalloc a n slots bytes (if a.malloc size then .base size else .null) := by
  rfl

def Allocator.fits (a : Allocator) := a.header + 1015 * 520 < 2^64

theorem create_eq (a : Allocator) (fits : a.fits) (prealloc : UInt64)
    (ok : prealloc.toNat ≤ 1000) :
    let n := prealloc.toNat
    let slots := 15 + n
    let bytes := a.header + slots * 520
    create a prealloc =
      if a.malloc bytes then some (.returned (.base bytes)
        {allocated n slots bytes (.base bytes) with fields := initialFields slots})
      else some (.returned .null (allocated n slots bytes .null)) := by
  intro n slots bytes
  unfold Allocator.fits at fits
  have small : n ≤ 1000 := ok
  have room : slots ≤ 1015 := by unfold slots; omega
  have count : wordSlots n = slots := by
    unfold wordSlots slots
    rw [Nat.mod_eq_of_lt (by omega : n < 2^32), Nat.mod_eq_of_lt (by omega)]
  have len : wordBytes a slots = bytes := by
    unfold wordBytes bytes
    rw [Nat.mod_eq_of_lt (by omega : slots < 2^64),Nat.mod_eq_of_lt (by omega : slots * 520 < 2^64),
      Nat.mod_eq_of_lt (by omega)]
  have size : (bytes + 0) % 2^64 = bytes := Nat.mod_eq_of_lt (by unfold bytes; omega)
  rw [guard_eq,decide_eq_false (by omega : ¬prealloc.toNat > 1000),request]
  dsimp only
  rw [count,len,size]
  cases a.malloc bytes <;> rfl

end RegScript.CSource.Workspace
