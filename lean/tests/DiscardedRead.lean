import RegScript.CSource.Clang.Access
import RegScript.CSource.Fault.Readers
import RegScript.CSource.Fault.Execute

/-! Run this in the mutation test's scratch tree. Clang sees the added
initializer masked out of the return value. Readers.program retains the release declaration. -/
open RegScript RegScript.CSource RegScript.CSource.Fault
open RestrictedC.Verifier (Expr Program)

def current := cPrograms! "verify.c" ["rs_peek"]

namespace DiscardedRead

def reader : Address := ⟨⟨1,0⟩,0,24,0⟩
def parameter : Address := ⟨⟨2,0⟩,0,8,0⟩
def ignored : Address := ⟨⟨3,0⟩,0,1,0⟩

/-- Two initialized payload bytes, a reader at position zero and
uninitialized storage for the argument and ignored local. -/
def initial (n : Nat) : State Unit := ⟨{
    live := (· < 4)
    capacity := fun | 0 => 2 | 1 => 24 | 2 => 8 | _ => 1
    base := fun b => (b+1)*256
    byte := fun p => match p.block,p.offset with
      | 0,0 => 11
      | 0,1 => 22
      | 1,0 => 1
      | 1,8 => n.toUInt8
      | _,_ => 0
    initialized := fun p => p.block < 2
    writable := fun p => p.block != 0 }, ()⟩

/-- LP64 layout with symbolic pointer encodings for the two objects. -/
def abi (n : Nat) : ABI where
  layout
    | "uint8_t" | "const uint8_t" => some ⟨1,1⟩
    | "size_t" | "Reader *" | "const uint8_t *" => some ⟨8,8⟩
    | "RsSpan" => some ⟨16,8⟩
    | _ => none
  member _ name _ := match name with
    | "bytes" => some (⟨24,8⟩,0,1)
    | "pos" => some (⟨24,8⟩,16,2)
    | "data" => some (⟨16,8⟩,0,3)
    | _ => none
  encode
    | "Reader *", .ptr (some _) => some (2 :: List.replicate 7 0)
    | "size_t", .num x => some (x.toNat.toUInt8 :: List.replicate 7 0)
    | "uint8_t", .num x => some [x.toNat.toUInt8]
    | _,_ => none
  decode
    | "Reader *", 2::_ => some (.ptr (some reader))
    | "const uint8_t *", 1::_ => some (.ptr (some ⟨⟨0,0⟩,0,n,0⟩))
    | "size_t", x::_ | "uint8_t", [x] => some (.num x.toNat)
    | _,_ => none
  pointee := fun _ => none
  fieldOffset := fun _ _ => none
  enum := fun _ => none
  maxAlign := 16

def machine (n : Nat) : Runtime Unit where
  abi := abi n
  lookup _ param name := match param,name with
    | true,"r" => some parameter
    | false,"ignored" => some ignored
    | _,_ => none
  reserve := fun b s => match b.name with
    | "r" => some (parameter,s)
    | "ignored" => some (ignored,s)
    | _ => none
  frame := fun _ => some
  enter := some
  leave := some
  constant := fun _ _ _ => none
  temporary := fun _ _ => none
  allocate := fun _ _ => none
  callback := fun _ _ _ => none

def check (n : Nat) (p : Program) : Option (Int × UInt8 × UInt8) := do
  let (.num b,s) ← (machine n).invoke (fun _ _ => none) 2 1 p
    [.ptr (some reader)] (initial n) | none
  return (b,s.memory.byte ⟨1,16⟩,s.memory.byte ignored.ptr)

set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

example : Clang.Access.checked current[0].program = true := by decide +kernel
example : check 1 (Readers.program false) = some (11,0,0) := by decide +kernel
example : check 1 (Readers.program true) = some (11,1,0) := by decide +kernel
example : check 2 current[0].program = some (11,0,22) := by decide +kernel
example : check 1 current[0].program = none := by decide +kernel

def discarded (e : Expr) :=
  ((machine 1).control (fun _ _ _ => none) |>.run 1 (.eval e) (initial 1)).isSome

def divZero := Expr.op "/" "int" (.num 1) (.num 0)
example : discarded divZero = false := by decide +kernel
example : discarded (.op "&&" "int" .no divZero) = true := by decide +kernel
example : discarded (.op "||" "int" .no divZero) = false := by decide +kernel
example : discarded (.cond "int" .yes (.num 1) divZero) = true := by decide +kernel
example : discarded (.load (.unary "*" "uint8_t" .null)) = false := by decide +kernel
example : discarded (.op "+" "int" (.num 2147483647) (.num 1)) = false := by decide +kernel

end DiscardedRead
