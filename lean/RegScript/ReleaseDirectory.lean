import RegScript.Header

namespace RegScript.ReleaseDirectory

abbrev Wire := List Compute.Byte
abbrev Bytes := List UInt8

structure Bank where
  offset : Nat
  capacity : Nat
  width : Nat
  stride : Nat
deriving DecidableEq, Repr

structure Directory where
  header : Compute.Header
  banks : List Bank
  bankBytes : Nat
  routines : List Bytes
  main : Bytes
deriving DecidableEq, Repr

def Bank.variable (b : Bank) : Bool := b.width != b.stride

abbrev Read := Wire → Option (Nat × Wire)
abbrev Place := Nat → Nat → Nat → Option Bank

/-- Account the full arena for each declared slot, including the length word
of a variable-width slot. Offset zero is the base of the bank allocation. -/
def place (used code cap : Nat) : Option Bank := do
  guard (0 < code ∧ code ≤ 1040 ∧ 0 < cap)
  let width := if code ≤ 520 then code else code - 520
  let stride := if code ≤ 520 then width else width + 2
  guard (used + cap * stride ≤ 520000)
  return ⟨used, cap, width, stride⟩

def bankTable (read : Read) (make : Place) :
    Nat → Nat → Wire → Option (List Bank × Nat × Wire)
  | 0, used, wire => some ([], used, wire)
  | count+1, used, wire => do
    let (code, wire) ← read wire
    let (cap, wire) ← read wire
    let bank ← make used code cap
    let (banks, endOffset, rest) ← bankTable read make count (used + cap*bank.stride) wire
    return (bank :: banks, endOffset, rest)

def lengths (read : Read) : Nat → Wire → Option (List Nat × Wire)
  | 0, wire => some ([], wire)
  | count+1, wire => do
    let (n, wire) ← read wire
    let (sizes, rest) ← lengths read count wire
    return (n :: sizes, rest)

def bytes (bs : Wire) : Bytes := bs.map UInt8.ofFin

def inheritBody (size : Nat) (previous : Option α) (fresh : α) :=
  if size = 0 then previous else some fresh

/-- The directory describes contiguous code slices in declaration order.
All bytes after the last slice belong to main. -/
def splitBodies (sizes : List Nat) (wire : Wire) (previous : Option Bytes := none) : Option (List Bytes × Bytes) :=
  match sizes with
  | [] => some ([], bytes wire)
  | n :: sizes => do
    guard (n ≤ wire.length)
    let body ← inheritBody n previous (bytes (wire.take n))
    let (defs, main) ← splitBodies sizes (wire.drop n) (some body)
    return (body :: defs, main)

def layout (wire : Wire) : Option (Directory × Nat) := do
  let (header, wire) ← Compute.readHeader wire
  let (banks, used, wire) ← bankTable Header.readU32 place header.banks 0 wire
  let (count, wire) ← Header.readU32 wire
  guard (count ≤ 255)
  let (sizes, wire) ← lengths Header.readU32 count wire
  let (routines, main) ← splitBodies sizes wire
  return (⟨header, banks, used, routines, main⟩, header.banks + count)

def parse (program : Bytes) := layout (program.map UInt8.toFin)

structure Scanned (α : Type) where
  directory : Directory
  summaries : List α
  remaining : Nat
deriving Repr

/-- Directory admission is observable only when the bank charge, routine
charge and every definition scan succeed. The remaining ticks belong to main. -/
def admit (scan : Bytes → Option α) (budget : Nat) (program : Bytes) : Option (Scanned α) := do
  let (d, charge) ← parse program
  guard (charge ≤ budget)
  let summaries ← d.routines.mapM scan
  return ⟨d, summaries, budget - charge⟩

end RegScript.ReleaseDirectory
