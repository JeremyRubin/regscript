import RegScript.Header

namespace RegScript.ReleaseDirectory

abbrev Wire := List Compute.Byte
abbrev Bytes := List UInt8

structure Bank where
  offset : Nat
  capacity : Nat
  widthWord : Nat
  stride : Nat
  cursorCount : Nat
deriving DecidableEq, Repr

/-- Main starts after the stored bodies. A zero length inherits the
previous body's address, including through a chain of aliases. -/
def positions (pc : Nat) (sizes : List Nat) (previous : Nat := 0) : Nat × List Nat :=
  match sizes with
  | [] => (pc,[])
  | n::ns =>
    let start := if n = 0 then previous else pc
    let (main,rest) := positions (pc+n) ns start
    (main,start::rest)

structure Directory where
  header : Compute.Header
  banks : List Bank
  bankBytes : Nat
  routines : List Bytes
  main : Bytes
  starts : Nat × List Nat
  arities : List Nat
  returns : List Nat
deriving DecidableEq, Repr

/-- The directory machine keeps the fill bit alongside the ten width bits. -/
def Bank.width (b : Bank) := b.widthWord % 1024
def Bank.array (b : Bank) := b.widthWord.testBit 10
def Bank.count (b : Bank) := if b.array then b.capacity else 0
def Bank.variable (b : Bank) : Bool := b.width != b.stride

/-- Cursor numbers run consecutively across the explicit memory descriptors. -/
def Directory.cursorBanks (d : Directory) : Bytes :=
  d.banks.zipIdx.flatMap fun (b,id) => List.replicate b.cursorCount id.toUInt8

def Bank.zeroValue (b : Bank) : Bytes := if b.variable then [] else List.replicate b.width 0

def Bank.initialValues (b : Bank) := List.replicate b.count b.zeroValue

abbrev Read := Wire → Option (Nat × Wire)
abbrev Place := Nat → Nat → Nat → Option Bank

/-- Account the full arena for each declared slot, including the length word
of a variable-width slot. Offset zero is the base of the bank allocation. -/
def placeBank (used code cap : Nat) (array : Bool) : Option Bank := do
  guard (0 < code ∧ code ≤ 1040 ∧ 0 < cap)
  let width := if code ≤ 520 then code else code - 520
  let stride := if code ≤ 520 then width else width + 2
  guard (used + cap * stride ≤ 520000)
  return ⟨used, cap, width + (if array then 1024 else 0), stride, 0⟩

def place (used code cap : Nat) : Option Bank :=
  let base := code % 4096
  (placeBank used (if base ≥ 2048 then base-2048 else base) cap (base ≥ 2048)).map
    fun b => {b with cursorCount := code / 4096}

def bankTable (read : Read) (make : Place) :
    Nat → Nat → Wire → Option (List Bank × Nat × Wire)
  | 0, used, wire => some ([], used, wire)
  | count+1, used, wire => do
    let (code, wire) ← read wire
    let (cap, wire) ← read wire
    let bank ← make used code cap
    let (banks, endOffset, rest) ← bankTable read make count (used + cap*bank.stride) wire
    return (bank :: banks, endOffset, rest)

structure Descriptor where
  size : Nat
  arity : Nat
  returns : Nat
deriving DecidableEq, Repr

def octet : Read
  | [] => none
  | b::bs => some (b.val,bs)

/-- Only tag 15 has an extension. Prefix masks with fewer than fifteen
results must use the count form, including the empty result set. -/
def descriptor (word byte : σ → Option (Nat × σ)) (r : σ) : Option (Descriptor × σ) := do
  let (field,r) ← word r
  let size := field / 16
  let tag := field % 16
  if tag ≠ 15 then return (⟨size,tag,0⟩,r)
  let (ext,r) ← byte r
  let arity := ext % 16
  let count := ext / 16
  guard (count ≠ 0 ∨ arity = 15)
  if count ≠ 15 then return (⟨size,arity,2^count - 1⟩,r)
  let (lo,r) ← byte r
  let (hi,r) ← byte r
  let mask := lo + 256*hi
  guard (mask < 32768 ∧ (mask = 32767 ∨ mask &&& (mask+1) ≠ 0))
  return (⟨size,arity,mask⟩,r)

def lengths (read : Wire → Option (α × Wire)) : Nat → Wire → Option (List α × Wire)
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
  let total := wire.length
  let (header, wire) ← Compute.readHeader wire
  let (banks, used, wire) ← bankTable Header.readU32 place header.banks 0 wire
  let cursors := (banks.map Bank.cursorCount).sum
  guard (cursors ≤ 255)
  let (entries, wire) ← lengths (descriptor Header.readU32 octet) header.routines wire
  let sizes := entries.map Descriptor.size
  let (routines, main) ← splitBodies sizes wire
  return (⟨header, banks, used, routines, main, positions (total-wire.length) sizes,
    entries.map Descriptor.arity, entries.map Descriptor.returns⟩,
    header.banks + header.routines)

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
