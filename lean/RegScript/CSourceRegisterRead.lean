import RegScript.CSourceWrite

namespace RegScript.CSource.Operand
open CellWrite VM

/-- A register result keeps the C pointer and its captured length. Other
operands borrow the constant tables or the current instruction's ordinal. -/
inductive Borrow where
  | cell (span : CellWrite.Span)
  | array (data : Bytes) (offset count : Nat)

def Borrow.bytes (m : Memory σ) : Borrow → Bytes
  | .cell s => s.bytes m
  | .array data offset count => (data.drop offset).take count

def Borrow.valid (m : Memory σ) : Borrow → Prop
  | .cell s => s.valid m
  | .array data offset count => offset + count ≤ data.length

set_option maxRecDepth 4096 in
theorem read_source : ∃ size32,
    cTree! "memory.c" "read_cell" [] = RestrictedC.readCellTree RestrictedC.externalCell size32 := by
  first | exact ⟨false,rfl⟩ | exact ⟨true,rfl⟩

abbrev Fetch (σ : Type) := Memory σ → Pointer → Nat → Option Borrow

def readCell (f : Fetch σ) (l : Layout) (m : Memory σ) (i : Nat) : Option Borrow :=
  let p := l.ptr i
  let n := (m.length i).toNat
  if RestrictedC.externalCell.eval n l.width then f m p n
  else some (.cell ⟨some p, n⟩)

end RegScript.CSource.Operand
