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

structure Body (α : Type) (decl : String) (render : α → String) where
  code : α
  source_eq : decl = render code

private def readText (strict : Bool) :=
  "static _Bool read_cell(Machine *m, unsigned int slot, RsSpan *out) {\n" ++
  "    RsWorkspace *w = m->w;\n" ++
  "    const uint8_t *data = cell_is_resident(w, slot) ? w->payload + slot * w->cell_width : w->overflow[slot - w->resident_slots];\n" ++
  "    size_t len = w->length[slot];\n    if (len " ++ (if strict then ">" else ">=") ++
  " w->cell_width)\n        return w->external->fetch(m, data, len, out);\n" ++
  "    *out = (RsSpan){data, len};\n    return 1;\n}"

def readBody : Body Bool (cMemoryFunction! "read_cell") readText :=
  ⟨true, by decide +kernel⟩

abbrev Fetch (σ : Type) := Memory σ → Pointer → Nat → Option Borrow

def readCell (f : Fetch σ) (l : Layout) (m : Memory σ) (i : Nat) : Option Borrow :=
  let p := l.ptr i
  let n := (m.length i).toNat
  if (if readBody.code then n > l.width else n ≥ l.width) then f m p n
  else some (.cell ⟨some p, n⟩)

end RegScript.CSource.Operand
