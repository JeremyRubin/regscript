import RegScript.ReleaseSliceFields

namespace RegScript.ReleaseSliceFields

/-- The operand span of a policy instruction includes its kind byte. -/
def instruction (header : UInt8) (args : Bytes) : Option Fields := do
  if header.toNat / 16 = 3 then return ← decode .short args
  guard (header.toNat / 16 = 11)
  let kind :: raw := args | none
  decode (← policyForm kind) raw

/-- Ordinals are innermost first. Both scalar and program offsets count
in the units of the slice, before conversion to a byte or bit address. -/
def Fields.offset (fields : Fields) (ord : Option Nat) : Option Nat := do
  if fields.indexed then return fields.start + (← ord) * fields.length
  return fields.start

def programRead (header : UInt8) (args : Bytes) (ord : Option Nat) : Option (Nat × Nat) := do
  let fields ← instruction header args
  guard (fields.program && 1 ≤ fields.length && fields.length ≤ 520)
  return (← fields.offset ord,fields.length)

/-- A PROGRAM operand never takes padding, even in the short form. -/
theorem program_shape (form : Form) (raw : Bytes) (fields : Fields)
    (read : decode form raw = some fields) (program : fields.program = true) :
    fields.bytes = true ∧ fields.width = fields.length := by
  unfold decode at read
  split at read
  · rename_i f s n
    simp only [bind,Option.bind_eq_some_iff] at read
    obtain ⟨_,_,hit⟩ := read
    cases hit
    change (true && (f == 0x8f || f == 0xcf)) = true at program
    simp at program
    rcases program with rfl | rfl <;> exact ⟨rfl,rfl⟩
  · simp [Option.bind_eq_some_iff] at read
    obtain ⟨_,rfl⟩ := read
    contradiction
  · simp [Option.bind_eq_some_iff] at read
    obtain ⟨_,rfl⟩ := read
    exact ⟨rfl,rfl⟩
  · contradiction

end RegScript.ReleaseSliceFields
