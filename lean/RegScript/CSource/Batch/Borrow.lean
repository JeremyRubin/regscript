import RegScript.CSource.Physical.Shared

namespace RegScript.CSource.Physical
open BatchCursor ResidentRegisters

variable {ctx : Invocation}

/-- Bank pointers refer to the current machine's allocation. -/
def Machine.borrow (s : Machine ctx) (m : BankMemmove.Memory) (id age : Nat) :=
  s.cells.peekSpan {ctx.backing with mem := m} ctx.bankBytes s.table id age

/-- A successful cursor move precedes the peek. Reading the selected
bank through the reserved pointer yields exactly the same bytes after
the age store, including for an empty value. -/
theorem Machine.borrow_saved (s : Machine ctx) {t : Machine ctx} {selector n id age : Nat}
    (moved : (moveCursor selector n).run s = some (age,t)) {span : CellWrite.Span}
    (hit : s.borrow s.cursorMemory id age = some span) :
    let next := t.memory t.cursorMemory
    span.valid next ∧ span.len ≤ 520 ∧ (span.bytes next).length = span.len ∧
      t.table.peek id age = some (span.bytes next) := by
  obtain ⟨_,_,_,rfl⟩ := moveCursor_step moved
  let b := {ctx.backing with mem := s.cursorMemory}
  obtain ⟨short,ok⟩ := s.cells.peekSpan_valid b s.valid s.fits s.bound hit
  have read := s.cells.peek_eq b s.valid s.fits s.bound id age
  change s.cells.peekSpan b ctx.bankBytes s.table id age = some span at hit
  rw [File.peek,hit,Option.map_some] at read
  have length : (span.bytes (s.memory s.cursorMemory)).length = span.len := by
    change span.valid (s.memory s.cursorMemory) at ok
    cases p : span.data <;> simp [CellWrite.Span.bytes,p,CellWrite.readBytes,CellWrite.Span.valid] at ok ⊢
    omega
  change let next := s.memory (BatchCursor.put s.order s.cursorMemory ageOrigin
      ((selector-1)/2) age.toUInt32)
    span.valid next ∧ span.len ≤ 520 ∧ (span.bytes next).length = span.len ∧
      s.table.peek id age = some (span.bytes next)
  rw [s.memory_stable _ s.cursorMemory]
  exact ⟨ok,short,length,read.symm⟩

theorem Machine.borrow_miss (s : Machine ctx) (m : BankMemmove.Memory) {id age : Nat}
    (miss : s.borrow m id age = none) : s.table.peek id age = none := by
  rw [← s.cells.peek_eq {ctx.backing with mem := m} s.valid s.fits s.bound,File.peek]
  unfold Machine.borrow at miss
  rw [miss]; rfl

end RegScript.CSource.Physical
