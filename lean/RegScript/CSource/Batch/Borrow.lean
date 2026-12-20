import RegScript.CSource.Physical.Shared

namespace RegScript.CSource.Physical
open BatchCursor ResidentRegisters

variable {ctx : Invocation}

/-- A bank argument borrows its payload before batch_argument stores
the new age. The pointer refers to the current machine's allocation. -/
def Machine.borrow (s : Machine ctx) (m : BankMemmove.Memory) (id age : Nat) :=
  s.cells.peekSpan {ctx.backing with mem := m} ctx.bankBytes s.table id age

def Machine.saveAge (s : Machine ctx) (o : Order) (m : BankMemmove.Memory)
    (i : Nat) (v : UInt32) : CellWrite.Memory Unit :=
  {s.memory m with byte := BatchCursor.put o (s.memory m).byte ctx.backing.origin i v}

/-- The actual four-byte cursor write cannot change any byte read
through a saved bank pointer. This also covers an empty payload. -/
theorem Machine.borrow_saved (s : Machine ctx) (o : Order) (m : BankMemmove.Memory)
    {i : Nat} (live : i < ctx.backing.slots) {id age : Nat} {span : CellWrite.Span}
    (hit : s.borrow m id age = some span) :
    let next := s.saveAge o m i age.toUInt32
    span.valid next ∧ span.len ≤ 520 ∧ (span.bytes next).length = span.len ∧
      s.table.peek id age = some (span.bytes next) := by
  let b := {ctx.backing with mem := m}
  obtain ⟨short,ok⟩ := s.cells.peekSpan_valid b s.valid s.fits s.bound hit
  have read := s.cells.peek_eq b s.valid s.fits s.bound id age
  change s.cells.peekSpan b ctx.bankBytes s.table id age = some span at hit
  rw [File.peek,hit,Option.map_some] at read
  refine ⟨?_,short,?_,?_⟩
  · cases p : span.data <;> simp only [CellWrite.Span.valid,p] at ok ⊢ <;> exact ok
  · cases p : span.data <;> simp [CellWrite.Span.bytes,p,CellWrite.readBytes,CellWrite.Span.valid] at ok ⊢
    omega
  · rw [← read]
    cases selected : s.table.banks[id]? with
    | none => simp [File.peekSpan,selected] at hit
    | some d =>
      by_cases present : age < d.count
      · simp only [File.peekSpan,selected,bind,Option.bind_some,guard,present,if_true,pure] at hit
        cases hit
        congr 1
        simp only [bankSpan,CellWrite.Span.bytes,CellWrite.readBytes]
        apply List.map_congr_left
        intro j _
        symm
        apply put_outside o (s.memory m).byte ctx.backing.origin _ _ _ live
        simp only [inCursors,b,CellWrite.Pointer.add]
        omega
      · simp [File.peekSpan,selected,present,guard,failure] at hit

theorem Machine.borrow_miss (s : Machine ctx) (m : BankMemmove.Memory) {id age : Nat}
    (miss : s.borrow m id age = none) : s.table.peek id age = none := by
  rw [← s.cells.peek_eq {ctx.backing with mem := m} s.valid s.fits s.bound,File.peek]
  unfold Machine.borrow at miss
  rw [miss]; rfl

end RegScript.CSource.Physical
