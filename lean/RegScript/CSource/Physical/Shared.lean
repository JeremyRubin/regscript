import RegScript.CSource.Physical.Effects

namespace RegScript.CSource.Physical
open BatchCursor CellWrite
variable {ctx : Invocation}

/-- The reservation fixes the block, base and size. Cursor contents
come from the current replay, even after a callee has changed banks. -/
def Machine.memory (s : Machine ctx) (mem : BankMemmove.Memory) : CellWrite.Memory Unit :=
  s.cells.shared {ctx.backing with mem} ctx.bankBytes s.table.arena

/-- Cursors are a separate workspace field. Replacing age memory does
not change any address observable through the register and bank view. -/
theorem Machine.memory_stable (s : Machine ctx) (m n : BankMemmove.Memory) :
    s.memory m = s.memory n := by
  have same : (s.memory m).byte = (s.memory n).byte := by
    funext q
    simp only [Machine.memory,ResidentRegisters.File.shared,Storage.withBank]
    split
    · rw [if_pos (by omega),if_pos (by omega)]
    · rfl
  exact congrArg (fun byte => {s.memory m with byte}) same

def Machine.overlay (s : Machine ctx) (mem : BankMemmove.Memory) : BankMemmove.Memory :=
  fun q => if q.block = ageOrigin.block ∧ ageOrigin.offset ≤ q.offset ∧
      q.offset < ageOrigin.offset + 4*ctx.backing.slots then mem q else (s.memory mem).byte q

theorem Machine.cursor_byte (s : Machine ctx) (mem : BankMemmove.Memory) (q : Pointer)
    (inside : inCursors ageOrigin ctx.backing.slots q) :
    s.overlay mem q = mem q := if_pos inside

theorem Machine.outside (s : Machine ctx) (m n : BankMemmove.Memory) (q : Pointer)
    (away : ¬ inCursors ageOrigin ctx.backing.slots q) :
    s.overlay m q = s.overlay n q := by
  unfold inCursors at away
  simp only [Machine.overlay,if_neg away,s.memory_stable m n]

theorem Machine.get (s : Machine ctx) (o : Order) (m : BankMemmove.Memory)
    {i : Nat} (live : i < ctx.backing.slots) :
    BatchCursor.get o (s.overlay m) ageOrigin i =
      BatchCursor.get o m ageOrigin i :=
  get_inside o _ live (s.cursor_byte m)

theorem Machine.put (s : Machine ctx) (o : Order) (m : BankMemmove.Memory)
    {i : Nat} (live : i < ctx.backing.slots) (v : UInt32) :
    BatchCursor.put o (s.overlay m) ageOrigin i v =
      s.overlay (BatchCursor.put o m ageOrigin i v) := by
  funext q
  by_cases inside : inCursors ageOrigin ctx.backing.slots q
  · rw [s.cursor_byte _ q inside]
    simp only [BatchCursor.put,s.cursor_byte m q inside]
  · rw [put_outside _ _ _ _ _ _ live q inside]
    exact s.outside _ _ q inside

theorem Machine.reset (s : Machine ctx) (m : BankMemmove.Memory)
    {n : Nat} (fits : n ≤ ctx.backing.slots) :
    BatchCursor.reset (s.overlay m) ageOrigin n =
      s.overlay (BatchCursor.reset m ageOrigin n) := by
  funext q
  by_cases inside : inCursors ageOrigin ctx.backing.slots q
  · rw [s.cursor_byte _ q inside]
    simp only [BatchCursor.reset,s.cursor_byte m q inside]
  · rw [reset_outside _ _ _ _ fits q inside]
    exact s.outside _ _ q inside

theorem Machine.refresh (s u : Machine ctx) (mem : BankMemmove.Memory) :
    u.overlay (s.overlay mem) = u.overlay mem := by
  funext q
  by_cases inside : inCursors ageOrigin ctx.backing.slots q
  · rw [u.cursor_byte _ q inside,u.cursor_byte _ q inside,s.cursor_byte _ q inside]
  · exact u.outside _ _ q inside

end RegScript.CSource.Physical
