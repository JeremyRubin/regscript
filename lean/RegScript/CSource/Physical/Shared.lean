import RegScript.CSource.Physical.Effects

namespace RegScript.CSource.Physical
open BatchCursor CellWrite
variable {ctx : Invocation}

/-- The reservation fixes the block, base and size. Cursor contents
come from the current replay, even after a callee has changed banks. -/
def Machine.memory (s : Machine ctx) (mem : BankMemmove.Memory) : CellWrite.Memory Unit :=
  s.cells.shared {ctx.backing with mem} ctx.bankBytes s.table.arena

theorem Machine.cursor_byte (s : Machine ctx) (mem : BankMemmove.Memory) (q : Pointer)
    (inside : inCursors ctx.backing.origin ctx.backing.slots q) :
    (s.memory mem).byte q = mem q := by
  unfold inCursors at inside
  simp only [Machine.memory,ResidentRegisters.File.shared,Storage.withBank]
  rw [if_pos (by omega),if_neg (by omega)]

theorem Machine.outside (s : Machine ctx) (m n : BankMemmove.Memory) (q : Pointer)
    (away : ¬ inCursors ctx.backing.origin ctx.backing.slots q) :
    (s.memory m).byte q = (s.memory n).byte q := by
  unfold inCursors at away
  simp only [Machine.memory,ResidentRegisters.File.shared,Storage.withBank]
  split
  · rw [if_pos (by omega),if_pos (by omega)]
  · rfl

theorem Machine.get (s : Machine ctx) (o : Order) (m : BankMemmove.Memory)
    {i : Nat} (live : i < ctx.backing.slots) :
    BatchCursor.get o (s.memory m).byte ctx.backing.origin i =
      BatchCursor.get o m ctx.backing.origin i :=
  get_inside o _ live (s.cursor_byte m)

theorem Machine.put (s : Machine ctx) (o : Order) (m : BankMemmove.Memory)
    {i : Nat} (live : i < ctx.backing.slots) (v : UInt32) :
    BatchCursor.put o (s.memory m).byte ctx.backing.origin i v =
      (s.memory (BatchCursor.put o m ctx.backing.origin i v)).byte := by
  funext q
  by_cases inside : inCursors ctx.backing.origin ctx.backing.slots q
  · rw [s.cursor_byte _ q inside]
    simp only [BatchCursor.put,s.cursor_byte m q inside]
  · rw [put_outside _ _ _ _ _ _ live q inside]
    exact s.outside _ _ q inside

theorem Machine.reset (s : Machine ctx) (m : BankMemmove.Memory)
    {n : Nat} (fits : n ≤ ctx.backing.slots) :
    BatchCursor.reset (s.memory m).byte ctx.backing.origin n =
      (s.memory (BatchCursor.reset m ctx.backing.origin n)).byte := by
  funext q
  by_cases inside : inCursors ctx.backing.origin ctx.backing.slots q
  · rw [s.cursor_byte _ q inside]
    simp only [BatchCursor.reset,s.cursor_byte m q inside]
  · rw [reset_outside _ _ _ _ fits q inside]
    exact s.outside _ _ q inside

theorem Machine.refresh (s u : Machine ctx) (mem : BankMemmove.Memory) :
    (u.memory (s.memory mem).byte).byte = (u.memory mem).byte := by
  funext q
  by_cases inside : inCursors ctx.backing.origin ctx.backing.slots q
  · rw [u.cursor_byte _ q inside,u.cursor_byte _ q inside,s.cursor_byte _ q inside]
  · exact u.outside _ _ q inside

end RegScript.CSource.Physical
