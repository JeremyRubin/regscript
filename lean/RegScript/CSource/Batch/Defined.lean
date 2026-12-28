import RegScript.CSource.Physical.Cursor

namespace RegScript.CSource.BatchCursor
open Physical (Invocation Machine)
variable {ctx : Invocation}

private def readByte (m : Machine ctx) (slot i : Nat) : Option UInt8 :=
  let p := ageOrigin.add (4*slot + offset m.order i)
  if p.block = ageOrigin.block ∧ ageOrigin.offset ≤ p.offset ∧
      p.offset < ageOrigin.offset + 4*ctx.backing.slots then some (m.cursorMemory p)
  else none

private def nextAge (m : Machine ctx) (slot selector n : Nat) : Option Int := do
  if selector % 2 = 1 then
    let previous := word (← readByte m slot 0) (← readByte m slot 1)
      (← readByte m slot 2) (← readByte m slot 3)
    return Physical.cursorNext previous selector n
  else return n

private theorem nextAge_eq (m : Machine ctx) (selector n : Nat) {slot : Nat}
    (live : slot < ctx.backing.slots) :
    nextAge m slot selector n =
      some (Physical.cursorNext (get m.order m.cursorMemory ageOrigin slot) selector n) := by
  have read (i : Nat) (hi : i < 4) :
      readByte m slot i = some (m.cursorMemory (ageOrigin.add (4*slot + offset m.order i))) :=
    if_pos (cursor_byte m.order ageOrigin live hi)
  rw [nextAge]
  split
  · rw [read 0 (by decide),read 1 (by decide),read 2 (by decide),read 3 (by decide)]
    rfl
  · rename_i absolute
    rw [Physical.cursorNext,if_neg absolute]
    rfl

/-- The outer option checks the addressed bytes. The inner option is
the cursor effect after selector framing and before the bank lookup.
Only a relative move reads the old word. The store checks the whole
four-byte destination before changing any byte. -/
def checkedMove (selector n : Nat) (m : Machine ctx) : Option (Option (Nat × Machine ctx)) := do
  let slot := (selector-1)/2
  if slot ≥ ctx.backing.slots then return none
  let next ← nextAge m slot selector n
  if 0 ≤ next ∧ next < 2^32 then
    guard (4*slot + 4 ≤ 4*ctx.backing.slots)
    let cursorMemory := put m.order m.cursorMemory ageOrigin slot next.toNat.toUInt32
    return some (next.toNat,{m with cursorMemory})
  else return none

theorem move_defined (selector n : Nat) (m : Machine ctx) :
    checkedMove selector n m = some ((Physical.moveCursor selector n).run m) := by
  have step : (Physical.moveCursor selector n).run m =
      Physical.checkedCursor selector n (2^32) m := rfl
  rw [checkedMove,step,Physical.checkedCursor]
  by_cases live : (selector-1)/2 < ctx.backing.slots
  · have fits : 4*((selector-1)/2) + 4 ≤ 4*ctx.backing.slots := by omega
    simp only [live,Nat.not_le_of_gt live,↓reduceIte,nextAge_eq m selector n live,
      bind,Option.bind_some,guard,fits,pure]
    generalize Physical.cursorNext _ selector n = next
    rw [show (↑(2^32 : Nat) : Int) = 2^32 from rfl]
    split <;> rfl
  · simp [live, Nat.le_of_not_gt live]

end RegScript.CSource.BatchCursor
