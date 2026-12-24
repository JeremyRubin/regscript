import RegScript.CSource.Physical.Effects
import RegScript.CSource.Batch.Replay

namespace RegScript.CSource.Physical
open DeclaredBanks
open BatchCursor (ageOrigin)

variable {ctx : Invocation}

/-- After framing has resolved the selector and its bank, rs_cursor
checks the live count before publishing the new native word. -/
def checkedCursor (selector n count : Nat) (s : Machine ctx) : Option (Nat × Machine ctx) :=
  let i := (selector-1)/2
  if i < ctx.backing.slots then
    let next := cursorNext (BatchCursor.get s.order s.cursorMemory ageOrigin i) selector n
    if 0 ≤ next ∧ next < (count : Int) then
      let cursorMemory := BatchCursor.put s.order s.cursorMemory ageOrigin i next.toNat.toUInt32
      some (next.toNat,{s with cursorMemory})
    else none
  else none

private theorem countBound (s : Machine ctx) {id : Nat} {d : Descriptor}
    (found : s.table.banks[id]? = some d) : d.count ≤ 2^32 := by
  by_cases live : d.count - 1 < d.count
  · have hit : ∃ v, s.table.peek id (d.count-1) = some v := by
      simp [Table.peek,found,DeclaredBanks.peek,Descriptor.resident,live]
    obtain ⟨v,read⟩ := hit
    have bound := BatchCursor.peek_bound s.table s.valid id _ v read
    omega
  · omega

/-- Testing the physical age width during the move and the live bound
at its consumer gives exactly the combined C operation. A rejected
move cannot expose the intermediate cursor memory. -/
theorem moveCursor_live (s : Machine ctx) (selector n : Nat) {id : Nat} {d : Descriptor}
    (found : s.table.banks[id]? = some d) :
    ((moveCursor selector n).run s).filter (fun p => p.1 < d.count) =
      checkedCursor selector n d.count s := by
  have width : (moveCursor selector n).run s = checkedCursor selector n (2^32) s := rfl
  rw [width,checkedCursor,checkedCursor]
  dsimp only
  split
  · generalize cursorNext _ selector n = next
    have fits : (0 ≤ next ∧ next < (d.count : Int)) ↔
        (0 ≤ next ∧ next < (↑(2^32 : Nat) : Int)) ∧ next.toNat < d.count := by
      rw [show (↑(2^32 : Nat) : Int) = 2^32 from rfl,
        ReleaseMachine.live_age_word next d.count (countBound s found)]
      omega
    simp only [fits]
    split
    · rename_i ok
      simp only [ok,true_and,Option.filter_some,decide_eq_true_eq]
    · rename_i bad
      simp only [bad,false_and,if_false]
      rfl
  · rfl

/-- Bank reads and CALL/BATCH arguments use the same table lookup.
The continuation includes the copy and any debit after the peek. -/
theorem moveCursor_peek (s : Machine ctx) (selector n : Nat) {id : Nat} {d : Descriptor}
    (found : s.table.banks[id]? = some d) (k : Bytes → Machine ctx → Option α) :
    (do let (age,t) ← (moveCursor selector n).run s
        k (← t.table.peek id age) t) =
    (do let (age,t) ← checkedCursor selector n d.count s
        k (← t.table.peek id age) t) := by
  rw [← moveCursor_live s selector n found]
  cases moved : (moveCursor selector n).run s with
  | none => rfl
  | some pair =>
    obtain ⟨age,t⟩ := pair
    obtain ⟨_,_,_,rfl⟩ := moveCursor_step moved
    by_cases live : age < d.count
    · simp [Option.filter_some,live]
    · simp [Option.filter_some,live,Table.peek,found,DeclaredBanks.peek,Descriptor.resident]

/-- A BWRITE checks the resolved age against the count before reading
the source register. The combined C cursor already made that check. -/
theorem moveCursor_write (s : Machine ctx) (selector n : Nat) {id : Nat} {d : Descriptor}
    (found : s.table.banks[id]? = some d) (k : Nat → Machine ctx → Option α) :
    (do let (age,t) ← (moveCursor selector n).run s
        guard (age < d.count)
        k age t) =
    (do let (age,t) ← checkedCursor selector n d.count s
        k age t) := by
  rw [← moveCursor_live s selector n found]
  cases (moveCursor selector n).run s with
  | none => rfl
  | some pair =>
    obtain ⟨age,t⟩ := pair
    by_cases live : age < d.count <;> simp [Option.filter_some,live,guard,failure]

end RegScript.CSource.Physical
