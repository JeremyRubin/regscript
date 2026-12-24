import RegScript.CSource.Batch.Shared

namespace RegScript.CSource.BatchCursor
open Physical (Machine Invocation)
open CellWrite (Pointer)
variable {ctx : Invocation}

/-- A successful load updates just the selected word, also when the
following lookup in the bank is going to fail. -/
theorem load_inside {s t : Machine ctx} {selector n age : Nat}
    (moved : (Physical.moveCursor selector n).run s = some (age,t)) :
    let i := (selector-1)/2
    i < ctx.backing.slots ∧
    t.overlay t.cursorMemory = put s.order (s.overlay s.cursorMemory) ageOrigin i age.toUInt32 := by
  obtain ⟨live,_,_,rfl⟩ := Physical.moveCursor_step moved
  exact ⟨live,(s.put _ _ live _).symm⟩

/-- A routine may mutate banks. Publishing the resulting cursor words
cannot modify the *post-call* register file or bank bytes. -/
theorem replay_outside {s : Machine ctx} {q : Pointer}
    (away : ¬inCursors ageOrigin ctx.backing.slots q) :
    s.overlay s.cursorMemory q = (s.memory s.cursorMemory).byte q := if_neg away

theorem replay_bank (s : Machine ctx) (i : Nat) :
    s.overlay s.cursorMemory (ctx.backing.origin.add i) =
      (s.memory s.cursorMemory).byte (ctx.backing.origin.add i) := by
  apply replay_outside
  exact fun inside => separate_age ctx.backing.separated inside.1

theorem replay_overlay (s : Machine ctx) {i : Nat} (live : i < ctx.backing.slots) :
    get s.order (s.overlay s.cursorMemory) ageOrigin i =
      get s.order s.cursorMemory ageOrigin i := s.get _ _ live

end RegScript.CSource.BatchCursor
