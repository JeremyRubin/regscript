import RegScript.Nano.Storage.CursorState
import RegScript.Nano.Site.Located

namespace RegScript.NanoBase.WalkSite
open CursorState OperandFrame TapeWalk TapeRefinement

def ordinalValue (p : Pins n m) (f : Frame m) (j : Nat) :=
  if h : j<RoutineDepth.repeatLimit then number f (p.loopIndex ⟨j,h⟩).pin else 0

private theorem lookup {p : Pins n m} {f : Frame m} {refs : Ordinals m} {os : List Nat}
    (h : Bindings p refs os f) (j : Nat) (slot : Layout 8 m) (v : Nat)
    (ref_ : refs[j]?=some (.index slot)) (val_ : os[j]?=some v) : number f slot.pin=v := by
  induction h generalizing j with
  | nil => simp at ref_
  | @cons s ord _ _ _ _ _ bound code _ ih =>
    cases j with
    | zero =>
      cases ref_;cases val_
      exact number_of _ _ _ bound (congrFun code)
    | succ j => exact ih j ref_ val_

/-- The ordered physical cursor stack reads the release repeat ordinals
from outermost to innermost, as required by the signature-site walk. -/
theorem ordinalSlots {p : Pins n m} {f : Frame m} {refs : Ordinals m} {os : List Nat}
    (h : Bindings p refs os f) (order : Ordered p refs) :
    Native.Layout.Slots (ordinalValue p f) 0 os.reverse := by
  intro j v got
  have osRoom : j<os.length := by simpa using (List.getElem?_eq_some_iff.mp got).1
  have refRoom := h.length.symm ▸ osRoom
  obtain ⟨room,same⟩ := order j refRoom
  rw [List.getElem?_reverse osRoom] at got
  rw [List.getElem?_reverse refRoom,h.length] at same
  simpa only [Nat.zero_add,ordinalValue,dif_pos room] using lookup h _ _ v same got

end RegScript.NanoBase.WalkSite
