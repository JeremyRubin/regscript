import RegScript.Nano.Control.Link
import RegScript.Nano.Storage.PinStore

namespace RegScript.NanoBase

structure PinRegion (n : Nat) where
  start : Nat
  size : Nat

namespace PinRegion

def contains (r : PinRegion n) (i : Fin n) : Prop := r.start ≤ i.val ∧ i.val < r.start+r.size

def pin (i : Fin n) : PinRegion n := ⟨i.val,1⟩

def layout (l : Layout k n) : PinRegion n :=
  match l.offset with
  | some start => ⟨start,k⟩
  | none => ⟨0,n⟩

theorem contains_self (i : Fin n) : (pin i).contains i := by simp [pin,contains]

theorem contains_of_local {l : Layout k n} {i : Fin n} {j : Fin k} (h : l.localPin i=some j) :
    (layout l).contains i := by
  cases off : l.offset with
  | none => simp [layout,off,contains,i.isLt]
  | some start =>
    have loc := l.at_offset start off j
    rw [l.pin_read i j h] at loc
    simp [layout,off,contains,loc,j.isLt]

theorem local_none {l : Layout k n} {i : Fin n} (h : ¬(layout l).contains i) : l.localPin i=none := by
  cases loc : l.localPin i with
  | none => rfl
  | some j => exact False.elim (h (contains_of_local loc))

private def install (f : Frame n) : List (PinRegion n) → PinStore n → PinStore n
  | [],s => s
  | r::rs,s => install f rs (s.writeRange r.start r.size f)

private theorem install_eq (f : Frame n) (rs : List (PinRegion n)) (s : PinStore n) (i : Fin n)
    (outside : (∀ r ∈ rs, ¬r.contains i) → s.read i = f i) : (install f rs s).read i = f i := by
  induction rs generalizing s with
  | nil => exact outside (by simp)
  | cons r rs ih =>
    apply ih
    intro miss
    rw [PinStore.writeRange_eq]
    split
    · rfl
    · rename_i off
      apply outside
      rw [List.forall_mem_cons]; exact ⟨off,miss⟩

def update (f : Frame n) (rs : List (PinRegion n)) (s : PinStore n) := install f rs s

theorem update_eq (f : Frame n) (rs : List (PinRegion n)) (s : PinStore n)
    (outside : ∀ i, (∀ r ∈ rs, ¬r.contains i) → f i=s.read i) : (update f rs s).read = f := by
  funext i;apply install_eq;intro miss;exact (outside i miss).symm

end PinRegion
end RegScript.NanoBase
