import RegScript.NativeStore
import RegScript.CValueSegments

namespace RegScript.Native
open VM

/-- The group loop releases IDs in ascending physical order. A release
only overwrites a length word. Previously returned spans still observe
the same bytes until a destination write. -/
def Cells.releaseGroup (p : Cells) (ids : List Nat) := ids.foldl Cells.release p

private theorem releaseGroup_owns {p : Cells} {keep free : List Nat} (ids : List Nat)
    (h : p.Owns (ids ++ keep) free) :
    (p.releaseGroup ids).Owns keep (ids.reverse ++ free) := by
  induction ids generalizing p free with
  | nil => simpa [Cells.releaseGroup] using h
  | cons id ids ih =>
    simpa [Cells.releaseGroup, List.reverse_cons, List.append_assoc] using
      ih (Cells.release_owns h)

private theorem releaseGroup_length {p : Cells} (ids : List Nat) (i : Nat) (hi : i ∉ ids) :
    (p.releaseGroup ids).lengthAt i = p.lengthAt i := by
  induction ids generalizing p with
  | nil => rfl
  | cons id ids ih =>
    simp only [List.mem_cons, not_or] at hi
    change ((p.release id).releaseGroup ids).lengthAt i = _
    rw [ih hi.2]
    simp [Cells.release, Cells.setLength, hi.1]

namespace Store

def initial (lengthAt : Nat → Nat) (order : Nat → Nat) (value : Nat → Bytes) : Store :=
  ⟨⟨0, 65535, lengthAt⟩, 0, 0, order, value, fun _ => []⟩

theorem initial_valid (lengthAt order : Nat → Nat) (value : Nat → Bytes) :
    (initial lengthAt order value).Valid [] :=
  ⟨Cells.empty_owns lengthAt, by simp [initial, mainIds, altIds], by simp [initial]⟩

theorem initial_view (lengthAt order : Nat → Nat) (value : Nat → Bytes)
    (stream : Bytes) (work : Nat) :
    (initial lengthAt order value).view {stream, work} = ({stream, work} : Machine) := rfl

/-- The native segment selector consumes the newest k slots, and retains
their spans in the order in which the slots appear in the order array. -/
def groupIds (s : Store) (k : Nat) := (s.mainIds.take k).reverse

def dropGroup (s : Store) (k : Nat) : Store :=
  {s with mainCount := s.mainCount - k, cells := s.cells.releaseGroup (s.groupIds k)}

private theorem drop_range (n k : Nat) :
    (List.range n).reverse.drop k = (List.range (n-k)).reverse := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k => simp [List.range_succ, ih]

private theorem main_drop (s : Store) (k : Nat) :
    (s.dropGroup k).mainIds = s.mainIds.drop k := by
  change _ = ((List.range s.mainCount).reverse.map s.order).drop k
  rw [← List.map_drop, drop_range]
  rfl

theorem dropGroup_valid {s : Store} {free : List Nat} (h : s.Valid free) (k : Nat) :
    (s.dropGroup k).Valid ((s.groupIds k).reverse ++ free) := by
  have partition : s.mainIds.take k ++ (s.mainIds.drop k ++ s.altIds) = s.mainIds ++ s.altIds := by
    rw [← List.append_assoc, List.take_append_drop]
  have reorder : (s.groupIds k ++ (s.mainIds.drop k ++ s.altIds)).Perm (s.mainIds ++ s.altIds) := by
    rw [← partition]
    exact (List.reverse_perm _).append_right _
  have owned := Cells.perm_live h.owners reorder
  have separated := List.nodup_append.mp ((Cells.perm_live h.owners reorder).partition.symm.nodup List.nodup_range)
  have distinct := List.nodup_append.mp separated.1
  refine ⟨?_, ?_, h.named⟩
  · rw [main_drop]
    exact releaseGroup_owns _ owned
  · intro i mem
    rw [main_drop] at mem
    change i ∈ s.mainIds.drop k ++ s.altIds at mem
    have orig := reorder.subset (List.mem_append_right _ mem)
    have away : i ∉ s.groupIds k := fun h => distinct.2.2 _ h _ mem rfl
    simpa [dropGroup, releaseGroup_length _ _ away] using h.live i orig

theorem group_view (s : Store) (k : Nat) (m : Machine) :
    (s.groupIds k).map (s.dropGroup k).value = ((s.view m).stack.take k).reverse ∧
    (s.dropGroup k).view m = {s.view m with stack := (s.view m).stack.drop k} := by
  constructor
  · change ((s.mainIds.take k).reverse.map s.value) = ((s.mainIds.map s.value).take k).reverse
    simp
  · unfold view
    rw [main_drop, List.map_drop]
    rfl

/-- A group retains physical cell IDs. Other selectors take their bytes
from the immutable register, immediate or ordinal view for this pass. -/
inductive Part where
  | cell (id : Nat)
  | bytes (v : Bytes)

def Part.read (s : Store) : Part → Bytes
  | .cell id => s.value id
  | .bytes v => v

def collect (it : Option Nat) (sels : Bytes) (s : Store) (m : Machine)
    (parts : List Part) : Option (List Part × Store) :=
  match sels with
  | [] => some (parts, s)
  | sel :: tail => do
    if 128 ≤ sel.toNat && sel.toNat ≤ 191 then
      let k := sel.toNat - 128 + 1
      guard (k ≤ s.mainCount && parts.length + k ≤ 64)
      collect it tail (s.dropGroup k) m (parts ++ (s.groupIds k).map Part.cell)
    else
      guard (parts.length < 64)
      let v ← (s.view m).source it sel
      collect it tail s m (parts ++ [.bytes v])

private theorem collect_regs (a b : Machine) (h : a.registers = b.registers) (it : Option Nat)
    (sels : Bytes) (stack parts : List Bytes) :
    collectSegments a it sels stack parts = collectSegments b it sels stack parts := by
  induction sels generalizing stack parts with
  | nil => rfl
  | cons sel tail ih =>
    have src : a.source it sel = b.source it sel := by simp only [Machine.source, h]
    simp only [collectSegments, ih, src]

private theorem parts_drop (s : Store) (k : Nat) :
    Part.read (s.dropGroup k) = Part.read s := by funext part; cases part <;> rfl

/-- Read the retained spans from the *final* workspace after all group
releases, including any spans borrowed before this selector sequence. -/
theorem collect_eq (it : Option Nat) (sels : Bytes) (s : Store) (m : Machine) (parts : List Part) :
    (collect it sels s m parts).map (fun (spans, done) => (spans.map (Part.read done), (done.view m).stack)) =
      collectSegments (s.view m) it sels (s.view m).stack (parts.map (Part.read s)) := by
  induction sels generalizing s parts with
  | nil => rfl
  | cons sel tail ih =>
    have count : (s.view m).stack.length = s.mainCount := by simp [view, mainIds]
    by_cases group : 128 ≤ sel.toNat ∧ sel.toNat ≤ 191
    · let k := sel.toNat - 128 + 1
      by_cases room : k ≤ s.mainCount ∧ parts.length + k ≤ 64
      · have room' : sel.toNat - 128 + 1 ≤ s.mainCount ∧ parts.length + (sel.toNat - 128 + 1) ≤ 64 := room
        simp [collect, collectSegments, group, count, room', guard]
        rw [ih]
        obtain ⟨got, state⟩ := s.group_view k m
        have value : (s.groupIds k).map (Part.read (s.dropGroup k) ∘ Part.cell) =
            ((s.view m).stack.take k).reverse := got
        change collectSegments ((s.dropGroup k).view m) it tail _ _ = _
        rw [collect_regs ((s.dropGroup k).view m) (s.view m) rfl, List.map_append,
            List.map_map, value, parts_drop, state]
      · have room' : ¬(sel.toNat - 128 + 1 ≤ s.mainCount ∧ parts.length + (sel.toNat - 128 + 1) ≤ 64) := room
        simp [collect, collectSegments, group, count, guard, room', failure]
    · by_cases room : parts.length < 64
      · cases picked : (s.view m).source it sel with
        | none => simp [collect, collectSegments, group, picked, room, guard]
        | some v =>
          simp [collect, collectSegments, group, picked, room, guard]
          rw [ih, List.map_append]
          rfl
      · simp [collect, collectSegments, group, room, guard, failure]

theorem collect_valid (it : Option Nat) (sels : Bytes) {s : Store} {free : List Nat}
    (valid : s.Valid free) (m : Machine) (parts : List Part) {spans : List Part} {done : Store}
    (ok : collect it sels s m parts = some (spans, done)) : ∃ after, done.Valid after := by
  induction sels generalizing s free parts with
  | nil => cases ok; exact ⟨free, valid⟩
  | cons sel tail ih =>
    by_cases group : 128 ≤ sel.toNat ∧ sel.toNat ≤ 191
    · by_cases room : sel.toNat - 128 + 1 ≤ s.mainCount ∧ parts.length + (sel.toNat - 128 + 1) ≤ 64
      · simp [collect, group, room, guard] at ok
        exact ih (dropGroup_valid valid _) _ ok
      · simp [collect, group, room, guard, failure] at ok
    · by_cases room : parts.length < 64
      · cases picked : (s.view m).source it sel <;> simp [collect, group, room, picked, guard] at ok
        exact ih valid _ ok
      · simp [collect, group, room, guard, failure] at ok

end Store
end RegScript.Native
