import RegScript.NativeCells

namespace RegScript.Native
open VM

/-- A resident workspace observation at an instruction boundary. order is
the C order array; value is the byte span at a physical stack cell. -/
structure Store where
  cells : Cells
  mainCount : Nat
  altCount : Nat
  order : Nat → Nat
  value : Nat → Bytes
  registers : Register → Bytes

namespace Store

def mainIds (s : Store) := (List.range s.mainCount).reverse.map s.order
def altIds (s : Store) := (List.range' (1000 - s.altCount) s.altCount).map s.order

def view (s : Store) (m : Machine) : Machine :=
  {m with registers := s.registers, stack := s.mainIds.map s.value, alt := s.altIds.map s.value}

structure Valid (s : Store) (free : List Nat) : Prop where
  owners : s.cells.Owns (s.mainIds ++ s.altIds) free
  live : ∀ id ∈ s.mainIds ++ s.altIds, (s.value id).length = s.cells.lengthAt id ∧
    (s.value id).length ≤ 520
  named : ∀ r, (s.registers r).length ≤ 520

def push (s : Store) (alt : Bool) (v : Bytes) : Store :=
  let (id, cells) := s.cells.acquire v.length
  let pos := if alt then 1000 - 1 - s.altCount else s.mainCount
  {s with
    cells := cells
    mainCount := if alt then s.mainCount else s.mainCount + 1
    altCount := if alt then s.altCount + 1 else s.altCount
    order := fun i => if i = pos then id else s.order i
    value := fun i => if i = id then v else s.value i}

private theorem map_other (xs : List Nat) (f : Nat → α) (pos : Nat) (v : α) (away : pos ∉ xs) :
    xs.map (fun i => if i = pos then v else f i) = xs.map f := by
  apply List.map_congr_left
  intro i hi
  split
  · rename_i eq
    exact (away (eq ▸ hi)).elim
  · rfl

private theorem push_ids (s : Store) (alt : Bool) (v : Bytes) (space : s.mainCount + s.altCount < 1000) :
    let id := (s.cells.acquire v.length).1
    (s.push alt v).mainIds = (if alt then s.mainIds else id :: s.mainIds) ∧
    (s.push alt v).altIds = (if alt then id :: s.altIds else s.altIds) := by
  have main_lt : ∀ i ∈ (List.range s.mainCount).reverse, i < s.mainCount := by simp
  have alt_lo : ∀ i ∈ List.range' (1000 - s.altCount) s.altCount, 1000 - s.altCount ≤ i := by
    intro i hi
    have := List.mem_range'.mp hi
    grind
  cases alt with
  | false =>
    have a : s.mainCount ∉ (List.range s.mainCount).reverse := by simp
    have b : s.mainCount ∉ List.range' (1000 - s.altCount) s.altCount := fun h => by
      have := alt_lo _ h
      omega
    simp [push, mainIds, altIds, List.range_succ, List.reverse_append, map_other _ _ _ _ a,
      map_other _ _ _ _ b]
  | true =>
    let pos := 1000 - 1 - s.altCount
    have a : pos ∉ (List.range s.mainCount).reverse := fun h => by
      have := main_lt _ h
      dsimp [pos] at *
      omega
    have b : pos ∉ List.range' (1000 - s.altCount) s.altCount := fun h => by
      have := alt_lo _ h
      dsimp [pos] at *
      omega
    have start : 1000 - (s.altCount + 1) = pos := by dsimp [pos]; omega
    have next : pos + 1 = 1000 - s.altCount := by dsimp [pos]; omega
    simp only [push, mainIds, altIds, if_true, start, List.range'_succ, next, List.map_cons]
    simp only [show 1000 - 1 - s.altCount = pos from rfl, if_true, map_other _ _ _ _ a, map_other _ _ _ _ b, and_self]

theorem push_valid {s : Store} {free : List Nat} (h : s.Valid free) (alt : Bool) (v : Bytes)
    (space : s.mainCount + s.altCount < 1000) (size : v.length ≤ 520) :
    (s.push alt v).Valid free.tail := by
  let id := (s.cells.acquire v.length).1
  have count : (s.mainIds ++ s.altIds).length < 1000 := by simpa [mainIds, altIds] using space
  obtain ⟨_, _, owners⟩ := Cells.acquire_owns h.owners count v.length
  obtain ⟨hm, ha⟩ := push_ids s alt v space
  have moved : ((s.push alt v).mainIds ++ (s.push alt v).altIds).Perm (id :: (s.mainIds ++ s.altIds)) := by
    rw [hm, ha]; cases alt <;> simp [id]
  refine ⟨Cells.perm_live owners moved, ?_, h.named⟩
  intro i hi
  have member := moved.subset hi
  simp only [List.mem_cons] at member
  cases member with
  | inl eq =>
    subst i
    simpa [id, push, Cells.acquire_lengthAt] using size
  | inr old =>
    have outside := (Cells.acquire_owns h.owners count v.length).2.1
    have ne : i ≠ (s.cells.acquire v.length).1 := by
      intro eq
      subst i
      exact outside old
    simpa [push, Cells.acquire_lengthAt, ne] using h.live _ old

/-- A write to destination 15 appends to the native order array. Its
logical image pushes over the old stack and preserves every older value. -/
theorem push_view {s : Store} {free : List Nat} (h : s.Valid free) (alt : Bool) (v : Bytes)
    (space : s.mainCount + s.altCount < 1000) (m : Machine) :
    (s.push alt v).view m =
      if alt then {s.view m with alt := v :: (s.view m).alt}
      else {s.view m with stack := v :: (s.view m).stack} := by
  have count : (s.mainIds ++ s.altIds).length < 1000 := by simpa [mainIds, altIds] using space
  have fresh := (Cells.acquire_owns h.owners count v.length).2.1
  obtain ⟨hm, ha⟩ := push_ids s alt v space
  have main : (s.cells.acquire v.length).1 ∉ s.mainIds := fun hi => fresh (List.mem_append_left _ hi)
  have other : (s.cells.acquire v.length).1 ∉ s.altIds := fun hi => fresh (List.mem_append_right _ hi)
  unfold view
  rw [hm, ha]
  cases alt <;> simp [push, map_other _ _ _ _ main, map_other _ _ _ _ other]

def write (s : Store) (dst : Nat) (v : Bytes) : Option Store := do
  guard (v.length ≤ 520)
  if dst < 15 then
    return {s with registers := fun r => if r.val = dst then v else s.registers r}
  guard (dst = 15 ∧ s.mainCount + s.altCount < 1000)
  return s.push false v

/-- All resident destination writes, including stack allocation, refine
the reference machine update. Existing slots retain their logical values. -/
theorem write_eq {s : Store} {free : List Nat} (h : s.Valid free) (dst : Nat)
    (v : Bytes) (m : Machine) :
    (s.write dst v).map (fun next => next.view m) = (s.view m).write dst v := by
  have stackSize : (s.view m).stack.length = s.mainCount := by simp [view, mainIds]
  have altSize : (s.view m).alt.length = s.altCount := by simp [view, altIds]
  by_cases width : v.length ≤ 520
  · by_cases reg : dst < 15
    · simp [write, Machine.write, width, reg, guard, view, mainIds, altIds]
    · by_cases room : dst = 15 ∧ s.mainCount + s.altCount < 1000
      · simp [write, Machine.write, width, stackSize, altSize, room, guard, push_view h false v room.2]
      · simp [write, Machine.write, width, reg, stackSize, altSize, room, guard, failure]
  · simp [write, Machine.write, width, guard, failure]

theorem write_valid {s : Store} {free : List Nat} (h : s.Valid free) {dst : Nat} {v : Bytes}
    {next : Store} (written : s.write dst v = some next) :
    next.Valid (if dst = 15 then free.tail else free) := by
  by_cases width : v.length ≤ 520
  · by_cases reg : dst < 15
    · simp [write, width, reg, guard] at written
      subst next
      rw [if_neg (by omega)]
      refine ⟨h.owners, h.live, fun r => ?_⟩
      change (if r.val = dst then v else s.registers r).length ≤ 520
      split <;> first | exact width | exact h.named _
    · by_cases room : dst = 15 ∧ s.mainCount + s.altCount < 1000
      · simp [write, width, room, guard] at written
        subst next
        exact (if_pos room.1) ▸ push_valid h false v room.2 width
      · simp [write, width, reg, room, guard, failure] at written
  · simp [write, width, guard, failure] at written

end Store
end RegScript.Native
