import RegScript.PageSchedule

/-! Fixed slot table for the executable scheduler. A slot holds just
the inclusive expiry of its current page. After the first 64 pages
there is one bounded search per arrival, with no lookback in the tape. -/
namespace RegScript.UniversalSchedule

open PageSchedule (Valid Fits prior slot)

abbrev Lifetime := Nat → Nat

variable {slots count : Nat}

/-- The incoming page would require one more slot than is available. -/
def Overflow (slots count : Nat) (last : Lifetime) (i : Nat) : Prop :=
  i < count ∧ slots ≤ (prior last i).length

theorem Overflow.not_fits {last : Lifetime} (h : Overflow slots count last i) :
    ¬ Fits slots count last :=
  fun fits => Nat.not_lt_of_le h.2 (fits i h.1)

/-- An exact answer contains a tape or an arrival where the live pages overflow. -/
inductive Answer where
  | yes (tape : List Nat)
  | no (frontier : Nat)
  deriving Repr, DecidableEq

def Solves (slots count : Nat) (last : Lifetime) : Answer → Prop
  | .yes tape => Valid slots count last tape
  | .no i => Overflow slots count last i

private structure State where
  expiry : Array Nat
  tape : Array Nat

private def State.untilPage (st : State) (s : Nat) := st.expiry[s]?.getD 0

private def State.put (st : State) (s lastUse : Nat) : State :=
  ⟨st.expiry.setIfInBounds s lastUse, st.tape.push s⟩

private def initial (slots : Nat) (last : Lifetime) : State :=
  ⟨((List.range slots).map last).toArray, #[]⟩

private def install (slots : Nat) (last : Lifetime) : Nat → Except Nat State
  | 0 => .ok (initial slots last)
  | n + 1 =>
    match install slots last n with
    | .error i => .error i
    | .ok st =>
      let i := slots + n
      match (List.range slots).find? (fun s => st.untilPage s < i) with
      | none => .error i
      | some s => .ok (st.put s (last i))

def solve (slots count : Nat) (last : Lifetime) : Answer :=
  if count ≤ slots then .yes []
  else match install slots last (count - slots) with
    | .ok st => .yes st.tape.toList
    | .error i => .no i

/-- Every live page keeps its slot. Conversely every expiry has a real
page behind it, so finding no free slot certifies a genuine obstruction. -/
private structure Holds (slots i : Nat) (last : Lifetime) (st : State) : Prop where
  size : st.expiry.size = slots
  valid : Valid slots i last st.tape.toList
  live : ∀ p < i, i ≤ last p → st.untilPage (slot slots st.tape.toList p) = last p
  owner : ∀ s < slots, ∃ p < i, slot slots st.tape.toList p = s ∧ st.untilPage s = last p

theorem implicit_valid {last : Lifetime} (small : count ≤ slots) :
    Valid slots count last [] := by
  refine ⟨by simp; omega, fun i hi => ?_⟩
  have bound := Nat.lt_of_lt_of_le hi small
  refine ⟨by simp [slot, bound], ?_⟩
  intro p hp
  have before := List.mem_range.mp (List.mem_filter.mp hp).1
  simp [slot, bound, Nat.lt_trans before bound, Nat.ne_of_lt before]

private theorem start (slots : Nat) (last : Lifetime) : Holds slots slots last (initial slots last) := by
  have get (p) (hp : p < slots) : (initial slots last).untilPage p = last p := by
    simp [State.untilPage, initial, List.getElem?_range hp]
  refine ⟨by simp [initial], implicit_valid (Nat.le_refl _), ?_, ?_⟩
  · intro p hp _
    simpa [slot, hp] using get p hp
  · exact fun s hs => ⟨s, hs, by simp [slot, hs], get s hs⟩

variable {i : Nat} {last : Lifetime} {st : State}

private theorem put_ok (h : Holds slots i last st) (full : slots ≤ i)
    {s : Nat} (bound : s < slots) (free : st.untilPage s < i) :
    Holds slots (i+1) last (st.put s (last i)) := by
  let t := st.put s (last i)
  have len := h.valid.1
  have old (p : Nat) (hp : p < i) :
      slot slots t.tape.toList p = slot slots st.tape.toList p := by
    simp only [slot, t, State.put, Array.toList_push]
    split
    · rfl
    · rw [List.getElem?_append_left (by omega)]
  have new : slot slots t.tape.toList i = s := by
    simp [slot, Nat.not_lt.mpr full, t, State.put, len]
  have write : t.untilPage s = last i := by
    simp [t, State.put, State.untilPage, h.size, bound]
  have unchanged (j) (ne : j ≠ s) : t.untilPage j = st.untilPage j := by
    simp [t, State.put, State.untilPage, Ne.symm ne]
  have distinct (p) (hp : p < i) (alive : i ≤ last p) : slot slots st.tape.toList p ≠ s := by
    intro same
    have eq := h.live p hp alive
    rw [same] at eq
    omega
  refine ⟨by simp [State.put, h.size], ⟨?_, ?_⟩, ?_, ?_⟩
  · simp only [State.put, Array.length_toList, Array.size_push] at len ⊢
    omega
  · intro j hj
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | lt
    · rw [new]
      refine ⟨bound, fun p hp => ?_⟩
      simp [prior] at hp
      rw [old p hp.1]
      exact distinct p hp.1 hp.2
    · rw [old j lt]
      refine ⟨(h.valid.2 j lt).1, fun p hp => ?_⟩
      rw [old p (Nat.lt_trans (List.mem_range.mp (List.mem_filter.mp hp).1) lt)]
      exact (h.valid.2 j lt).2 p hp
  · intro p hp alive
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hp) with rfl | lt
    · rw [new, write]
    · have live := Nat.le_of_succ_le alive
      rw [old p lt, unchanged _ (distinct p lt live), h.live p lt live]
  · intro j hj
    by_cases same : j = s
    · subst j
      exact ⟨i, Nat.lt_succ_self _, new, write⟩
    obtain ⟨p, hp, eq, endp⟩ := h.owner j hj
    exact ⟨p, by omega, (old p hp).trans eq, (unchanged j same).trans endp⟩

private theorem exhausted (h : Holds slots i last st)
    (noneFree : (List.range slots).find? (fun s => st.untilPage s < i) = none) :
    slots ≤ (prior last i).length := by
  have sub : List.range slots ⊆ (prior last i).map (slot slots st.tape.toList) := by
    intro s hs
    obtain ⟨p, hp, eq, endp⟩ := h.owner s (List.mem_range.mp hs)
    have busy : i ≤ st.untilPage s := by simpa using List.find?_eq_none.mp noneFree s hs
    exact List.mem_map.mpr ⟨p, by simp [prior, hp, ← endp, busy], eq⟩
  simpa using List.nodup_range.length_le_of_subset sub

private def Placed (slots i : Nat) (last : Lifetime) : Except Nat State → Prop
  | .error k => Overflow slots i last k
  | .ok st => Holds slots i last st

private theorem placed (slots : Nat) (last : Lifetime) (n : Nat) :
    Placed slots (slots+n) last (install slots last n) := by
  induction n with
  | zero => exact start slots last
  | succ n ih =>
    rw [install]
    cases h : install slots last n with
    | error k =>
      rw [h] at ih
      change Overflow slots (slots+n) last k at ih
      exact ⟨Nat.lt_succ_of_lt ih.1, ih.2⟩
    | ok st =>
      rw [h] at ih
      change Holds slots (slots+n) last st at ih
      dsimp only
      split
      · exact ⟨Nat.lt_succ_self _, exhausted ih (by assumption)⟩
      · rename_i s found
        exact put_ok ih (Nat.le_add_right ..) (List.mem_range.mp (List.mem_of_find?_eq_some found))
          (by simpa using List.find?_some found)

/-- A complete decision for supplied lifetimes, including a failing
arrival if there is no free slot. -/
theorem solve_spec (slots count : Nat) (last : Lifetime) :
    Solves slots count last (solve slots count last) := by
  unfold solve
  split
  · exact implicit_valid (by assumption)
  rename_i large
  have h := placed slots last (count - slots)
  rw [Nat.add_sub_of_le (Nat.le_of_not_ge large)] at h
  cases got : install slots last (count - slots) with
  | error i => rw [got] at h; exact h
  | ok st => rw [got] at h; exact (show Holds _ _ _ _ from h).valid

-- On the first explicit placement, expiry at the arrival still counts.
example : solve 64 64 (fun _ => 64) = .yes [] ∧
    solve 64 65 (fun p => if p = 63 then 63 else 64) = .yes [63] ∧
    solve 64 65 (fun _ => 64) = .no 64 := by decide

end RegScript.UniversalSchedule
