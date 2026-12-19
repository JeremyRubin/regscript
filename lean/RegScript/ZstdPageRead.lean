import RegScript.ZstdPhysical

/-! Execution checks for scheduled RegScript. Slot assignments are
installed in arrival order. Each overwritten page expires just before
its replacement arrives, even if no execution read touches that page. -/
namespace RegScript.Zstd.PageRead

open FourHNative (Memory)

private structure Schedule where
  resident : Array (Option Nat)
  expiry : Array Nat

private def build (slot : Nat → Nat) (count : Nat) : Nat → Schedule
  | 0 => ⟨Array.replicate 64 none, Array.replicate count (count-1)⟩
  | i+1 =>
    let state := build slot count i
    let s := slot i
    let expiry := match state.resident[s]?.join with
      | none => state.expiry
      | some p => state.expiry.setIfInBounds p (i-1)
    ⟨state.resident.setIfInBounds s (some i), expiry⟩

private theorem resident_at (slot : Nat → Nat) (count k : Nat) {s : Nat} (bound : s < 64) :
    (build slot count k).resident[s]? = some (owner slot s k) := by
  induction k with
  | zero => simp [build, owner, bound]
  | succ k ih =>
    have fits : s < (build slot count k).resident.size :=
      Array.getElem?_eq_some_iff.mp ih |>.choose
    simp only [build, Array.getElem?_setIfInBounds, ih, owner]
    split <;> simp_all

private theorem owner_slot {slot : Nat → Nat} {s k p : Nat} (atSlot : owner slot s k = some p) :
    p < k ∧ slot p = s := by
  induction k with
  | zero => contradiction
  | succ k ih =>
    rw [owner] at atSlot
    split at atSlot
    · cases atSlot
      exact ⟨by omega, by assumption⟩
    · have := ih atSlot
      exact ⟨by omega, this.2⟩

private theorem expiry_at (slot : Nat → Nat) (bound : ∀ i, slot i < 64)
    {count p : Nat} (within : p < count) (k : Nat) (fits : k ≤ count) :
    ∃ v, (build slot count k).expiry[p]? = some v ∧ v < count ∧
      ∀ f < count, f ≤ v ↔ ∀ i < k, p < i → i ≤ f → slot i ≠ slot p := by
  induction k with
  | zero =>
    refine ⟨count-1, by simp [build, within], by omega, ?_⟩
    intro f hf
    simp [show f ≤ count-1 by omega]
  | succ k ih =>
    obtain ⟨v, old, small, uses⟩ := ih (by omega)
    have inside := (Array.getElem?_eq_some_iff.mp old).choose
    simp only [build, resident_at slot count k (bound k), Option.join_some]
    by_cases gone : owner slot (slot k) k = some p
    · obtain ⟨lo, eq⟩ := owner_slot gone
      have prior : owner slot (slot p) (k-1+1) = some p := by
        rw [eq, show k-1+1 = k by omega]
        exact gone
      have live := (live_iff slot p (k-1)).mp ((live_iff_owner slot (by omega)).mpr prior)
      rw [gone]
      refine ⟨k-1, ?_, by omega, ?_⟩
      · simp [inside]
      intro f _
      constructor
      · intro now i _ hi upto
        exact live i hi (by omega)
      · intro ok
        apply Nat.le_of_not_gt
        intro fail
        exact ok k (by omega) lo (by omega) eq.symm
    · have same : (match owner slot (slot k) k with
          | none => (build slot count k).expiry
          | some x => (build slot count k).expiry.setIfInBounds x (k-1))[p]? = some v := by
        cases occ : owner slot (slot k) k with
        | none => exact old
        | some q =>
          have ne : q ≠ p := by intro eq; exact gone (eq ▸ occ)
          simp only [Array.getElem?_setIfInBounds, if_neg ne, old]
      refine ⟨v, same, small, ?_⟩
      intro f hf
      rw [uses f hf]
      constructor
      · intro prev i ik hi upto
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ ik) with rfl | lt
        · intro eq
          apply gone
          rw [eq, ← show i-1+1 = i by omega, ← live_iff_owner slot (by omega), live_iff]
          exact fun j lo hj => prev j (by omega) lo (by omega)
        · exact prev i lt hi upto
      · exact fun h i ik => h i (by omega)

/-- The expiry table is shared by all reads of one admitted input. -/
def expiryTable (tape : ByteArray) (size : Nat) : Array Nat :=
  let count := (size+2047)/2048
  (build (pageSlot wordRead tape) count count).expiry

def expires (tape : ByteArray) (size p : Nat) : Nat :=
  (expiryTable tape size)[p]?.getD 0

theorem expires_iff (tape : ByteArray) {size p f : Nat} (valid : p < (size+2047)/2048) :
    f ≤ expires tape size p ↔ f < (size+2047)/2048 ∧ live (pageSlot wordRead tape) p f := by
  obtain ⟨v, stored, bound, uses⟩ := expiry_at _ (pageSlot_bound tape) valid _ (Nat.le_refl _)
  simp only [expires, expiryTable, stored, Option.getD_some, live_iff]
  constructor
  · intro ok
    have hf := Nat.lt_of_le_of_lt ok bound
    exact ⟨hf, fun i lo hi => (uses f hf).mp ok i (by omega) lo hi⟩
  · exact fun ⟨hf,live⟩ => (uses f hf).mpr fun i _ lo => live i lo

def touch (tape : ByteArray) (size : Nat) : Nat → Nat → Option Nat :=
  let expiry := expires tape size
  fun frontier x =>
    let next := max frontier (x/2048)
    if x < size ∧ next ≤ expiry (x/2048) then some next else none

def check (tape : ByteArray) (size : Nat) : Nat → List Nat → Option Nat :=
  let step := touch tape size
  fun frontier offsets => offsets.foldlM step frontier

theorem check_append (tape : ByteArray) (size frontier : Nat) (xs ys : List Nat) :
    check tape size frontier (xs ++ ys) =
      (check tape size frontier xs).bind fun f => check tape size f ys := by
  simp only [check, List.foldlM_append, Option.bind_eq_bind]

/-- A contiguous read visits each intersecting page once. The check
precedes the frontier update so each page is required only when read. -/
def spanWith (expiry : Array Nat) (size frontier start len : Nat) : Option Nat :=
  let first := start / 2048
  let last := (start+len-1) / 2048
  if len = 0 then some frontier
  else if start+len ≤ size ∧ ((List.range (last-first+1)).all fun j =>
      decide (max frontier (first+j) ≤ expiry[first+j]?.getD 0)) then some (max frontier last)
  else none

def span (tape : ByteArray) (size : Nat) : Nat → Nat → Nat → Option Nat :=
  spanWith (expiryTable tape size) size

private theorem if_some {P : Prop} [Decidable P] {a b : Nat} :
    (if P then some a else none) = some b ↔ P ∧ a = b := by
  split <;> simp_all

theorem span_ok {tape : ByteArray} {size frontier start len stop : Nat} :
    span tape size frontier start len = some stop ↔
      stop = (if len = 0 then frontier else max frontier ((start+len-1)/2048)) ∧
      ∀ i < len, start+i < size ∧
        max frontier ((start+i)/2048) ≤ expires tape size ((start+i)/2048) := by
  by_cases empty : len = 0
  · simp [span, spanWith, empty]
    exact eq_comm
  simp only [span, spanWith, expires, if_neg empty, List.all_eq_true, List.mem_range, decide_eq_true_eq]
  rw [if_some]
  constructor
  · rintro ⟨⟨fit, pages⟩, rfl⟩
    refine ⟨rfl, fun i hi => ⟨by omega, ?_⟩⟩
    have ok := pages ((start+i)/2048-start/2048) (by omega)
    rwa [Nat.add_sub_of_le (by omega)] at ok
  · rintro ⟨rfl, all⟩
    refine ⟨⟨by have := (all (len-1) (by omega)).1; omega, ?_⟩, rfl⟩
    intro j hj
    let i := (start/2048+j)*2048-start
    have ok := (all i (by unfold i; omega)).2
    rwa [show (start+i)/2048 = start/2048+j by unfold i; omega] at ok

private theorem range_ok (tape : ByteArray) (size frontier start len stop : Nat) :
    check tape size frontier ((List.range len).map (start + ·)) = some stop ↔
      stop = (if len = 0 then frontier else max frontier ((start+len-1)/2048)) ∧
      ∀ i < len, start+i < size ∧
        max frontier ((start+i)/2048) ≤ expires tape size ((start+i)/2048) := by
  induction len generalizing stop with
  | zero => simp [check, eq_comm]
  | succ n ih =>
    rw [List.range_succ, List.map_append, check_append]
    simp only [Option.bind_eq_some_iff, List.map_singleton, show ∀ f,
      check tape size f [start+n] = touch tape size f (start+n) by
        intro f
        simp [check], ih, and_assoc, exists_eq_left, touch, if_some,
      show start + (n+1) - 1 = start+n by omega, Nat.succ_ne_zero, if_false]
    have step : max (if n = 0 then frontier else max frontier ((start+n-1)/2048))
        ((start+n)/2048) = max frontier ((start+n)/2048) := by split <;> omega
    rw [step]
    constructor
    · rintro ⟨all, bound, here, rfl⟩
      refine ⟨rfl, ?_⟩
      intro i hi
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | lt
      · exact ⟨bound, here⟩
      · exact all i lt
    · rintro ⟨rfl, all⟩
      obtain ⟨bound, here⟩ := all n (by omega)
      exact ⟨fun i hi => all i (by omega), bound, here, rfl⟩

theorem span_eq (tape : ByteArray) (size frontier start len : Nat) :
    span tape size frontier start len =
      check tape size frontier ((List.range len).map (start + ·)) := by
  apply Option.ext
  intro stop
  rw [span_ok, range_ok]

end RegScript.Zstd.PageRead
