import Init

/-! Logical frame reads. Traces are chronological. Internal histories have
the newest touch first, so adding a touch is a single list constructor. -/
namespace RegScript

/-- Between consecutive uses of each frame, fewer than `slots` distinct
other frames occur. The condition `x ∉ gap` makes the two uses consecutive. -/
def GoodDecode (slots : Nat) (trace : List Nat) : Prop :=
  ∀ (before : List Nat) (x : Nat) (gap after : List Nat),
    trace = before ++ x :: (gap ++ x :: after) → x ∉ gap → gap.eraseDups.length < slots

namespace GoodDecode

abbrev Trace := List Nat

/-- A touched frame moves to the front. Trim the least recent end. -/
def cache (slots : Nat) : Trace → Trace
  | [] => []
  | x :: h => (x :: (cache slots h).erase x).take slots

/-- The history witnesses which first loads have already been granted. -/
private def debits (slots : Nat) (price : Nat → Nat) : Trace → Nat
  | [] => 0
  | x :: h => debits slots price h +
      if x ∈ h ∧ x ∉ cache slots h then price x else 0

/-- Total additional ticks in execution order. Price depends on frame ID
so the short last frame may have a different cost. -/
def charges (slots : Nat) (price : Nat → Nat) (trace : Trace) : Nat :=
  debits slots price trace.reverse

-- The proof uses an unbounded recency list, containing each touched frame once.
private def recent : Trace → Trace
  | [] => []
  | x :: h => x :: (recent h).erase x

private theorem nodup_recent (h : Trace) : (recent h).Nodup := by
  induction h with
  | nil => simp [recent]
  | cons x h ih => exact List.nodup_cons.mpr ⟨ih.not_mem_erase, ih.erase x⟩

private theorem mem_recent {x : Nat} {h : Trace} : x ∈ recent h ↔ x ∈ h := by
  induction h with
  | nil => simp [recent]
  | cons y h ih =>
    by_cases eq : x = y
    · simp [recent, eq]
    · simp [recent, List.mem_erase_of_ne eq, ih]

private theorem nodup_distinct (h : Trace) : h.eraseDups.Nodup := by
  cases h with
  | nil => simp
  | cons x h =>
    rw [List.eraseDups_cons, List.nodup_cons]
    exact ⟨by simp, nodup_distinct _⟩
termination_by h.length
decreasing_by
  simp only [List.length_cons]
  exact Nat.lt_succ_of_le (List.length_filter_le ..)

private theorem take_erase (n x : Nat) (h : Trace) :
    ((h.take (n+1)).erase x).take n = (h.erase x).take n := by
  induction n generalizing h with
  | zero => simp
  | succ n ih =>
    cases h with
    | nil => simp
    | cons y h =>
      by_cases eq : y = x
      · simp [eq, List.take_take]
      · simp [eq, ih]

-- Keeping just the first slots at each step agrees with trimming once at the end.
private theorem cache_eq (slots : Nat) (h : Trace) :
    cache slots h = (recent h).take slots := by
  induction h with
  | nil => simp [cache, recent]
  | cons x h ih =>
    rw [cache, recent, ih]
    cases slots <;> simp [take_erase]

/-- With the same touches and LRU discipline, the logical cache is the
most recent prefix of any larger physical cache. -/
theorem cache_prefix {logical physical : Nat} (enough : logical ≤ physical) (h : Trace) :
    cache logical h = (cache physical h).take logical := by
  rw [cache_eq, cache_eq, List.take_take, Nat.min_eq_left enough]

-- No touch to x occurs in the gap. Exactly the gap's distinct frames
-- precede x in the recency list, no matter what came before x.
private theorem split_recent {x : Nat} (gap old : Trace) (hx : x ∉ gap) :
    ∃ older, recent (gap ++ x :: old) = recent gap ++ x :: older := by
  induction gap with
  | nil => exact ⟨(recent old).erase x, rfl⟩
  | cons y gap ih =>
    simp only [List.mem_cons, not_or] at hx
    obtain ⟨older, he⟩ := ih hx.2
    rw [List.cons_append, recent, he, recent]
    by_cases hy : y ∈ recent gap
    · exact ⟨older, by rw [List.cons_append, List.erase_append_left _ hy]⟩
    · exact ⟨older.erase y, by rw [List.cons_append, List.erase_append_right _ hy,
        List.erase_of_not_mem hy, List.erase_cons_tail (by simpa using hx.1)]⟩

/-- Just before a repeat, residency depends only on the gap since the last
touch of this frame. Both parts of the cache history are newest first. -/
theorem hit_iff {x : Nat} (slots : Nat) (gap old : Trace) (hx : x ∉ gap) :
    x ∈ cache slots (gap ++ x :: old) ↔ gap.eraseDups.length < slots := by
  obtain ⟨older, he⟩ := split_recent gap old hx
  have perm : (recent gap).Perm gap.eraseDups :=
    (List.perm_ext_iff_of_nodup (nodup_recent _) (nodup_distinct _)).mpr
      (fun _ => by rw [mem_recent, List.mem_eraseDups])
  rw [cache_eq, he, List.take_append, List.mem_append, ← perm.length_eq]
  have absent : x ∉ (recent gap).take slots :=
    fun m => hx (mem_recent.mp (List.mem_of_mem_take m))
  cases h : slots - (recent gap).length with
  | zero => simp [absent]; omega
  | succ n => simp [absent]; omega

-- Zero debit means every previously seen frame was resident at its next touch.
private theorem zero_iff (slots : Nat) (price : Nat → Nat) (pos : ∀ x, 0 < price x) (h : Trace) :
    debits slots price h = 0 ↔
    ∀ (newer : Trace) (x : Nat) (old : Trace),
      h = newer ++ x :: old → x ∈ old → x ∈ cache slots old := by
  induction h with
  | nil => simp [debits]
  | cons y h ih =>
    rw [debits, Nat.add_eq_zero_iff, ih]
    constructor
    · rintro ⟨rest, head⟩ newer x old eq seen
      cases newer with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at eq
        obtain ⟨rfl, rfl⟩ := eq
        by_cases hit : y ∈ cache slots h
        · exact hit
        · simp [seen, hit, Nat.ne_of_gt (pos y)] at head
      | cons z newer => exact rest newer x old (List.cons.inj eq).2 seen
    · intro ready
      refine ⟨fun newer x old eq => ready (y :: newer) x old (by rw [List.cons_append, ← eq]), ?_⟩
      exact if_neg (fun bad => bad.2 (ready [] y h rfl bad.1))

private theorem reverse_distinct (gap : Trace) :
    gap.reverse.eraseDups.length = gap.eraseDups.length := by
  apply List.Perm.length_eq
  rw [List.perm_ext_iff_of_nodup (nodup_distinct _) (nodup_distinct _)]
  simp

/-- Under any strictly positive reload tariff, the first-load exemption
makes the total debit zero exactly for traces satisfying GoodDecode. -/
theorem goodDecode_iff (slots : Nat) (trace : Trace) (price : Nat → Nat) (pos : ∀ x, 0 < price x) :
    GoodDecode slots trace ↔ charges slots price trace = 0 := by
  rw [charges, zero_iff slots price pos]
  constructor
  · intro safe newer x old eq seen
    obtain ⟨gap, prior, rfl, hx⟩ := List.eq_append_cons_of_mem seen
    rw [hit_iff slots gap prior hx, ← reverse_distinct gap]
    apply safe prior.reverse x gap.reverse newer.reverse
    · have r := congrArg List.reverse eq
      simpa [List.append_assoc] using r
    · simpa using hx
  · intro free before x gap after eq hx
    rw [← reverse_distinct gap, ← hit_iff slots gap.reverse before.reverse (by simpa using hx)]
    apply free after.reverse x (gap.reverse ++ x :: before.reverse)
    · simp [eq, List.append_assoc]
    · simp

theorem of_fits {slots : Nat} {trace : Trace} (fits : trace.eraseDups.length ≤ slots) :
    GoodDecode slots trace := by
  intro before x gap after eq hx
  have nd : (x :: gap.eraseDups).Nodup := List.nodup_cons.mpr ⟨by simpa, nodup_distinct _⟩
  have sub : x :: gap.eraseDups ⊆ trace.eraseDups := by
    intro y mem
    simp only [List.mem_cons, List.mem_eraseDups] at mem
    simp only [eq, List.mem_eraseDups, List.mem_append, List.mem_cons]
    exact Or.inr (mem.imp_right Or.inl)
  exact Nat.le_trans (nd.length_le_of_subset sub) fits

/-- Up to 128 KiB, all referenced 16 KiB frames fit in eight slots. -/
theorem of_small_program (offsets : List Nat) (bounded : ∀ pc ∈ offsets, pc < 131072) :
    GoodDecode 8 (offsets.map (· / 16384)) := by
  apply of_fits
  have sub : (offsets.map (· / 16384)).eraseDups ⊆ List.range 8 := by
    intro frame mem
    rw [List.mem_eraseDups, List.mem_map] at mem
    obtain ⟨pc, h, rfl⟩ := mem
    have := bounded pc h
    rw [List.mem_range]
    omega
  simpa using (nodup_distinct _).length_le_of_subset sub

-- Reusing frame 1 does not push frame 0 out. A new eighth frame does.
example : charges 8 (fun _ => 1) [0,1,2,3,4,5,6,7,1,0] = 0 := by decide
example : charges 8 (fun _ => 1) [0,1,2,3,4,5,6,7,8,0] = 1 := by decide

-- Seven physical slots can miss on a free logical hit.
example : charges 7 (fun _ => 1) [0,1,2,3,4,5,6,7,0] = 1 ∧
          charges 8 (fun _ => 1) [0,1,2,3,4,5,6,7,0] = 0 := by decide

end GoodDecode
end RegScript
