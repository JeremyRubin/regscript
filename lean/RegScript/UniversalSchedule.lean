import RegScript.SlotSchedule

/-! A fixed decoder and every permitted execution must use the same slot
choices. At each frontier an older page must survive if any one of those
consumers still needs it. All lifetimes are inclusive page numbers. -/
namespace RegScript.UniversalSchedule

open PageSchedule (Valid Fits prior)

abbrev Family := Lifetime → Prop

/-- The decoder must be safe even for an empty execution family. -/
def Works (slots count : Nat) (decoder : Lifetime) (runs : Family) (tape : List Nat) : Prop :=
  Valid slots count decoder tape ∧ ∀ last, runs last → Valid slots count last tape

/-- Some consumer still needs page `p` when page `i` arrives. -/
def Live (decoder : Lifetime) (runs : Family) (p i : Nat) : Prop :=
  i ≤ decoder p ∨ ∃ last, runs last ∧ i ≤ last p

variable {slots count p i : Nat} {decoder : Lifetime} {runs : Family} {tape : List Nat}

open Classical in
/-- The last frontier at which the decoder or any execution needs the page.
Only frontiers below `count` matter, even if the supplied lifetimes are unbounded. -/
noncomputable def envelope (count : Nat) (decoder : Lifetime) (runs : Family) (p : Nat) : Nat :=
  ((List.range count).filter (fun i => decide (Live decoder runs p i))).max?.getD 0

theorem le_envelope_iff (hi : i < count) :
    i ≤ envelope count decoder runs p ↔ Live decoder runs p i := by
  open Classical in
  let xs := (List.range count).filter (fun j => decide (Live decoder runs p j))
  change i ≤ xs.max?.getD 0 ↔ _
  constructor
  · intro le
    cases h : xs.max? with
    | none =>
      rw [h] at le
      exact .inl (Nat.le_trans le (Nat.zero_le _))
    | some j =>
      rw [h] at le
      have live : Live decoder runs p j :=
        of_decide_eq_true (List.mem_filter.mp (List.max?_mem h)).2
      rcases live with d | ⟨last, member, upper⟩
      · exact .inl (Nat.le_trans le d)
      exact .inr ⟨last, member, Nat.le_trans le upper⟩
  · intro live
    exact List.le_max?_getD_of_mem (List.mem_filter.mpr
      ⟨List.mem_range.mpr hi, decide_eq_true live⟩ : i ∈ xs)

private theorem prior_iff {last : Lifetime} :
    p ∈ prior last i ↔ p < i ∧ i ≤ last p := by
  simp [PageSchedule.prior]

/-- At each arrival the prior live pages are exactly the union of those
needed for matches and those needed by at least one execution. -/
theorem mem_prior_envelope (hi : i < count) :
    p ∈ prior (envelope count decoder runs) i ↔
      p ∈ prior decoder i ∨ ∃ last, runs last ∧ p ∈ prior last i := by
  rw [prior_iff, le_envelope_iff hi]
  simp only [prior_iff, Live]
  constructor
  · rintro ⟨before, d | ⟨last, mem, bound⟩⟩
    · exact .inl ⟨before, d⟩
    exact .inr ⟨last, mem, before, bound⟩
  · rintro (⟨before, d⟩ | ⟨last, mem, before, bound⟩)
    · exact ⟨before, .inl d⟩
    exact ⟨before, .inr ⟨last, mem, bound⟩⟩

private theorem valid_of_le {lower upper : Lifetime}
    (valid : Valid slots count upper tape)
    (le : ∀ p i, p < i → i < count → i ≤ lower p → i ≤ upper p) :
    Valid slots count lower tape := by
  refine ⟨valid.1, fun i hi => ⟨(valid.2 i hi).1, ?_⟩⟩
  intro p hp
  obtain ⟨before, alive⟩ := prior_iff.mp hp
  exact (valid.2 i hi).2 p (prior_iff.mpr ⟨before, le p i before hi alive⟩)

private theorem works_of_live_iff {upper : Lifetime}
    (spec : ∀ p i, i < count → (i ≤ upper p ↔ Live decoder runs p i)) :
    Works slots count decoder runs tape ↔ Valid slots count upper tape := by
  constructor
  · rintro ⟨base, each⟩
    refine ⟨base.1, fun i hi => ⟨(base.2 i hi).1, ?_⟩⟩
    intro p hp
    obtain ⟨before, alive⟩ := prior_iff.mp hp
    rcases (spec p i hi).mp alive with d | ⟨last, member, bound⟩
    · exact (base.2 i hi).2 p (prior_iff.mpr ⟨before, d⟩)
    exact ((each last member).2 i hi).2 p (prior_iff.mpr ⟨before, bound⟩)
  · intro valid
    exact ⟨valid_of_le valid (fun p i _ hi h => (spec p i hi).mpr (.inl h)),
      fun last member => valid_of_le valid
        (fun p i _ hi h => (spec p i hi).mpr (.inr ⟨last, member, h⟩))⟩

/-- Pointwise union is exact for each tape, including the implicit slots. -/
theorem works_iff :
    Works slots count decoder runs tape ↔ Valid slots count (envelope count decoder runs) tape :=
  works_of_live_iff (fun _ _ hi => le_envelope_iff hi)

theorem feasible_iff (slots count : Nat) (decoder : Lifetime) (runs : Family) :
    (∃ tape, Works slots count decoder runs tape) ↔ Fits slots count (envelope count decoder runs) :=
  (exists_congr fun _ => works_iff).trans (PageSchedule.feasible_iff ..)

/-- The executable pointwise maximum for a finite family. -/
def finiteMax (decoder : Lifetime) : List Lifetime → Lifetime
  | [] => decoder
  | last :: rest => fun p => max (last p) (finiteMax decoder rest p)

theorem le_finiteMax_iff {runs : List Lifetime} :
    i ≤ finiteMax decoder runs p ↔ Live decoder (fun last => last ∈ runs) p i := by
  induction runs with
  | nil => simp [Live, finiteMax]
  | cons last rest ih =>
    rw [finiteMax, show ∀ a b : Nat, i ≤ max a b ↔ i ≤ a ∨ i ≤ b by omega, ih]
    simp only [Live, List.mem_cons, or_and_right, exists_or, exists_eq_left]
    exact or_left_comm

theorem works_finite_iff {runs : List Lifetime} :
    Works slots count decoder (fun last => last ∈ runs) tape ↔
    Valid slots count (finiteMax decoder runs) tape :=
  works_of_live_iff (fun _ _ _ => le_finiteMax_iff)

/-- No explicit choice is required before all initial slots have been filled. -/
theorem short (small : count ≤ slots) : Works slots count decoder runs [] :=
  works_iff.mpr (implicit_valid small)

/-- With at most 64 pages the implicit placement is the only possible tape. -/
theorem atMost64 (small : count ≤ 64) : Works 64 count decoder runs tape ↔ tape = [] := by
  constructor
  · intro ok
    exact List.length_eq_zero_iff.mp (ok.1.1.trans (Nat.sub_eq_zero_of_le small))
  rintro rfl
  exact short small

/-- A finite family admits a common tape exactly when the pointwise maximum fits. -/
theorem finite_feasible_iff (slots count : Nat) (decoder : Lifetime) (runs : List Lifetime) :
    (∃ tape, Works slots count decoder (fun last => last ∈ runs) tape) ↔
    Fits slots count (finiteMax decoder runs) :=
  (exists_congr fun _ => works_finite_iff).trans (PageSchedule.feasible_iff ..)

/-- Exact finite scheduling needs no uncertain outcome. -/
def schedule (slots count : Nat) (decoder : Lifetime) (runs : List Lifetime) : Answer :=
  solve slots count (finiteMax decoder runs)

theorem schedule_spec (slots count : Nat) (decoder : Lifetime) (runs : List Lifetime) :
    match schedule slots count decoder runs with
    | .yes tape => Works slots count decoder (fun last => last ∈ runs) tape
    | .no i => Overflow slots count (finiteMax decoder runs) i ∧
        ¬ ∃ tape, Works slots count decoder (fun last => last ∈ runs) tape := by
  unfold schedule
  have h := solve_spec slots count (finiteMax decoder runs)
  generalize solve slots count (finiteMax decoder runs) = answer at h ⊢
  cases answer with
  | yes tape => exact works_finite_iff.mpr h
  | no i => exact ⟨h, fun ok => Overflow.not_fits h ((finite_feasible_iff ..).mp ok)⟩

private theorem sample_pages {pages : List Nat} (hi : i < count)
    (needed : pages ⊆ prior (envelope count decoder runs) i) :
    ∃ sample : List Lifetime, sample.length ≤ pages.length ∧
      (∀ last ∈ sample, runs last) ∧ pages ⊆ prior (finiteMax decoder sample) i := by
  induction pages with
  | nil => exact ⟨[], by simp, by simp, List.nil_subset _⟩
  | cons p pages ih =>
    obtain ⟨head, tail⟩ := List.cons_subset.mp needed
    obtain ⟨sample, size, mem, covers⟩ := ih tail
    obtain ⟨before, alive⟩ := prior_iff.mp head
    by_cases d : i ≤ decoder p
    · exact ⟨sample, Nat.le_succ_of_le size, mem, List.cons_subset.mpr
        ⟨prior_iff.mpr ⟨before, le_finiteMax_iff.mpr (.inl d)⟩, covers⟩⟩
    obtain ⟨last, member, bound⟩ := ((le_envelope_iff hi).mp alive).resolve_left d
    refine ⟨last :: sample, Nat.succ_le_succ size, List.forall_mem_cons.mpr ⟨member, mem⟩,
      List.cons_subset.mpr ⟨prior_iff.mpr ⟨before, Nat.le_trans bound (Nat.le_max_left ..)⟩, ?_⟩⟩
    intro q hq
    obtain ⟨earlier, live⟩ := prior_iff.mp (covers hq)
    exact prior_iff.mpr ⟨earlier, Nat.le_trans live (Nat.le_max_right ..)⟩

/-- At an overflowing arrival take just `slots` older pages. Each requires
at most one witness execution, and a page held for a match requires none.
This bounds the size of a negative certificate even for an infinite family. -/
theorem no_iff_finite :
    (¬ ∃ tape, Works slots count decoder runs tape) ↔
      ∃ (sample : List Lifetime) (i : Nat), sample.length ≤ slots ∧
        (∀ last ∈ sample, runs last) ∧ schedule slots count decoder sample = .no i := by
  constructor
  · intro bad
    have spec := solve_spec slots count (envelope count decoder runs)
    generalize solve slots count (envelope count decoder runs) = answer at spec
    cases answer with
    | yes tape => exact False.elim (bad ⟨tape, works_iff.mpr spec⟩)
    | no i =>
      obtain ⟨hi, full⟩ : Overflow slots count (envelope count decoder runs) i := spec
      let pages := (prior (envelope count decoder runs) i).take slots
      have len : pages.length = slots := List.length_take_of_le full
      have distinct : pages.Nodup :=
        List.nodup_range.sublist ((List.take_sublist _ _).trans List.filter_sublist)
      obtain ⟨sample, size, mem, covers⟩ :=
        sample_pages (pages := pages) hi (List.take_subset slots _)
      have over : Overflow slots count (finiteMax decoder sample) i :=
        ⟨hi, len ▸ distinct.length_le_of_subset covers⟩
      cases h : schedule slots count decoder sample with
      | no j => exact ⟨sample, j, len ▸ size, mem, h⟩
      | yes tape =>
        have ok := schedule_spec slots count decoder sample
        rw [h] at ok
        exact False.elim (over.not_fits (works_finite_iff.mp ok).fits)
  · rintro ⟨sample, i, _, mem, h⟩ ⟨tape, base, each⟩
    have fail := schedule_spec slots count decoder sample
    rw [h] at fail
    exact fail.2 ⟨tape, base, fun last member => each last (mem last member)⟩

/-- With only partial information, `none` means the lower bound fits but the
upper bound overflows. The bounds refer to the combined set of uses. -/
def assess (slots count : Nat) (lower upper : Lifetime) : Option Answer :=
  match solve slots count lower with
  | .no i => some (.no i)
  | .yes _ =>
    match solve slots count upper with
    | .yes tape => some (.yes tape)
    | .no _ => none

/-- The bounds need only cover comparisons at later arrivals within the program. -/
def Bounds (count : Nat) (decoder : Lifetime) (runs : Family) (lower upper : Lifetime) : Prop :=
  ∀ p i, p < i → i < count →
    (i ≤ lower p → Live decoder runs p i) ∧ (Live decoder runs p i → i ≤ upper p)

/-- Observed runs justify the lower bound. A separate proof that every possible
run lies below the supplied upper bound is needed to certify a positive answer. -/
theorem bounds_of_observations {sample : List Lifetime} {upper : Lifetime}
    (observed : ∀ last ∈ sample, runs last)
    (covers : ∀ last, runs last → ∀ p < count, last p ≤ upper p) :
    Bounds count decoder runs (finiteMax decoder sample) (fun p => max (decoder p) (upper p)) := by
  intro p i before hi
  constructor
  · intro lower
    rcases le_finiteMax_iff.mp lower with d | ⟨last, mem, alive⟩
    · exact .inl d
    exact .inr ⟨last, observed last mem, alive⟩
  · rintro (d | ⟨last, mem, alive⟩)
    · exact Nat.le_trans d (Nat.le_max_left ..)
    exact Nat.le_trans (Nat.le_trans alive (covers last mem p (Nat.lt_trans before hi)))
      (Nat.le_max_right ..)

theorem assess_none_iff (slots count : Nat) (lower upper : Lifetime) :
    assess slots count lower upper = none ↔ Fits slots count lower ∧ ¬ Fits slots count upper := by
  unfold assess
  have lo := solve_spec slots count lower
  generalize solve slots count lower = ans at lo ⊢
  cases ans with
  | no i => simp [Overflow.not_fits lo]
  | yes t =>
    have h := solve_spec slots count upper
    generalize solve slots count upper = answer at h ⊢
    cases answer with
    | no i => simp [PageSchedule.Valid.fits (show Valid slots count lower t from lo), Overflow.not_fits h]
    | yes tape => simp [PageSchedule.Valid.fits (show Valid slots count upper tape from h)]

/-- If every possibly live page at every later arrival has a witness,
the partial checker always decides. The witnesses may be different runs. -/
theorem assess_complete {lower upper : Lifetime}
    (covered : ∀ p i, p < i → i < count → i ≤ upper p → i ≤ lower p) :
    assess slots count lower upper ≠ none := by
  intro uncertain
  obtain ⟨fits, blocked⟩ := (assess_none_iff ..).mp uncertain
  obtain ⟨_, valid⟩ := (PageSchedule.feasible_iff ..).mpr fits
  exact blocked (valid_of_le valid covered).fits

theorem assess_spec {lower upper : Lifetime} (bounds : Bounds count decoder runs lower upper) :
    match assess slots count lower upper with
    | some (.yes tape) => Works slots count decoder runs tape
    | some (.no i) => Overflow slots count lower i ∧ ¬ ∃ tape, Works slots count decoder runs tape
    | none => Fits slots count lower ∧ ¬ Fits slots count upper := by
  unfold assess
  have lo := solve_spec slots count lower
  generalize solve slots count lower = ans at lo ⊢
  cases ans with
  | no i =>
    have over : Overflow slots count lower i := lo
    refine ⟨over, ?_⟩
    rintro ⟨tape, ok⟩
    apply over.not_fits
    apply PageSchedule.Valid.fits
    apply valid_of_le (works_iff.mp ok)
    exact fun p i before hi live => (le_envelope_iff hi).mpr ((bounds p i before hi).1 live)
  | yes t =>
    have h := solve_spec slots count upper
    generalize solve slots count upper = answer at h ⊢
    cases answer with
    | no i => exact ⟨PageSchedule.Valid.fits (show Valid slots count lower t from lo), Overflow.not_fits h⟩
    | yes tape =>
      apply works_iff.mpr
      apply valid_of_le (show Valid slots count upper tape from h)
      exact fun p i before hi live => (bounds p i before hi).2 ((le_envelope_iff hi).mp live)

-- Each execution alone fits in two slots but their shared tape would have
-- to preserve both older pages on arrival of page 2.
example :
    let a := fun p => if p = 0 then 2 else p
    let b := fun p => if p = 1 then 2 else p
    schedule 2 3 id [a] = .yes [1] ∧
    schedule 2 3 id [b] = .yes [0] ∧
    schedule 2 3 id [a, b] = .no 2 ∧
    schedule 2 3 a [b] = .no 2 ∧
    assess 2 3 a (finiteMax id [a, b]) = none := by decide

-- Even without execution reads, decoder match sources can force overflow.
example : schedule 2 3 (fun _ => 2) [] = .no 2 := by decide

end RegScript.UniversalSchedule
