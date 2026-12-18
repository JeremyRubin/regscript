import RegScript.ZstdNativeFse

/-! FSE workspace coverage. The count parser supplies a frequency list,
the spread visits every non-tail position, and all generated transitions
stay within the same initialized table. -/
namespace RegScript.Zstd

private def writeSymbol (p : Nat × Nat) (acc : Array Nat) :
    Option (ForInStep (Array Nat)) :=
  some (.yield (acc.setIfInBounds p.1 p.2))

private theorem written {pairs : List (Nat × Nat)} {a b : Array Nat}
    (ok : forIn pairs a writeSymbol = some b) :
    b.size = a.size ∧ ∀ i s, b[i]? = some s →
      (i ∈ pairs.map Prod.fst ∨ a[i]? ≠ some s) → s ∈ pairs.map Prod.snd := by
  induction pairs generalizing a with
  | nil =>
    simp at ok
    subst b
    simp
  | cons pair rest ih =>
    simp only [List.forIn_cons, writeSymbol, bind, Option.bind_some] at ok
    obtain ⟨size, covered⟩ := ih ok
    refine ⟨by simpa using size, ?_⟩
    intro i s cell changed
    have lt : i < a.size := by
      have hi := (Array.getElem?_eq_some_iff.mp cell).choose
      simpa [size] using hi
    simp only [List.map_cons, List.mem_cons] at changed ⊢
    by_cases h : pair.1 = i
    · by_cases v : s = pair.2
      · exact Or.inl v
      · exact Or.inr (covered i s cell (Or.inr (by
          rw [Array.getElem?_setIfInBounds, if_pos h, h, if_pos lt]
          exact fun eq => v (Option.some.inj eq.symm))))
    · apply Or.inr
      apply covered i s cell
      rw [Array.getElem?_setIfInBounds, if_neg h]
      grind

private theorem spread_symbols {slots positive : List Nat} {a symbols : Array Nat}
    (perm : slots.Perm (List.range positive.length))
    (size : a.size = positive.length)
    (ok : forIn (slots.zip positive) a writeSymbol = some symbols) :
    symbols.size = positive.length ∧ ∀ s ∈ symbols, s ∈ positive := by
  have same : slots.length = positive.length := by simpa using perm.length_eq
  obtain ⟨shape, covered⟩ := written ok
  refine ⟨shape.trans size, ?_⟩
  intro s mem
  obtain ⟨i, hit⟩ := Array.mem_iff_getElem?.mp mem
  have bound := (Array.getElem?_eq_some_iff.mp hit).choose
  rw [List.map_fst_zip (by omega), List.map_snd_zip (by omega)] at covered
  exact covered i s hit (Or.inl (perm.mem_iff.mpr (List.mem_range.mpr (by omega))))

private def positiveSymbols (freq : List Int) :=
  freq.zipIdx.flatMap fun (f, s) => List.replicate f.toNat s

private def rareSymbols (freq : List Int) :=
  (freq.zipIdx.filterMap fun (f, s) => if f = -1 then some s else none).reverse

private theorem liveFrequency {freq : List Int} {s limit : Nat}
    (positive : 0 < limit) (range : freq.all fun f => -1 ≤ f && f ≤ limit)
    (used : s ∈ positiveSymbols freq ∨ s ∈ rareSymbols freq) :
    ∃ n, (freq.map Int.natAbs).toArray[s]? = some n ∧ 0 < n ∧ n ≤ limit := by
  have live : ∃ f, freq[s]? = some f ∧ f ≠ 0 := by
    rcases used with pos | rare
    · obtain ⟨⟨f,i⟩, mem, hit⟩ := List.mem_flatMap.mp pos
      obtain ⟨nonzero, rfl⟩ := List.mem_replicate.mp hit
      exact ⟨f, List.mem_zipIdx_iff_getElem?.mp mem, by omega⟩
    · obtain ⟨⟨f,i⟩, mem, eq⟩ := List.mem_filterMap.mp (List.mem_reverse.mp rare)
      change (if f = -1 then some i else none) = some s at eq
      split at eq
      · obtain rfl := Option.some.inj eq
        exact ⟨f, List.mem_zipIdx_iff_getElem?.mp mem, by omega⟩
      · contradiction
  obtain ⟨f, read, ne⟩ := live
  have bound := List.all_eq_true.mp range _ (List.mem_of_getElem? read)
  simp at bound
  refine ⟨f.natAbs, by simp [read], by omega, ?_⟩
  omega

private def assignEntry (log s : Nat) (acc : Array Nat × Array Entry) :
    Option (ForInStep (Array Nat × Array Entry)) := do
  let state ← acc.1[s]?
  let bits := log - state.log2
  let e : Entry := ⟨state * 2 ^ bits - 2^log, s, bits⟩
  return .yield (acc.1.setIfInBounds s (state + 1), acc.2.push e)

/-- Every suffix selected after reading a table entry maps to another
initialized state of that same table. -/
def Entry.Valid (e : Entry) (log alphabet : Nat) : Prop :=
  e.symbol < alphabet ∧ e.bits ≤ log ∧ e.base + 2 ^ e.bits ≤ 2 ^ log

private theorem generated {log alphabet s state : Nat} (sym : s < alphabet)
    (pos : 0 < state) (lt : state < 2 * 2^log) :
    let bits := log - state.log2
    Entry.Valid ⟨state * 2^bits - 2^log, s, bits⟩ log alphabet := by
  -- For any state in [1,2*size), take a frequency f covering the
  -- state. The transition depends only on the state, not on f.
  let f := min state (2^log)
  have fit : f ≤ ZstdFse.size log := Nat.min_le_right ..
  have index : state - f < f := by unfold f; omega
  let bits := log - state.log2
  have p := Nat.two_pow_pos bits
  have suf : 2^bits - 1 < 2 ^ (log - (f + (state-f)).log2) := by
    rw [Nat.add_sub_of_le (Nat.min_le_left ..)]
    exact Nat.sub_lt p (by decide)
  have bound := ZstdFse.transition_bound fit index suf
  rw [Nat.add_sub_of_le (Nat.min_le_left ..)] at bound
  simp only [ZstdFse.size] at bound
  exact ⟨sym, Nat.sub_le .., by dsimp only [bits] at *; omega⟩

private theorem assignEntries {log alphabet : Nat} {symbols : List Nat}
    {acc final : Array Nat × Array Entry}
    (shape : acc.1.size = alphabet)
    (live : ∀ s ∈ symbols, ∃ n, acc.1[s]? = some n ∧ 0 < n ∧ n + symbols.length ≤ 2 * 2^log)
    (prior : ∀ e ∈ acc.2, e.Valid log alphabet)
    (ok : forIn symbols acc (assignEntry log) = some final) :
    final.2.size = acc.2.size + symbols.length ∧
    ∀ e ∈ final.2, e.Valid log alphabet := by
  induction symbols generalizing acc with
  | nil =>
    simp at ok
    subst final
    exact ⟨rfl, prior⟩
  | cons s tail ih =>
    obtain ⟨state, read, pos, limit⟩ := live s (by simp)
    have bound := (Array.getElem?_eq_some_iff.mp read).choose
    simp only [List.length_cons] at limit
    simp only [List.forIn_cons, assignEntry, bind, pure, read, Option.bind_some] at ok
    suffices result : final.2.size = acc.2.size + 1 + tail.length ∧
        ∀ e ∈ final.2, e.Valid log alphabet from
      ⟨by simp [result.1, Nat.add_assoc, Nat.add_comm 1], result.2⟩
    let bits := log - state.log2
    let entry : Entry := ⟨state * 2^bits - 2^log, s, bits⟩
    rw [← Array.size_push (xs := acc.2) entry]
    refine ih ?_ ?_ ?_ ok
    · simpa using shape
    · intro v hv
      obtain ⟨n, existing, positive, room⟩ := live v (List.mem_cons_of_mem _ hv)
      simp only [Array.getElem?_setIfInBounds, List.length_cons, if_pos bound] at *
      by_cases same : s = v
      · exact ⟨state+1, by rw [if_pos same], by omega, by omega⟩
      · exact ⟨n, by rw [if_neg same]; exact existing, positive, by omega⟩
    · intro e he
      rcases Array.mem_push.mp he with old | rfl
      · exact prior _ old
      · exact generated (by omega) pos (by omega)

def Table.Valid (t : Table) (alphabet maxLog : Nat) : Prop :=
  t.log ≤ maxLog ∧ t.entries.size = 2^t.log ∧
    ∀ e ∈ t.entries, e.Valid t.log alphabet

/-- The placement is a permutation, so no initial contents of the
workspace affect the symbols selected by the transition loop. -/
theorem buildFse_valid {log freq table} (ok : buildFse log freq = some table) :
    table.Valid freq.length log := by
  simp only [buildFse, buildWith, assemble, bind, pure, Option.some.injEq, Option.bind_eq_some_iff]
    at ok
  obtain ⟨_, logOk, _, range, _, _, _, total, slots, fill, symbols, placed, final, built, rfl⟩ := ok
  simp [guard] at logOk range total
  have normalized : (positiveSymbols freq).length + (rareSymbols freq).length =
      ZstdFse.size log := by simpa [positiveSymbols, rareSymbols] using total
  obtain ⟨order, perm⟩ := ZstdFse.fill_eq logOk.1 logOk.2 normalized
  obtain rfl := Option.some.inj (fill.symm.trans order)
  obtain ⟨size, assigned⟩ := spread_symbols perm (by simp [positiveSymbols]) placed
  let init : Array Nat × Array Entry := ((freq.map Int.natAbs).toArray, #[])
  let all := (symbols ++ (rareSymbols freq).toArray).toList
  have len : all.length = 2^log := by
    simpa only [all, Array.length_toList, Array.size_append, List.size_toArray,
      size, ZstdFse.size] using normalized
  have live : ∀ s ∈ all, ∃ n, init.1[s]? = some n ∧ 0 < n ∧ n + all.length ≤ 2 * 2^log := by
    intro s mem
    have used : s ∈ positiveSymbols freq ∨ s ∈ rareSymbols freq := by
      simp [all] at mem
      exact mem.imp_left (assigned s)
    obtain ⟨n, get, pos, bounded⟩ :=
      liveFrequency (Nat.two_pow_pos log) (by simpa [ZstdFse.size] using range) used
    exact ⟨n, get, pos, by omega⟩
  rw [← Array.forIn_toList] at built
  obtain ⟨bound, valid⟩ := assignEntries (alphabet := freq.length)
    (by simp [init]) live (by simp [init]) built
  exact ⟨Nat.le_refl _, by simpa [init, len] using bound, valid⟩

private theorem count_bound {read input alphabet pos remaining counts fuel freq stop}
    (room : counts.size ≤ alphabet)
    (ok : distribution read input alphabet pos remaining counts fuel = some (freq, stop)) :
    freq.length ≤ alphabet := by
  induction fuel generalizing pos remaining counts with
  | zero => contradiction
  | succ n ih =>
    simp only [distribution] at ok
    split at ok
    · simp at ok
      simpa [← ok.1] using room
    · simp only [bind, Option.bind_eq_some_iff] at ok
      obtain ⟨_, fit, _, _, step⟩ := ok
      simp [guard] at fit
      split at step <;> simp only [Option.bind_eq_some_iff] at step
      all_goals
        obtain ⟨_, _, tail⟩ := step
        split at tail
        · simp [guard, Option.bind_eq_some_iff] at tail
          obtain ⟨_, _, _, room', next⟩ := tail
          apply ih _ next
          simp
          omega
        · apply ih _ tail
          simp
          omega

theorem readFse_valid {read input maxLog alphabet table tail}
    (ok : readFse read input maxLog alphabet = some (table, tail)) :
    table.Valid alphabet maxLog := by
  simp [readFse, readFseWith, guard, Option.bind_eq_some_iff] at ok
  obtain ⟨_, _, limit, _, _, done, table, built, rfl, _⟩ := ok
  have count := count_bound (by simp) done
  obtain ⟨size, initialized, safe⟩ := buildFse_valid built
  refine ⟨by omega, initialized, ?_⟩
  intro e he
  obtain ⟨idx, width, fit⟩ := safe e he
  exact ⟨by omega, width, fit⟩

theorem nativeReadFse_valid {input maxLog alphabet table tail}
    (ok : nativeReadFse input maxLog alphabet = some (table, tail)) :
    table.Valid alphabet maxLog := by
  rw [nativeReadFse_eq] at ok
  exact readFse_valid ok

/-- An initial state or a transition suffix fits its field. Both ways
of indexing a table reach initialized entries and bounded symbols. -/
theorem Table.Valid.start {table : Table} {alphabet maxLog index : Nat}
    (valid : table.Valid alphabet maxLog) (fits : index < 2^table.log) :
    ∃ e, table.entries[index]? = some e ∧ e.Valid table.log alphabet := by
  have bound : index < table.entries.size := by rwa [valid.2.1]
  exact ⟨_, Array.getElem?_eq_getElem bound, valid.2.2 _ (Array.getElem_mem ..)⟩

theorem Table.Valid.next {table : Table} {alphabet maxLog suffix : Nat} {e : Entry}
    (valid : table.Valid alphabet maxLog) (current : e ∈ table.entries)
    (fits : suffix < 2^e.bits) :
    ∃ next, table.entries[e.base + suffix]? = some next ∧ next.Valid table.log alphabet :=
  valid.start (by have := (valid.2.2 e current).2.2; omega)

end RegScript.Zstd
