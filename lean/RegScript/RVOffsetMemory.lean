import RegScript.RVOffset
import RegScript.RVRam

namespace RegScript.RVOffset
open RV64 Zstd

structure Holds (mem : RAM) (p : Nat) (r : Recent) : Prop where
  first : readLE mem 4 p = r.first
  second : readLE mem 4 (p+4) = r.second
  third : readLE mem 4 (p+8) = r.third

theorem Holds.bounds {mem : RAM} {p : Nat} {r : Recent} (held : Holds mem p r) :
    r.first < 2^32 ∧ r.second < 2^32 ∧ r.third < 2^32 := by
  rw [← held.first, ← held.second, ← held.third]
  exact ⟨read_fits _ 4 _, read_fits _ 4 _, read_fits _ 4 _⟩

private theorem preserved (mem : RAM) (p v q : Nat) (apart : q+4 ≤ p ∨ p+4 ≤ q) :
    readLE (storeLE mem 4 p v) 4 q = readLE mem 4 q :=
  read_same _ _ fun _ _ _ => store_outside _ _ _ _ _ (by omega)

/-- The first entry is read before its replacement overwrites it. -/
private theorem replace_effect {mem : RAM} {p offset : Nat} {r : Recent}
    (held : Holds mem p r) (small : offset < 2^32) :
    let es := replacePair p r.first offset
    consistent es mem ∧ Holds (applyStores es mem) p ⟨offset, r.first, r.third⟩ ∧
      ∀ i, i < p ∨ p+12 ≤ i → applyStores es mem i = mem i := by
  simp only [replacePair, consistent, applyStores, held.first, true_and]
  refine ⟨⟨?_, read_store _ 4 _ _ held.bounds.1, ?_⟩, ?_⟩
  · rw [preserved _ _ _ _ (by omega), read_store _ 4 _ _ small]
  · rw [preserved _ _ _ _ (by omega), preserved _ _ _ _ (by omega), held.third]
  · intro i outside
    rw [store_outside _ _ _ _ _ (by omega), store_outside _ _ _ _ _ (by omega)]

/-- Moving the second entry to the third leaves the earlier words
available to the subsequent pair replacement. -/
private theorem push_effect {mem : RAM} {p offset : Nat} {r : Recent}
    (held : Holds mem p r) (small : offset < 2^32) :
    let es := push p r offset
    consistent es mem ∧ Holds (applyStores es mem) p ⟨offset, r.first, r.second⟩ ∧
      ∀ i, i < p ∨ p+12 ≤ i → applyStores es mem i = mem i := by
  have saved : Holds (storeLE mem 4 (p+8) r.second) p ⟨r.first, r.second, r.second⟩ :=
    ⟨(preserved _ _ _ _ (by omega)).trans held.first,
      (preserved _ _ _ _ (by omega)).trans held.second, read_store _ 4 _ _ held.bounds.2.1⟩
  obtain ⟨reads, words, outside⟩ := replace_effect saved small
  refine ⟨⟨held.second, reads⟩, words, ?_⟩
  intro i away
  exact (outside i away).trans (store_outside _ _ _ _ _ (by omega))

/-- Each load agrees with the history in RAM. The stores establish
all three new distances and leave bytes outside the array intact. -/
theorem memory_effect {mem : RAM} {p : Nat} {r : Recent} (value : Offset) (noLit : Bool)
    (small : value.val < 2^32) (positive : 0 < r.first) (held : Holds mem p r) :
    let es := events p value noLit r
    consistent es mem ∧ Holds (applyStores es mem) p (resolve value noLit r) ∧
      ∀ i, i < p ∨ p+12 ≤ i → applyStores es mem i = mem i := by
  obtain ⟨first, second, third⟩ := held.bounds
  have swap := replace_effect held second
  have rotate := push_effect held third
  have decrease := push_effect held (Nat.lt_trans (Nat.sub_lt positive Nat.zero_lt_one) first)
  obtain ⟨v, hv⟩ := value
  have cases : v = 1 ∨ v = 2 ∨ v = 3 ∨ 3 < v := by omega
  rcases cases with rfl | rfl | rfl | fresh
  · cases noLit
    · exact ⟨⟨held.first, trivial⟩, held, fun _ _ => rfl⟩
    · exact ⟨⟨held.second, swap.1⟩, swap.2⟩
  · cases noLit
    · exact ⟨⟨held.second, swap.1⟩, swap.2⟩
    · exact ⟨⟨held.third, rotate.1⟩, rotate.2⟩
  · cases noLit
    · exact ⟨⟨held.third, rotate.1⟩, rotate.2⟩
    · exact ⟨⟨held.first, decrease.1⟩, decrease.2⟩
  · simp [events, fresh, resolve, RestrictedC.resolveProgram, RestrictedC.OffsetProgram.eval,
      RestrictedC.OffsetProgram.index, Nat.not_le.mpr fresh]
    exact push_effect held (Nat.lt_of_le_of_lt (Nat.sub_le v 3) small)

/-- The caller provides the address of the three recent offsets. The
linked leaf returns the new first distance and updates the array in
place, leaving the rest of RAM unchanged. -/
theorem drive_resolve (regs : Registers) (value : Offset) (noLit : Bool)
    {mem : RAM} {p : Nat} {r : Recent}
    (room : p+12 ≤ 2^64) (small : value.val < 2^32) (positive : 0 < r.first)
    (held : Holds mem p r) :
    let result := (call3 resolveOffsetBytes 18 (sx 32 value.val) noLit.toNat p regs).drive mem
    result.1 = .ret (sx 32 (resolve value noLit r).first) ∧
      Holds result.2 p (resolve value noLit r) ∧
      ∀ i, i < p ∨ p+12 ≤ i → result.2 i = mem i := by
  obtain ⟨reads, updated, outside⟩ := memory_effect value noLit small positive held
  have trace := call_resolve regs value noLit r room small positive held.bounds
  dsimp only
  rw [matches_drive trace reads]
  exact ⟨rfl, updated, outside⟩

/-- On each accepted sequence the offset field fits the ABI, and
the helper returns the exact distance used by the decoder. -/
theorem drive_step {input tables st left litLeft room} {recent : Recent} {n cmd}
    (regs : Registers) {mem : RAM} {p : Nat} (space : p+12 ≤ 2^64)
    (positive : 0 < recent.first) (held : Holds mem p recent)
    (step : seqStep seqOps wordRead input tables st left litLeft room recent n = some cmd) :
    ∃ o, tables.of.entries[st.of]? = some o ∧ o.symbol ≤ 17 ∧ o.symbol ≤ left ∧
      let value := 2^o.symbol + wordRead input (left-o.symbol) o.symbol
      let result := (call3 resolveOffsetBytes 18 value (cmd.step.literals == 0).toNat p regs).drive mem
      value < 2^18 ∧ result.1 = .ret (sx 32 cmd.step.distance) ∧
        Holds result.2 p cmd.recent ∧
        ∀ i, i < p ∨ p+12 ≤ i → result.2 i = mem i := by
  simp [seqStep, seqOps, guard, Option.bind_eq_some_iff] at step
  obtain ⟨_, _, o, entry, _, _, cap, _, _, _, _, x, _, _, _, fields, _, _, _, _, _, rest⟩ := step
  have source : o.symbol ≤ left ∧ wordRead input (left-o.symbol) o.symbol = x := by
    simp [three, guard, Option.bind_eq_some_iff] at fields
    grind
  refine ⟨o, entry, cap, source.1, ?_⟩
  dsimp only
  rw [source.2]
  have bounded : x < 2^o.symbol := by
    rw [← source.2, wordRead]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
  let value : Offset := ⟨2^o.symbol + x, Nat.add_pos_left (Nat.two_pow_pos _) _⟩
  have small : 2^o.symbol + x < 2^18 := by
    have up : 2^o.symbol ≤ 2^17 := Nat.pow_le_pow_right (by decide) cap
    omega
  have abi : sx 32 value.val = 2^o.symbol+x := if_pos (by change 2^o.symbol+x < _; omega)
  have resolved := drive_resolve regs value (cmd.step.literals == 0) space
    (by change 2^o.symbol+x < _; omega) positive held
  rw [abi] at resolved
  have effect : cmd.recent = resolve value (cmd.step.literals == 0) recent ∧
      cmd.step.distance = cmd.recent.first := by
    split at rest
    · simp [Option.bind_eq_some_iff] at rest
      obtain ⟨_, rfl⟩ := rest
      exact ⟨rfl, rfl⟩
    · simp [Option.bind_eq_some_iff] at rest
      obtain ⟨_, _, _, _, _, _, rfl⟩ := rest
      exact ⟨rfl, rfl⟩
  rw [effect.2, effect.1]
  exact ⟨small, resolved⟩

end RegScript.RVOffset
