import Std

/-! The count and placement loops of `read_fse` and `build_fse` in the
compact Zstd decoder. Each normalized frequency of −1 occupies one tail
state. Positive frequencies give the remaining number of writes in
symbol order. -/
namespace RegScript.ZstdFse

def radix (remaining : Nat) := 2 ^ (remaining + 1).log2

def threshold (remaining : Nat) := 2 * radix remaining - remaining - 2

/-- The extra bit is read only for values at or above the threshold. -/
def readCount (remaining low : Nat) (extra : Bool) :=
  if low ≥ threshold remaining ∧ extra then low + (radix remaining - threshold remaining)
  else low

/-- A zero codes a frequency of −1 and takes one tail slot. One codes
zero frequency. Larger values consume their value minus one. -/
def tailSlot (value : Nat) := if value = 0 then 1 else 0

/-- All subtractions forming the threshold, applying the extra bit and
debiting the remaining states stay in range. -/
theorem readCount_bound {remaining low : Nat} (live : 0 < remaining)
    (fits : low < radix remaining) (extra : Bool) :
    let value := readCount remaining low extra
    remaining + 2 ≤ 2 * radix remaining ∧ threshold remaining ≤ radix remaining ∧
      value ≤ remaining + 1 ∧ value - 1 + tailSlot value ≤ remaining := by
  have lo := Nat.log2_self_le (Nat.succ_ne_zero remaining)
  have hi := Nat.lt_log2_self (n := remaining + 1)
  rw [Nat.pow_succ] at hi
  change radix remaining ≤ remaining + 1 at lo
  change remaining + 1 < radix remaining * 2 at hi
  simp only [readCount, tailSlot, threshold]
  grind

/-- Account for the fields returned by successful bit reads. A run of
skipped zero frequencies contributes no mass and is omitted from the trace. -/
def totals (remaining : Nat) : List (Nat × Bool) → Option (Nat × Nat)
  | [] => if remaining = 0 then some (0, 0) else none
  | (low, extra) :: rest =>
    if 0 < remaining ∧ low < radix remaining then
      let value := readCount remaining low extra
      let p := value - 1
      let r := tailSlot value
      (totals (remaining - (p + r)) rest).map fun (a, b) => (a + p, b + r)
    else none

theorem totals_normalized {remaining positive rare : Nat} {fields : List (Nat × Bool)}
    (ok : totals remaining fields = some (positive, rare)) : positive + rare = remaining := by
  induction fields generalizing remaining positive rare with
  | nil =>
    simp only [totals] at ok
    split at ok
    · simp at ok
      omega
    · contradiction
  | cons head rest ih =>
    obtain ⟨low, extra⟩ := head
    simp only [totals] at ok
    split at ok
    · rename_i fits
      have bound := readCount_bound fits.1 fits.2 extra
      obtain ⟨⟨a, b⟩, tail, eq⟩ := Option.map_eq_some_iff.mp ok
      have mass := ih tail
      simp only [Prod.mk.injEq] at eq
      dsimp only at bound
      omega
    · contradiction

def size (log : Nat) := 2 ^ log

/-- A symbol with frequency f has f states numbered f through 2f-1.
The per-entry shift and base in build_fse map every possible bit
suffix into the allocated table. Rare symbols use f = 1. -/
theorem transition_bound {log f index suffix : Nat} (room : f ≤ size log)
    (entry : index < f)
    (bitsFit : suffix < 2 ^ (log - (f + index).log2)) :
    let state := f + index
    let bits := log - state.log2
    let scaled := state * 2 ^ bits
    size log ≤ scaled ∧ scaled - size log + suffix < size log := by
  let state := f + index
  have low := Nat.log2_self_le (show state ≠ 0 by unfold state; omega)
  have high := Nat.lt_log2_self (n := state)
  have lt : state < 2 ^ (log + 1) := by
    rw [Nat.pow_succ]
    unfold state
    unfold size at room
    omega
  have width : state.log2 ≤ log := by
    apply Nat.le_of_not_gt
    intro bad
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show log + 1 ≤ state.log2 by omega)
    omega
  have lower := Nat.mul_le_mul_right (2 ^ (log - state.log2)) low
  have upper := Nat.mul_le_mul_right (2 ^ (log - state.log2))
    (show state + 1 ≤ 2 ^ (state.log2 + 1) from high)
  rw [← Nat.pow_add, Nat.add_sub_of_le width] at lower
  rw [Nat.add_mul, Nat.one_mul, ← Nat.pow_add,
    show state.log2 + 1 + (log - state.log2) = log + 1 by omega, Nat.pow_succ] at upper
  dsimp only [state, size] at *
  omega

def step (log : Nat) := (size log >>> 1) + (size log >>> 3) + 3

def advance (log pos : Nat) := (pos + step log) &&& (size log - 1)

def position (log i : Nat) := i * step log % size log

theorem advance_position (log i : Nat) :
    advance log (position log i) = position log (i + 1) := by
  simp only [advance, position, size, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_add_mod,
    Nat.add_mul, Nat.one_mul]

/-- Explicit modular inverses for the five table sizes in this profile. -/
private theorem step_inverse {log : Nat} (lo : 5 ≤ log) (hi : log ≤ 9) :
    ∃ inv, step log * inv % size log = 1 := by
  have : log = 5 ∨ log = 6 ∨ log = 7 ∨ log = 8 ∨ log = 9 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl
  · exact ⟨7, by decide⟩
  · exact ⟨3, by decide⟩
  · exact ⟨91, by decide⟩
  · exact ⟨11, by decide⟩
  · exact ⟨363, by decide⟩

/-- Starting at zero, the masked additions visit every state exactly once. -/
theorem cycle {log : Nat} (lo : 5 ≤ log) (hi : log ≤ 9) :
    ((List.range (size log)).map (position log)).Perm (List.range (size log)) := by
  obtain ⟨inv, h⟩ := step_inverse lo hi
  have inside := Nat.two_pow_pos log
  have undo (i : Nat) (lt : i < size log) : position log i * inv % size log = i := by
    rw [position, Nat.mod_mul_mod, Nat.mul_assoc, ← Nat.mul_mod_mod, h, Nat.mul_one,
      Nat.mod_eq_of_lt lt]
  have distinct : ((List.range (size log)).map (position log)).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ List.nodup_range
    intro i j bi bj ne eq
    exact ne (by rw [← undo i (List.mem_range.mp bi), eq, undo j (List.mem_range.mp bj)])
  apply (List.perm_ext_iff_of_nodup distinct List.nodup_range).mpr
  intro i
  rw [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨j, _, rfl⟩
    exact Nat.mod_lt _ inside
  · intro lt
    refine ⟨i * inv % size log, List.mem_range.mpr (Nat.mod_lt _ inside), ?_⟩
    rw [position, Nat.mod_mul_mod, Nat.mul_assoc, Nat.mul_comm inv, ← Nat.mul_mod_mod,
      h, Nat.mul_one, Nat.mod_eq_of_lt lt]

/-- One unit of fuel per masked addition, including each skipped tail slot.
After the last write the C do-while must still reach a non-tail slot. -/
def walk (log high pos left : Nat) : Nat → Option (List Nat)
  | 0 => if pos < high ∧ left = 0 then some [] else none
  | fuel+1 =>
    if pos < high then
      if left = 0 then some []
      else (walk log high (advance log pos) (left - 1) fuel).map (pos :: ·)
    else walk log high (advance log pos) left fuel

private theorem walk_positions (log high i fuel : Nat)
    (stop : position log (i + fuel) < high) :
    let slots := ((List.range' i fuel).map (position log)).filter (· < high)
    walk log high (position log i) slots.length fuel = some slots := by
  induction fuel generalizing i with
  | zero => simpa [walk] using stop
  | succ n ih =>
    have tail := ih (i + 1) (by rwa [show i + 1 + n = i + (n + 1) by omega])
    by_cases valid : position log i < high
    · simpa [List.range'_succ, valid, walk, advance_position] using
        congrArg (Option.map (position log i :: ·)) tail
    · simpa [List.range'_succ, valid, walk, advance_position] using tail

def fill (log positive rare : Nat) : Option (List Nat) :=
  if positive = 0 then some [] else walk log (size log - rare) 0 positive (size log)

/-- The wire rule lists the non-tail states in modular step order. -/
def spread (log positive : Nat) :=
  ((List.range (size log)).map (position log)).filter (· < positive)

/-- The masked traversal visits exactly the non-tail states, in order,
including the final advance required after the last positive write. -/
theorem fill_eq {log positive rare : Nat} (lo : 5 ≤ log) (hi : log ≤ 9)
    (normalized : positive + rare = size log) :
    fill log positive rare = some (spread log positive) ∧
      (spread log positive).Perm (List.range positive) := by
  by_cases empty : positive = 0
  · simp [fill, spread, empty]
  have small : ((List.range (size log)).filter (· < positive)) = List.range positive := by
    rw [← normalized, List.range_add, List.filter_append]
    have yes : (List.range positive).filter (· < positive) = List.range positive :=
      List.filter_eq_self.mpr (by simp)
    have no : ((List.range rare).map (positive + ·)).filter (· < positive) = [] :=
      List.filter_eq_nil_iff.mpr (by simp)
    rw [yes, no, List.append_nil]
  have perm := (cycle lo hi).filter (· < positive)
  rw [small] at perm
  have enough := walk_positions log positive 0 (size log) (by
    simp [position, Nat.mul_mod_right, Nat.pos_of_ne_zero empty])
  simp only [← List.range_eq_range', perm.length_eq, List.length_range, position,
    Nat.zero_mul, Nat.zero_mod] at enough
  refine ⟨?_, perm⟩
  simpa only [fill, spread, if_neg empty, show size log - rare = positive by omega] using enough

/-- Given normalized totals, a single traversal (at most 512 advances)
suffices to fill every non-tail state exactly once, including the case
where all states have been reserved for low-probability symbols. -/
theorem fill_ok {log positive rare : Nat} (lo : 5 ≤ log) (hi : log ≤ 9)
    (normalized : positive + rare = size log) :
    size log ≤ 512 ∧ ∃ slots, fill log positive rare = some slots ∧
      slots.Perm (List.range positive) :=
  ⟨Nat.pow_le_pow_right (by decide : 0 < 2) hi, _, fill_eq lo hi normalized⟩

/-- Successful count decoding supplies the normalization needed by placement. -/
theorem read_fill_ok {log positive rare : Nat} {fields : List (Nat × Bool)}
    (lo : 5 ≤ log) (hi : log ≤ 9)
    (ok : totals (size log) fields = some (positive, rare)) :
    size log ≤ 512 ∧ ∃ slots, fill log positive rare = some slots ∧
      slots.Perm (List.range positive) :=
  fill_ok lo hi (totals_normalized ok)

-- One tail slot leaves 31 states. The second field needs the extra bit.
example : totals 32 [(0, false), (31, true)] = some (31, 1) := by decide
example : totals 32 [(0, false), (31, false)] = none := by decide

end RegScript.ZstdFse
