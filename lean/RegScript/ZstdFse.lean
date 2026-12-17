import Std

/-! The state placement loop of `build_fse` in the compact Zstd study.
Each normalized frequency of −1 occupies one tail state. Positive
frequencies give the remaining number of writes in symbol order. -/
namespace RegScript.ZstdFse

def size (log : Nat) := 2 ^ log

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

/-- Given normalized totals, a single traversal (at most 512 advances)
suffices to fill every non-tail state exactly once, including the case
where all states have been reserved for low-probability symbols. -/
theorem fill_ok {log positive rare : Nat} (lo : 5 ≤ log) (hi : log ≤ 9)
    (normalized : positive + rare = size log) :
    size log ≤ 512 ∧ ∃ slots, fill log positive rare = some slots ∧
      slots.Perm (List.range positive) := by
  refine ⟨Nat.pow_le_pow_right (by decide : 0 < 2) hi, ?_⟩
  by_cases empty : positive = 0
  · exact ⟨[], by simp [fill, empty]⟩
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
  refine ⟨_, ?_, perm⟩
  simpa only [fill, if_neg empty, show size log - rare = positive by omega] using enough

end RegScript.ZstdFse
