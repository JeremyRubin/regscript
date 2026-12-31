import WalkExecMoveBank

/-! Track the physical slot of each live bank value after one operation.
  A retained value must come from an untouched slot, even on wraparound. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

/-- Which physical slots have newly installed contents. A push or
    indexed edit changes one slot, a trim changes none, and LOADPATH
    installs one slot for each authenticated sibling. -/
abbrev BankChanges := Nat → Bytes → Prop

def BankChanges.none : BankChanges := fun _ _ => False

def BankChanges.slot (i : Nat) (xs : Bytes) : BankChanges :=
  fun j ys => (i,xs) = (j,ys)

def BankIndices (old values : List Bytes) (first next capacity : Nat)
    (change : BankChanges) :=
  ∀ j xs, values[j]? = some xs →
    let i := Deque.index next j capacity
    change i xs ∨ ((∀ ys, ¬ change i ys) ∧
      ∃ k, old[k]? = some xs ∧ Deque.index first k capacity = i)

namespace BankIndices

variable {old : List Bytes} {first capacity : Nat}

theorem popFront (head : first < capacity) (fits : old.length ≤ capacity) :
    let next := Deque.index first 1 capacity
    next < capacity ∧ (old.drop 1).length ≤ capacity ∧
      BankIndices old (old.drop 1) first next capacity .none := by
  refine ⟨Deque.index_lt head (by omega), by simp; omega, ?_⟩
  intro j xs found
  have live := (List.getElem?_eq_some_iff.mp found).choose
  rw [List.length_drop] at live
  rw [List.getElem?_drop, Nat.add_comm] at found
  exact .inr ⟨by simp [BankChanges.none], j+1, found, (Deque.shift head (by omega)).symm⟩

theorem popBack (head : first < capacity) (fits : old.length ≤ capacity) :
    first < capacity ∧ old.dropLast.length ≤ capacity ∧
      BankIndices old old.dropLast first first capacity .none := by
  refine ⟨head, by rw [List.length_dropLast]; omega, ?_⟩
  intro j xs found
  have live := (List.getElem?_eq_some_iff.mp found).choose
  rw [List.length_dropLast] at live
  rw [List.dropLast_eq_take, List.getElem?_take_of_lt live] at found
  exact .inr ⟨by simp [BankChanges.none], j, found, rfl⟩

private theorem distinct {i j : Nat} (left : i < capacity) (right : j < capacity)
    (different : i ≠ j) (v : Bytes) :
    ∀ ys, ¬ BankChanges.slot (Deque.index first i capacity) v (Deque.index first j capacity) ys := by
  intro ys eq
  have same := congrArg Prod.fst (show (Deque.index first i capacity,v) = (Deque.index first j capacity,ys) from eq)
  rcases Nat.lt_or_gt_of_ne different with lt | gt
  · exact Deque.index_ne lt right same
  exact Deque.index_ne gt left same.symm

theorem replace (head : first < capacity) (fits : old.length ≤ capacity)
    {i : Nat} (live : i < old.length) (v : Bytes) :
    first < capacity ∧ (old.set i v).length ≤ capacity ∧
      BankIndices old (old.set i v) first first capacity (.slot (Deque.index first i capacity) v) := by
  refine ⟨head, by simpa, ?_⟩
  intro j xs found
  have bound := (List.getElem?_eq_some_iff.mp found).choose
  rw [List.length_set] at bound
  by_cases selected : i = j
  · subst j
    rw [List.getElem?_set_self live] at found
    rw [Option.some.inj found]
    exact .inl rfl
  rw [List.getElem?_set_ne selected] at found
  exact .inr ⟨distinct (by omega) (by omega) selected v, j, found, rfl⟩

theorem pushFront (head : first < capacity) (space : old.length < capacity) (v : Bytes) :
    let next := if first = 0 then capacity-1 else first-1
    next < capacity ∧ (v::old).length ≤ capacity ∧
      BankIndices old (v::old) first next capacity (.slot next v) := by
  intro next
  have valid : next < capacity := by unfold next; split <;> omega
  have initial : Deque.index next 0 capacity = next := by simp [Deque.index, valid]
  have advance : Deque.index next 1 capacity = first := by
    unfold Deque.index next
    split <;> split <;> omega
  refine ⟨valid, by rw [List.length_cons]; omega, ?_⟩
  intro j xs found
  cases j with
  | zero =>
    change some v = some xs at found
    exact .inl (by rw [initial, Option.some.inj found]; rfl)
  | succ j =>
    change old[j]? = some xs at found
    have live := (List.getElem?_eq_some_iff.mp found).choose
    refine .inr ⟨?_, j, found, ?_⟩
    · simpa only [initial] using distinct (first := next) (i := 0) (j := j+1)
        (capacity := capacity) (by omega) (by omega) (by omega) v
    exact (congrArg (fun n => Deque.index n j capacity) advance.symm).trans
      (Deque.shift valid (by omega))

private theorem extend {rest : List Bytes} {next : Nat} (v : Bytes)
    (head : next < capacity) (space : rest.length < capacity)
    (retained : BankIndices old rest first next capacity .none) :
    next < capacity ∧ (rest ++ [v]).length ≤ capacity ∧
      BankIndices old (rest ++ [v]) first next capacity
        (.slot (Deque.index next rest.length capacity) v) := by
  refine ⟨head, by simp; omega, ?_⟩
  intro j xs found
  by_cases live : j < rest.length
  · rw [List.getElem?_append_left live] at found
    rcases retained j xs found with impossible | ⟨_, same⟩
    · exact impossible.elim
    exact .inr ⟨distinct space (by omega) (by omega) v, same⟩
  have endPos := (List.getElem?_eq_some_iff.mp found).choose
  rw [List.length_append, List.length_singleton] at endPos
  have last : j = rest.length := by omega
  subst j
  rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at found
  change some v = some xs at found
  rw [Option.some.inj found]
  exact .inl rfl

theorem append (head : first < capacity) (space : old.length < capacity) (v : Bytes) :
    first < capacity ∧ (old ++ [v]).length ≤ capacity ∧
      BankIndices old (old ++ [v]) first first capacity
        (.slot (Deque.index first old.length capacity) v) :=
  extend v head space fun j _ found => .inr ⟨by simp [BankChanges.none], j, found, rfl⟩

theorem overwrite (head : first < capacity) (full : old.length = capacity) (v : Bytes) :
    let next := Deque.index first 1 capacity
    next < capacity ∧ (old.drop 1 ++ [v]).length ≤ capacity ∧
      BankIndices old (old.drop 1 ++ [v]) first next capacity
        (.slot (Deque.index first old.length capacity) v) := by
  intro next
  obtain ⟨valid, _, retained⟩ := popFront head (Nat.le_of_eq full)
  have space : (old.drop 1).length < capacity := by rw [List.length_drop]; omega
  have last : Deque.index next (old.drop 1).length capacity = Deque.index first old.length capacity := by
    rw [Deque.shift head space, List.length_drop, Nat.sub_add_cancel (by omega)]
  rw [← last]
  exact extend v valid space retained

end BankIndices

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
