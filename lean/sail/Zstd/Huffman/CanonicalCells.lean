import Zstd.Huffman.CanonicalState

/-! A symbol covers a contiguous interval of two-byte cells. Its
    writes cannot overlap the earlier entries of the same rank or
    any entry of a different rank. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block.Canonical

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {v : Registers} {a b : RAM} {ws before done rest past : List Nat}
  {first word n log x y i : Nat}

def stamp (v : Registers) (a : RAM) (first word : Nat) : Nat → RAM
  | 0 => a
  | n+1 => storeLE (stamp v a first word n) 2 (cell v (first+n)) word

theorem stamp.outside (v : Registers) (a : RAM) (first word n p : Nat)
    (away : p < cell v first ∨ cell v (first+n) ≤ p) :
    stamp v a first word n p = a p := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold cell at away
    rw [stamp,store_outside _ _ _ _ _ (by unfold cell; omega)]
    exact ih (by unfold cell; omega)

theorem stamp.read (v : Registers) (a : RAM) (first : Nat)
    (fits : word < 65536) (inside : i < n) :
    readLE (stamp v a first word n) 2 (cell v (first + i)) = word := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [stamp]
    by_cases last : n = i
    · subst n
      exact read_store _ _ _ _ fits
    refine (read_same 2 _ ?_).trans (ih (by omega))
    unfold cell
    exact fun p lo hi => store_outside _ _ _ _ _ (by omega)

private theorem prior (part : ws = done ++ x::rest) (pos : 0 < x)
    (earlier : done = before ++ y::past) (used : 0 < y) (inside : i < 2^(y-1)) :
    cursor ws before y + i < cursor ws done x ∨
      cursor ws done x+2^(x-1) ≤ cursor ws before y + i := by
  have beforeAll : ws = before ++ y::(past ++ x::rest) := by
    rw [part,earlier,List.append_assoc]; rfl
  rcases Nat.lt_trichotomy y x with lt | same | gt
  · have endPt := Nat.le_trans (cursor.bound beforeAll used) (rankStart.mono ws (by omega) lt)
    have start : rankStart ws x ≤ cursor ws done x := Nat.le_add_right ..
    left
    omega
  · subst y
    have count : before.count x+1 ≤ done.count x := by
      rw [earlier,List.count_append,List.count_cons_self]
      omega
    have skip := Nat.mul_le_mul_right (2^(x-1)) count
    rw [Nat.succ_mul] at skip
    unfold cursor
    rw [Nat.shiftLeft_eq,Nat.shiftLeft_eq]
    left
    omega
  have endPt := Nat.le_trans (cursor.bound part pos) (rankStart.mono ws (by omega) gt)
  have start : rankStart ws y ≤ cursor ws before y := Nat.le_add_right ..
  right
  omega

private theorem splitLast {after : List Nat} (eq : done ++ [x] = before ++ y::after) :
    (before = done ∧ y = x) ∨ ∃ past, done = before ++ y::past := by
  rcases List.eq_nil_or_concat after with rfl | ⟨past,z,rfl⟩
  · have e := (List.append_eq_append_iff_of_size_eq_right (ys := [x]) (zs := [y]) rfl).mp eq
    exact .inl ⟨e.1.symm,(List.cons.inj e.2).1.symm⟩
  rw [List.concat_eq_append,← List.cons_append,← List.append_assoc] at eq
  exact .inr ⟨past,((List.append_eq_append_iff_of_size_eq_right (ys := [x]) (zs := [z]) rfl).mp eq).1⟩

theorem Written.skip (old : Written v a ws done log) : Written v a ws (done ++ [0]) log := by
  intro pre y after eq used j inside
  rcases splitLast eq with ⟨_,zeroWeight⟩ | ⟨past,earlier⟩
  · omega
  exact old pre y past earlier used j inside

theorem Written.add (old : Written v a ws done log) (part : ws = done ++ x::rest) (pos : 0 < x)
    (newCells : ∀ j, j < 2^(x-1) →
      readLE b 2 (cell v (cursor ws done x+j)) = packed log done.length x)
    (away : ∀ k, k < cursor ws done x ∨ cursor ws done x+2^(x-1) ≤ k →
      readLE b 2 (cell v k) = readLE a 2 (cell v k)) :
    Written v b ws (done ++ [x]) log := by
  intro pre y after eq used j inside
  rcases splitLast eq with ⟨rfl,rfl⟩ | ⟨past,earlier⟩
  · exact newCells _ inside
  rw [away _ (prior part pos earlier used inside)]
  exact old pre y past earlier used j inside

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block.Canonical
