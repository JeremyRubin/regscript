import RegScript.Nano.Bank.Transitions

namespace RegScript.NanoBase.BankProgram
open Compile

inductive Edit where
  | truncate
  | erase

private def clearRows : List (Fin r) → Program r w
  | [] => .skip
  | d::ds => .seq (.set d (.literal 0)) (clearRows ds)

private theorem clearRows_eq (rs : List (Fin r)) (f : Frame (r*w)) :
    ∃ g, eval (clearRows rs : Program r w) f = some g ∧
      (∀ k, view g k = if k ∈ rs then fun _ => false else view f k) := by
  induction rs generalizing f with
  | nil => exact ⟨f,rfl,by simp⟩
  | cons d ds ih =>
    obtain ⟨g, ok, vals⟩ := ih (writeRow f d (fun _ => false))
    refine ⟨g, ?_, ?_⟩
    · change (eval (.set _ (.literal 0)) _).bind _ = _
      rw [clear_eq]; exact ok
    · intro k; rw [vals, read_write]; by_cases a : k ∈ ds <;> by_cases b : k=d <;> simp [a,b]

def Edit.suffix (op : Edit) (rs : List (Fin r)) : Program r w :=
  match op, rs with
  | .truncate, _ => clearRows rs
  | .erase, [] => .skip
  | .erase, d::ds => removeRows d ds

def Edit.rowsAfter (op : Edit) (vs : List (Fin w → Bool)) : List (Fin w → Bool) :=
  match op, vs with
  | .truncate, _ => List.replicate vs.length (fun _ => false)
  | .erase, [] => []
  | .erase, _::rest => rest ++ [fun _ => false]

private theorem suffix_eq (op : Edit) (rs : List (Fin r)) (f : Frame (r*w)) (nd : rs.Nodup) :
    ∃ g, eval (op.suffix rs) f = some g ∧
      rs.map (view g) = op.rowsAfter (rs.map (view f)) ∧
      ∀ q, q ∉ rs → view g q = view f q := by
  cases op with
  | erase =>
    cases rs with
    | nil => exact ⟨f,rfl,rfl,fun _ _ => rfl⟩
    | cons r rs => exact removeRows_eq r rs f nd
  | truncate =>
    obtain ⟨g, ok, vals⟩ := clearRows_eq rs f
    refine ⟨g, ok, ?_, by intro q h; rw [vals, if_neg h]⟩
    simp only [Edit.rowsAfter, List.length_map]
    apply List.ext_getElem
    · simp
    · intro i hi _
      simp [vals, List.getElem_mem]

private def agePins (c b : Nat) := (List.finRange 64).reverse.map fun i =>
  wire (age c) (⟨i.val, by unfold bits; omega⟩ : Fin (bits b))

/-- Select the suffix from the 64-bit address held in the frame. Rows
before the address survive both truncation and erasure. -/
def edit (op : Edit) (c b : Nat) : Body (rows c * bits b) :=
  selectRows (c+1) (fun n => lower (op.suffix ((slots c).drop n))) (agePins c b) 0

theorem edit_eq (op : Edit) (f : Frame (rows c * bits b)) (within : ageValue f ≤ c) :
    ∃ g, run (edit op c b) f = some g ∧
      (slots c).map (view g) = ((slots c).map (view f)).take (ageValue f) ++
        op.rowsAfter (((slots c).map (view f)).drop (ageValue f)) := by
  let k := ageValue f
  let leftRows := (slots c).take k
  let suffix := (slots c).drop k
  have join : leftRows ++ suffix = slots c := List.take_append_drop ..
  have nd := (List.nodup_cons.mp (inputDistinct c)).2
  rw [←join] at nd
  obtain ⟨_, unique, apart⟩ := List.pairwise_append.mp nd
  obtain ⟨g, ok, moved, kept⟩ := suffix_eq op suffix f unique
  refine ⟨g, ?_, ?_⟩
  · have idx : NanoBase.address (agePins c b) 0 f = ageValue f := by
      simp only [NanoBase.address, agePins, ageValue, List.foldl_map, view]
    rw [edit, selectRows_eq, idx, if_pos (show ageValue f < c+1 by omega), lower_correct]
    exact ok
  · have same : leftRows.map (view g) = leftRows.map (view f) := by
      apply List.map_congr_left
      intro r hr
      exact kept _ fun h => apart r hr r h rfl
    rw [←List.map_take, ←List.map_drop]
    change (slots c).map (view g) = leftRows.map (view f) ++ op.rowsAfter (suffix.map (view f))
    rw [←join, List.map_append, same, moved]

private def Edit.apply (op : Edit) (n : Nat) (xs : List α) : List α :=
  match op with
  | .truncate => xs.take n
  | .erase => xs.eraseIdx n

private theorem shape (op : Edit) (n : Nat) (xs : List Bytes) :
    ((xs.map (encodeValue b)).take n ++ op.rowsAfter ((xs.map (encodeValue b)).drop n)) =
      (op.apply n xs).map (encodeValue b) ++
        List.replicate (xs.length - (op.apply n xs).length) (fun _ => false) := by
  induction xs generalizing n with
  | nil => cases op <;> simp [Edit.apply, Edit.rowsAfter]
  | cons x xs ih =>
    cases n with
    | zero => cases op <;> simp [Edit.apply, Edit.rowsAfter]
    | succ n =>
      simp only [List.map_cons, List.take_succ_cons, List.drop_succ_cons, List.cons_append]
      cases op <;> simpa [Edit.apply] using congrArg (encodeValue b x :: ·) (ih n)

def scalarEdit (op : Edit) (n : Nat) (xs : List Bytes) : List Bytes :=
  let c := xs.length
  let f := initial c 520 [] xs (min n c).toUInt64
  ((run (edit op c 520) f).map (fun g => (observe g).reverse)).getD []

theorem scalarEdit_eq (op : Edit) (n : Nat) (xs : List Bytes) (bounded : xs.length < UInt64.size)
    (sizes : ∀ x ∈ xs, x.length ≤ 520) : scalarEdit op n xs = op.apply n xs := by
  let c := xs.length
  let k := min n c
  let f := initial c 520 [] xs k.toUInt64
  have hk : k < UInt64.size := Nat.lt_of_le_of_lt (Nat.min_le_right ..) bounded
  have idx : ageValue f = k := by
    simpa [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hk] using age_initial c 520 xs [] k.toUInt64
  obtain ⟨g, ok, moved⟩ := edit_eq op f (by rw [idx]; exact Nat.min_le_right ..)
  have start : (slots c).map (view f) = xs.map (encodeValue 520) := by
    simpa [c,f] using initialRows c 520 [] xs k.toUInt64 (Nat.le_refl _)
  simp only [idx, start] at moved
  have outcome := moved.trans (shape (b := 520) op k xs)
  change ((run (edit op c 520) f).map (fun t => (observe (c := c) (b := 520) t).reverse)).getD [] = op.apply n xs
  simp only [ok, Option.map_some, Option.getD_some, observe, outcome, observeRows, List.reverse_reverse]
  have inside : ∀ x ∈ op.apply k xs, x ∈ xs := by
    cases op <;> simp only [Edit.apply]
    · exact fun _ => List.mem_of_mem_take
    · exact fun _ => List.mem_of_mem_eraseIdx
  rw [List.takeWhile_append_of_pos]
  · simp only [List.takeWhile_replicate, occupied, Bool.false_eq_true, ↓reduceIte, List.append_nil]
    rw [decodedLive _ _ (fun x hx => let h := sizes x (inside x hx); ⟨h,h⟩)]
    change op.apply (min n xs.length) xs = op.apply n xs
    by_cases room : n ≤ xs.length
    · rw [Nat.min_eq_left room]
    · have le : xs.length ≤ n := by omega
      cases op with
      | truncate => simp [Edit.apply, Nat.min_eq_right le, List.take_of_length_le le]
      | erase => simp [Edit.apply, Nat.min_eq_right le, List.eraseIdx_eq_self.mpr le,
          List.eraseIdx_eq_self.mpr (Nat.le_refl xs.length)]
  · intro row h; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
    simp [occupied, encodeValue, sizes x (inside x hx)]

private def editService (op : Edit) (n : Nat) (xs : List Bytes) :=
  if xs.length < UInt64.size ∧ xs.all (fun x => x.length ≤ 520) then scalarEdit op n xs
  else op.apply n xs

private theorem editService_eq (op : Edit) (n : Nat) (xs : List Bytes) : editService op n xs = op.apply n xs := by
  unfold editService
  split
  · rename_i valid
    exact scalarEdit_eq _ _ _ valid.1 fun x hx => of_decide_eq_true (List.all_eq_true.mp valid.2 x hx)
  · rfl

def take (n : Nat) (xs : List Bytes) := editService .truncate n xs

theorem take_eq : take = List.take (α := Bytes) := by
  funext n xs; exact editService_eq ..

def drop (n : Nat) (xs : List Bytes) := (take (xs.length-n) xs.reverse).reverse

theorem drop_eq : drop = List.drop (α := Bytes) := by
  funext n xs; rw [drop, take_eq, ←List.reverse_drop, List.reverse_reverse]

def erase (xs : List Bytes) (n : Nat) := editService .erase n xs

theorem erase_eq : erase = List.eraseIdx (α := Bytes) := by
  funext xs n; exact editService_eq ..

@[csimp] theorem take_packed : take = Bank.takeRows := take_eq.trans Bank.takeRows_eq.symm
@[csimp] theorem drop_packed : drop = Bank.dropRows := drop_eq.trans Bank.dropRows_eq.symm
@[csimp] theorem erase_packed : erase = Bank.eraseRow := erase_eq.trans Bank.eraseRow_eq.symm

end RegScript.NanoBase.BankProgram
