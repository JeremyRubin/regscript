import Libc.Code
import Link.Effects

/-! The RV64 comparison reads bytes in increasing order. At a mismatch
it returns the difference of the first unequal unsigned bytes, including
the sign extension required for a C int. The ranges may overlap. -/
namespace RegScript.RV64.SailProof.Libc

noncomputable section

open Link

/-- A zero result for equal ranges, or an exact witness to the first
mismatch. The subtraction fits both the RV64 register and the signed C int. -/
def Compared (m : RAM) (p q n result : Nat) : Prop :=
  (result = 0 ∧ ∀ i < n, readLE m 1 (p + i) = readLE m 1 (q + i)) ∨
    ∃ i < n, (∀ j < i, readLE m 1 (p + j) = readLE m 1 (q + j)) ∧
      readLE m 1 (p + i) ≠ readLE m 1 (q + i) ∧
      result = sub (readLE m 1 (p + i)) (readLE m 1 (q + i)) ∧
      (BitVec.ofNat 32 result).toInt =
        (readLE m 1 (p + i) : Int) - (readLE m 1 (q + i) : Int)

variable {m : RAM} {p q n x y : Nat} {v w : Registers}

private theorem prepend (eq : readLE m 1 p = readLE m 1 q)
    (rest : ∀ i < n, readLE m 1 (p + 1 + i) = readLE m 1 (q + 1 + i)) :
    ∀ i < n + 1, readLE m 1 (p + i) = readLE m 1 (q + i) := by
  rintro (_ | i) bound
  · exact eq
  · simpa only [Nat.add_assoc, Nat.add_comm 1 i] using rest i (by omega)

private theorem Compared.cons (eq : readLE m 1 p = readLE m 1 q)
    (rest : Compared m (p + 1) (q + 1) n x) : Compared m p q (n + 1) x := by
  rcases rest with ⟨rfl, all⟩ | ⟨i, bound, first, ne, value⟩
  · exact Or.inl ⟨rfl, prepend eq all⟩
  · refine Or.inr ⟨i + 1, by omega, prepend eq first, ?_⟩
    simpa only [Nat.add_assoc, Nat.add_comm 1 i] using And.intro ne value

private theorem byteDifference (hx : x < 256) (hy : y < 256) :
    (BitVec.ofNat 32 (sub x y)).toInt = (x : Int) - (y : Int) := by
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, sub]
  split <;> omega

private theorem checked_sub (hx : x < 256) (hy : y < 256) (ne : x ≠ y) :
    sub x y = rv.signed 32 (rv.low (sub x y)) ∧ rv.low (sub x y) ≠ 0 := by
  change sub x y = sx 32 (sub x y % 2^32) ∧ sub x y % 2^32 ≠ 0
  unfold sx sub
  split <;> omega

theorem Compared.result (h : Compared m (w 10) (w 11) (w 12) (v 10)) :
    CompareResult m w v := by
  rcases h with ⟨zero, all⟩ | ⟨i, bound, _, ne, value, _⟩
  · exact ⟨by rw [zero]; rfl, iff_of_true (by rw [zero]; rfl) all⟩
  · have result := checked_sub (read_fits _ 1 _) (read_fits _ 1 _) ne
    rw [← value] at result
    exact ⟨result.1, iff_of_false result.2 (fun h => ne (h i bound))⟩

variable {domain : Nat → Prop} {pc : Nat}

private def pair (w : Registers) (x y : Nat) := put (put w 5 x) 6 y

private def increment (w : Registers) :=
  put (put w 10 (add (w 10) 1)) 11 (add (w 11) 1)

private theorem readCode (w : Registers) :
    run 3 49186 w = .read 1 (rv.plus (w 10) 0) fun x =>
      .read 1 (rv.plus (w 11) 0) fun y =>
        if x ≠ y then .tail (address 49195) (pair w x y)
        else .tail (address 49189) (pair w x y) := by
  rfl

private theorem equalPath (link : w 1 = address pc) (fits : w 1 < 2^64) :
    Path domain 49193 w m pc (put w 10 0) m := by
  have step : Path domain 49193 w m 49194 (put w 10 0) m :=
    .segment (fuel := 1) (by decide) ⟨trivial, rfl⟩
  exact step.trans (.ret rfl link fits)

private theorem differentPath (link : w 1 = address pc) (fits : w 1 < 2^64) :
    Path domain 49195 w m pc (put w 10 (sub (w 5) (w 6))) m := by
  have step : Path domain 49195 w m 49196 (put w 10 (sub (w 5) (w 6))) m :=
    .segment (fuel := 1) (by decide) ⟨trivial, rfl⟩
  exact step.trans (.ret rfl link fits)

private theorem advancePath (count : w 12 = n + 1) (small : n < 2^64) :
    ∃ u, Path domain 49189 w m (if n ≠ 0 then 49186 else 49193) u m ∧
      Preserved w u ∧ u 12 = n ∧ u 10 = add (w 10) 1 ∧ u 11 = add (w 11) 1 := by
  have step : Path domain 49189 w m 49192 (put (increment w) 12 n) m := by
    apply Path.segment (fuel := 3) (by decide)
    have code : run 3 49189 w =
      .tail (address 49192) (put (increment w) 12 (add (w 12) (2^64-1))) := rfl
    rw [code, count, add, show (n + 1 + (2^64-1)) % 2^64 = n by omega]
    exact Reaches.tail _ _ _ _
  refine ⟨put (increment w) 12 n, step.trans (Path.segment (fuel := 1) (by decide) ?_),
    ?_, rfl, rfl, rfl⟩
  · have code (u : Registers) : run 1 49192 u =
        if u 12 ≠ 0 then .tail (address 49186) u else .tail (address 49193) u := rfl
    rw [code, show put (increment w) 12 n 12 = n from rfl]
    split <;> exact Reaches.tail _ _ _ _
  · unfold increment
    iterate 3 refine Preserved.trans ?_ (.put_reg _ _ _ rfl)
    exact .refl _

private theorem readPath (room : w 10 + (n + 1) ≤ 2^64) (left : Mapped domain (n + 1) (w 10))
    (bound : w 11 + (n + 1) ≤ 2^64) (right : Mapped domain (n + 1) (w 11)) :
    let x := readLE m 1 (w 10)
    let y := readLE m 1 (w 11)
    Path domain 49186 w m (if x ≠ y then 49195 else 49189) (pair w x y) m := by
  dsimp only
  apply Path.segment (fuel := 3) (by decide)
  rw [readCode, show rv.plus (w 10) 0 = w 10 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (w 11) 0 = w 11 from Nat.mod_eq_of_lt (by omega)]
  refine Reaches.load (fun k lo hi => left k lo (by omega)) rfl ?_
  refine Reaches.load (fun k lo hi => right k lo (by omega)) rfl ?_
  split <;> exact Reaches.tail _ _ _ _

private theorem mismatch (eq : readLE m 1 (w 10) ≠ readLE m 1 (w 11))
    (link : w 1 = address pc) (fits : w 1 < 2^64)
    (read : Path domain 49186 w m 49195 (pair w (readLE m 1 (w 10)) (readLE m 1 (w 11))) m) :
    ∃ t, Path domain 49186 w m pc t m ∧ Preserved w t ∧
      Compared m (w 10) (w 11) (n + 1) (t 10) := by
  let r := pair w (readLE m 1 (w 10)) (readLE m 1 (w 11))
  have pairHeld : Preserved w r :=
    (Preserved.put_reg w 5 _ rfl).trans (.put_reg _ 6 _ rfl)
  let t := put r 10 (sub (r 5) (r 6))
  have value : t 10 = sub (readLE m 1 (w 10)) (readLE m 1 (w 11)) :=
    by simp [t, r, pair, put]
  refine ⟨t, read.trans (differentPath (w := r) link fits), pairHeld.trans (.put_reg _ _ _ rfl),
    Or.inr ⟨0, by omega, by simp, eq, value, ?_⟩⟩
  rw [value]
  exact byteDifference (read_fits _ 1 _) (read_fits _ 1 _)

private theorem matching (count : w 12 = n + 1) (small : n < 2^64)
    (read : Path domain 49186 w m 49189 (pair w x y) m) :
    ∃ u, Path domain 49186 w m (if n ≠ 0 then 49186 else 49193) u m ∧
      Preserved w u ∧ u 12 = n ∧ u 10 = add (w 10) 1 ∧ u 11 = add (w 11) 1 := by
  let r := pair w x y
  have pairHeld : Preserved w r :=
    (Preserved.put_reg w 5 x rfl).trans (.put_reg _ 6 y rfl)
  obtain ⟨u, step, kept, len, p, q⟩ := advancePath (m := m) (domain := domain) (w := r)
    (Eq.trans (show r 12 = w 12 from rfl) count) small
  exact ⟨u, read.trans step, pairHeld.trans kept, len, p, q⟩

/-- Every visit consumes one pair. An increment can wrap at the end
of address space only after the final load. -/
private theorem loopPath (link : w 1 = address pc) (fits : w 1 < 2^64)
    (count : w 12 = n + 1)
    (room : w 10 + (n + 1) ≤ 2^64) (left : Mapped domain (n + 1) (w 10))
    (bound : w 11 + (n + 1) ≤ 2^64) (right : Mapped domain (n + 1) (w 11)) :
    ∃ t, Path domain 49186 w m pc t m ∧ Preserved w t ∧
      Compared m (w 10) (w 11) (n + 1) (t 10) := by
  induction n generalizing w with
  | _ =>
    have read := readPath (m := m) room left bound right
    dsimp only at read
    split at read
    · rename_i ne
      exact mismatch ne link fits read
    rename_i h
    have eq := Decidable.byContradiction h
    obtain ⟨u, step, same, len, p, q⟩ := matching count (by omega) read
    have link' := (same 1 rfl).trans link
    have fits' : u 1 < 2^64 := by rw [same 1 rfl]; exact fits
    first
    | rw [if_neg (by decide)] at step
      refine ⟨_, step.trans (equalPath link' fits'),
        same.trans (.put_reg _ _ _ rfl), Or.inl ⟨rfl, ?_⟩⟩
      intro i hi
      have : i = 0 := by omega
      subst i
      exact eq
    | rename_i k ih
      rw [if_pos (by omega)] at step
      rw [add, Nat.mod_eq_of_lt (by omega)] at p
      rw [add, Nat.mod_eq_of_lt (by omega)] at q
      obtain ⟨t,path,saved,result⟩ := ih (w := u) link' fits' len
        (by omega) (fun k lo hi => left k (by omega) (by omega))
        (by omega) (fun k lo hi => right k (by omega) (by omega))
      rw [p,q] at result
      exact ⟨t, step.trans path, same.trans saved, Compared.cons eq result⟩

private theorem startCode (w : Registers) :
    run 2 49155 w = if w 12 = 0 then .tail (address 49193) w
      else .tail (address 49186) w := by rfl

/-- No reads for zero length, and no disjointness assumption even when
the ranges are identical. The first difference determines the result. -/
theorem compare_bytes (link : w 1 = address pc) (fits : w 1 < 2^64)
    (room : w 10 + w 12 ≤ 2^64) (left : Mapped domain (w 12) (w 10))
    (bound : w 11 + w 12 ≤ 2^64) (right : Mapped domain (w 12) (w 11)) :
    ∃ t, Path domain 49155 w m pc t m ∧ Preserved w t ∧
      Compared m (w 10) (w 11) (w 12) (t 10) := by
  have start : Path domain 49155 w m (if w 12 = 0 then 49193 else 49186) w m := by
    apply Path.segment (fuel := 2) (by decide)
    rw [startCode]
    split <;> exact Reaches.tail _ _ _ _
  cases count : w 12 with
  | zero =>
    rw [if_pos count] at start
    exact ⟨_, start.trans (equalPath link fits), .put_reg _ _ _ rfl,
      Or.inl ⟨rfl, by simp⟩⟩
  | succ n =>
    rw [if_neg (by omega)] at start
    rw [count] at room left bound right
    obtain ⟨t, path, held, result⟩ := loopPath (m := m) link fits count room left bound right
    exact ⟨t, start.trans path, held, result⟩

theorem compare (call : CompareCall domain w pc) (fits : w 1 < 2^64) :
    ∃ t, Path domain 49155 w m pc t m ∧ Restores w t ∧ CompareResult m w t := by
  obtain ⟨t, path, held, result⟩ :=
    compare_bytes (m := m) call.link fits call.room call.left call.bound call.right
  exact ⟨t, path, fun i _ h => held i h, result.result⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Libc
