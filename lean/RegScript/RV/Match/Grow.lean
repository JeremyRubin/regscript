import RegScript.RV.Match.Frame

/-! After the seed, each memcpy reads at most the bytes already copied
into the destination. All growth calls return to word 146. -/
namespace RegScript.RVPagedMatch
open RV64

set_option maxRecDepth 8192

def GrowKept (s t : Registers) : Prop :=
  ∀ i, i ∉ [1,10,11,12,21,22] → t i = s i

private theorem GrowKept.refl (s : Registers) : GrowKept s s := fun _ _ => rfl

private theorem GrowKept.write {s t : Registers} {d v : Nat}
    (prev : GrowKept s t) (reg : d ∈ [1,10,11,12,21,22]) : GrowKept s (put t d v) := by
  intro i stable
  rw [put, if_neg (by intro eq; exact stable (eq ▸ reg))]
  exact prev i stable

/-- At completion only the cursor in x22 has changed. Otherwise the
external transfer carries the destination, source, width and link. -/
def NextCopy (s : Registers) (n dst done k : Nat) (tr : Trace) : Prop :=
  if done = n then tr = execute rv code (k+14) 194 (put s 22 done)
  else ∃ t, tr = .tail 0x12000 t ∧ t 1 = address 146 ∧ t 10 = dst+done ∧
    t 11 = dst ∧ t 12 = min done (n-done) ∧ t 21 = t 12 ∧ t 22 = done ∧ GrowKept s t

theorem growResume_valid : 146 < code.length ∧ address 146 < 2^64 := by decide +kernel

private theorem seedBranch (m : Alu) (s : Registers) (k : Nat) :
    execute m code (k+2) 137 s =
      if s 9 < s 8 then execute m code (k+1) 148 s else execute m code k 194 s := by rfl

private def issued (m : Alu) (s : Registers) :=
  let high := m.left (s 22) 32
  let count := m.right high 32
  let t := put (put (put s 10 high) 10 count) 10 (m.plus (s 20) count)
  let t := put (put t 11 (m.plus (s 20) 0)) 12 (m.plus (s 21) 0)
  put (put t 1 (auipc (address 144) 8192)) 1 (address 146)

private theorem issueStep (m : Alu) (s : Registers) (k : Nat) :
    execute m code (k+7) 139 s =
      dispatch code.length (jalrTarget (auipc (address 144) 8192) (2^64-576))
        (issued m s) (execute m code k) := by rfl

private theorem growBranch (m : Alu) (s : Registers) (k : Nat) :
    execute m code (k+2) 146 s =
      let done := m.addWord (s 21) (s 22)
      let t := put s 22 done
      if done ≥ s 8 then execute m code k 194 t else execute m code k 148 t := by rfl

private theorem widthStep (m : Alu) (s : Registers) (k : Nat) :
    execute m code (k+5) 148 s =
      let left := m.subWord (s 8) (s 22)
      let cursor := m.addWord (s 22) 0
      let t := put (put s 10 left) 21 cursor
      if cursor < left then execute m code (k+2) 139 t
      else execute m code k 139 (put t 21 (m.plus left 0)) := by rfl

private theorem sumWord {x y count : Nat} (eq : x+y = count) (fits : count ≤ 2048) :
    rv.addWord x y = count := by
  change addw x y = _
  rw [addw, eq, Nat.mod_eq_of_lt (by omega), sx, if_pos (by omega)]

private theorem remaining {n done : Nat} (more : done < n) (fits : n ≤ 2048) :
    rv.subWord n done = n-done := by
  change subw n done = _
  rw [subw, show (n+2^64-done)%2^32 = n-done by omega, sx, if_pos (by omega)]

private theorem zeroExtend {count : Nat} (fits : count ≤ 2048) :
    rv.right (rv.left count 32) 32 = count := by
  change (slli count 32 >>> 32) = _
  rw [slli, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem issueRegisters (m : Alu) {s t : Registers} (kept : GrowKept s t) :
    let u := issued m t
    u 1 = address 146 ∧ u 10 = m.plus (t 20) (m.right (m.left (t 22) 32) 32) ∧
    u 11 = m.plus (t 20) 0 ∧ u 12 = m.plus (t 21) 0 ∧
    u 21 = t 21 ∧ u 22 = t 22 ∧ GrowKept s u := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  unfold issued
  repeat first | exact kept | refine GrowKept.write ?_ (by decide)

private theorem transfer146 (s : Registers) (k : Nat) :
    execute rv code (k+7) 139 s = .tail 0x12000 (issued rv s) := by
  have target : jalrTarget (auipc (address 144) 8192) (2^64-576) = 0x12000 := by decide +kernel
  have size : code.length = 223 := by decide +kernel
  rw [issueStep, target, size]
  rfl

private theorem issue {s t : Registers} {n dst done k spare : Nat}
    (positive : 0 < done) (more : done < n) (fits : n ≤ 2048) (room : dst+n ≤ 2^64)
    (target : s 20 = dst) (kept : GrowKept s t) (count : t 22 = done)
    (width : t 21 = min done (n-done)) :
    NextCopy s n dst done k (execute rv code (spare+7) 139 t) := by
  have dstFits : dst < 2^64 := Nat.lt_trans (Nat.lt_add_of_pos_right positive)
    (by omega : dst+done < 2^64)
  have base := (kept 20 (by decide)).trans target
  obtain ⟨link, ptr, src, size, saved, cursor, safe⟩ := issueRegisters rv kept
  rw [base, count, zeroExtend (by omega)] at ptr
  rw [base] at src
  rw [width] at size
  have arg : issued rv t 12 = min done (n-done) := size.trans (add_fits (by omega))
  rw [NextCopy, if_neg (Nat.ne_of_lt more), transfer146]
  exact ⟨_, rfl, link, ptr.trans (add_fits (by omega)), src.trans (add_fits dstFits),
    arg, (saved.trans width).trans arg.symm, cursor.trans count, safe⟩

private theorem request {s t : Registers} {n dst done k spare : Nat}
    (positive : 0 < done) (more : done < n) (fits : n ≤ 2048) (room : dst+n ≤ 2^64)
    (length : s 8 = n) (target : s 20 = dst)
    (kept : GrowKept s t) (count : t 22 = done) :
    NextCopy s n dst done k (execute rv code (spare+7+5) 148 t) := by
  have len := (kept 8 (by decide)).trans length
  have left := remaining more fits
  have cursor := sumWord (x := done) (y := 0) (count := done) rfl (by omega)
  have move : rv.plus (n-done) 0 = n-done := add_fits (by omega)
  rw [widthStep rv t (spare+7)]
  dsimp only
  rw [len, count, left, cursor, move]
  let u := put (put t 10 (n-done)) 21 done
  have safe : GrowKept s u := (kept.write (by decide)).write (by decide)
  by_cases shorter : done < n-done
  · rw [if_pos shorter]
    exact issue (t := u) (spare := spare+2) positive more fits room target safe count
      (Nat.min_eq_left (Nat.le_of_lt shorter)).symm
  · rw [if_neg shorter]
    exact issue (t := put u 21 (n-done)) (spare := spare) positive more fits room target
      (safe.write (by decide)) count (Nat.min_eq_right (Nat.le_of_not_lt shorter)).symm

/-- Return from the seed memcpy. At distance at least n, no growth
is needed and the unconditional jump goes straight to advance. -/
theorem after_seed (s : Registers) (k : Nat) {n dst dist : Nat}
    (positive : 0 < n) (fits : n ≤ 2048) (valid : 0 < dist) (room : dst+n ≤ 2^64)
    (length : s 8 = n) (distance : s 9 = dist) (target : s 20 = dst)
    (count : s 22 = min dist n) :
    NextCopy s n dst (min dist n) k (execute rv code (k+16) 137 s) := by
  rw [seedBranch rv s (k+14), distance, length]
  by_cases more : dist < n
  · rw [if_pos more]
    exact request (s := s) (t := s) (spare := k+3) (done := min dist n)
      (Nat.lt_min.mpr ⟨valid, positive⟩) (by omega) fits room length target (.refl _) count
  · rw [if_neg more, NextCopy, if_pos (Nat.min_eq_right (Nat.le_of_not_lt more)), put_same count]

/-- Return from a growth memcpy. ADDW advances the cursor exactly,
and the next request doubles the initialized prefix or finishes it. -/
theorem after_grow (s : Registers) (k : Nat) {n dst done : Nat}
    (positive : 0 < done) (inside : done ≤ n) (fits : n ≤ 2048)
    (room : dst+n ≤ 2^64) (length : s 8 = n) (target : s 20 = dst)
    (count : s 22 + s 21 = done) :
    NextCopy s n dst done k (execute rv code (k+16) 146 s) := by
  have sum := sumWord ((Nat.add_comm (s 21) (s 22)).trans count) (Nat.le_trans inside fits)
  rw [growBranch rv s (k+14)]
  dsimp only
  rw [sum, length]
  by_cases full : done = n
  · rw [if_pos (by omega : done ≥ n), NextCopy, if_pos full]
  · rw [if_neg (by omega : ¬done ≥ n)]
    exact request (s := s) (t := put s 22 done) (spare := k+2) positive
      (by omega) fits room length target ((GrowKept.refl s).write (by decide)) rfl

end RegScript.RVPagedMatch
