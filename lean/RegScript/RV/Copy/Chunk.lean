import RegScript.RV.Copy.Region

namespace RegScript.RVCopyLiterals
open RV64

variable (exit : Nat → Nat → Registers → Trace)

set_option maxRecDepth 8192

private theorem select_step (m : Alu) (s : Registers) (k : Nat) :
    region m exit (k+4) 107 s =
      let t := put (put s 29 (m.plus 0 5)) 28 (m.plus (s 6) 0)
      if s 6 < m.plus 0 5 then region m exit (k+1) 111 t
      else region m exit k 111 (put t 28 (m.plus 0 5)) := by rfl

private def alignedRegs (m : Alu) (s : Registers) :=
  let neg := m.subWord 0 (s 7)
  let shift := m.mask neg 7
  let t := put (put (put s 29 (m.plus 0 0)) 7 neg) 7 shift
  let t := put t 7 (m.left (s 30) (shift % 64))
  let prior := m.plus (s 28) (2^64-1)
  let high := m.left prior 32
  let offset := m.right high 32
  let last := m.plus (s 12) offset
  let t := put (put (put t 30 prior) 30 high) 30 offset
  put (put t 30 last) 30 (m.plus last 1)

private theorem align_step (m : Alu) (s : Registers) (k : Nat) :
    region m exit (k+9) 111 s = region m exit k 120 (alignedRegs m s) := by rfl

private theorem reload_step (m : Alu) (s : Registers) (k : Nat) :
    region m exit (k+2) 135 s =
      .read 4 (m.plus (s 5) 24) fun left =>
        let bits := m.signed 32 left
        let t := put s 7 bits
        if bits < s 29 then region m exit k 153 t else region m exit k 137 t := by rfl

private theorem commit_step (m : Alu) (s : Registers) (k left : Nat) :
    region m exit (k+4) 137 (put s 7 left) =
      let remain := m.subWord (s 6) (s 28)
      let bits := m.subWord left (s 29)
      let t := put (put (put s 7 left) 6 remain) 7 bits
      .write 4 (m.plus (s 5) 24) (m.low bits)
        (if remain ≠ 0 then region m exit k 69 t else region m exit k 141 t) := by rfl

private theorem select_count {s : Registers} {count : Nat} (k : Nat)
    (pending : s 6 = count) (small : count < 2^31) :
    ∃ j t, k ≤ j ∧ region rv exit (k+13) 107 s = region rv exit (j+9) 111 t ∧
      t 28 = min 5 count ∧ ∀ i, i ∉ [28,29] → t i = s i := by
  have move : rv.plus count 0 = count := Nat.mod_eq_of_lt (by omega)
  rw [select_step exit rv s (k+9)]
  simp only [pending, show rv.plus 0 5 = 5 by rfl, move]
  by_cases short : count < 5
  · simp only [if_pos short, Nat.min_eq_right (show count ≤ 5 by omega)]
    refine ⟨k+1, put (put s 29 5) 28 count, Nat.le_succ _, rfl, rfl, ?_⟩
    intro i stable
    simp at stable
    simp [put, stable]
  · simp only [if_neg short, Nat.min_eq_left (show 5 ≤ count by omega)]
    refine ⟨k, put (put (put s 29 5) 28 count) 28 5, Nat.le_refl _, rfl, rfl, ?_⟩
    intro i stable
    simp at stable
    simp [put, stable]

private theorem offset_math {n dst : Nat}
    (pos : 0 < n) (small : n ≤ 5) (fits : dst+n < 2^64) :
    rv.plus (rv.plus dst (rv.right (rv.left (rv.plus n (2^64-1)) 32) 32)) 1 = dst+n := by
  have pred : rv.plus n (2^64-1) = n-1 := by
    change (n+(2^64-1))%2^64 = n-1
    omega
  have extend : rv.right (rv.left (n-1) 32) 32 = n-1 := by
    change (((n-1) <<< 32) % 2^64) >>> 32 = n-1
    rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
    omega
  have advance : rv.plus dst (n-1) = dst+(n-1) :=
    Nat.mod_eq_of_lt (by omega : dst+(n-1) < 2^64)
  rw [pred, extend, advance, ← Nat.add_sub_assoc pos]
  change (dst+n-1+1)%2^64 = dst+n
  rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt fits]

private theorem bound_register {n dst : Nat} {t : Registers}
    (target : t 12 = dst) (width : t 28 = n) (positive : 0 < n) (small : n ≤ 5)
    (fits : dst+n < 2^64) : alignedRegs rv t 30 = dst+n := by
  have eq (m : Alu) :
      alignedRegs m t 30 =
        m.plus (m.plus (t 12) (m.right (m.left (m.plus (t 28) (2^64-1)) 32) 32)) 1 := by rfl
  rw [eq, target, width]
  exact offset_math positive small fits

/-- Select at most five codes, align the window, and set the exclusive
output bound. A short final group skips the instruction at word 110. -/
theorem drive_chunk {s : Registers} {mem : RAM} {count dst word : Nat} (k : Nat)
    (pending : s 6 = count) (target : s 12 = dst)
    (aligned : rv.left (s 30) (rv.mask (rv.subWord 0 (s 7)) 7 % 64) = word)
    (nonempty : 0 < count) (small : count < 2^31) (fits : dst+min 5 count < 2^64) :
    ∃ j t, k ≤ j ∧ (region rv exit (k+13) 107 s).drive mem =
        (region rv exit j 120 t).drive mem ∧
      t 7 = word ∧ t 28 = min 5 count ∧ t 29 = 0 ∧ t 30 = dst+min 5 count ∧
      ∀ i, i ∉ [7,28,29,30] → t i = s i := by
  have positive : 0 < min 5 count := Nat.lt_min.mpr ⟨by decide, nonempty⟩
  obtain ⟨j, t, fuel, run, width, stable⟩ := select_count exit k pending small
  refine ⟨j, alignedRegs rv t, fuel, ?_, ?_, width, rfl, ?_, ?_⟩
  · simp only [run, align_step exit rv t j]
  · change rv.left (t 30) (rv.mask (rv.subWord 0 (t 7)) 7 % 64) = word
    rw [stable 30 (by decide), stable 7 (by decide), aligned]
  · exact bound_register ((stable 12 (by decide)).trans target) width positive
      (Nat.min_le_left _ _) fits
  · intro i fixed
    simp at fixed
    simp only [alignedRegs, put, if_neg fixed.1, if_neg fixed.2.2.1, if_neg fixed.2.2.2]
    exact stable i (by simp [fixed])

private theorem reloaded {s : Registers} {mem : RAM} {ptr used left : Nat}
    (k : Nat) (pos : s 5 = ptr) (debit : s 29 = used)
    (record : ptr+28 ≤ 2^64) (fits : left < 2^31)
    (bits : readLE mem 4 (ptr+24) = left) :
    (region rv exit (k+2) 135 s).drive mem =
      (region rv exit k (if left < used then 153 else 137) (put s 7 left)).drive mem := by
  have addr : rv.plus (s 5) 24 = ptr+24 := by
    rw [pos]
    exact Nat.mod_eq_of_lt (by omega)
  have reload : rv.signed 32 left = left := if_pos fits
  simp only [reload_step exit, addr, Trace.drive, bits, reload, debit]
  by_cases short : left < used
  · simp only [if_pos short]
  · simp only [if_neg short]

/-- A failed group leaves RAM as it was just after the last symbol store. -/
theorem drive_overdraw {s : Registers} {mem : RAM} {ptr used left : Nat}
    (k : Nat) (pos : s 5 = ptr) (debit : s 29 = used)
    (record : ptr+28 ≤ 2^64) (fits : left < 2^31)
    (bits : readLE mem 4 (ptr+24) = left) (short : left < used) :
    ∃ t, (region rv exit (k+2) 135 s).drive mem = (region rv exit k 153 t).drive mem ∧
      t 7 = sx 32 left ∧ ∀ i, i ≠ 7 → t i = s i := by
  simp only [reloaded exit k pos debit record fits bits, if_pos short, sx, if_pos fits]
  exact ⟨put s 7 left, rfl, rfl, fun i h => if_neg h⟩

private theorem sub_small {x y : Nat} (le : y ≤ x) (small : x < 2^31) :
    rv.subWord x y = x-y := by
  change subw x y = _
  rw [subw, sx, if_pos (by omega)]
  omega

private theorem commit {s : Registers} {mem : RAM} {ptr count n used left : Nat}
    (k : Nat) (pos : s 5 = ptr) (pending : s 6 = count) (chunk : s 28 = n)
    (debit : s 29 = used) (record : ptr+28 ≤ 2^64) (small : count < 2^31)
    (le : n ≤ count) (fits : left < 2^31) (ok : used ≤ left) :
    (region rv exit (k+4) 137 (put s 7 left)).drive mem =
      (region rv exit k (if count-n = 0 then 141 else 69)
        (put (put (put s 7 left) 6 (count-n)) 7 (left-used))).drive
          (storeLE mem 4 (ptr+24) (left-used)) := by
  have addr : rv.plus ptr 24 = ptr+24 := Nat.mod_eq_of_lt (by omega : ptr+24 < 2^64)
  have low : rv.low (left-used) = left-used :=
    Nat.mod_eq_of_lt (by omega : left-used < 2^32)
  rw [commit_step exit rv s k left]
  dsimp only
  rw [pos, pending, chunk, debit, sub_small le small, sub_small ok fits, addr, low, Trace.drive]
  by_cases done : count-n = 0
  · rw [if_neg (fun h => h done), if_pos done]
  · rw [if_pos done, if_neg done]

/-- A successful group debits the bit count in the current stream.
Return to lookahead at word 69 only if more codes remain. -/
theorem drive_debit {s : Registers} {mem : RAM} {ptr count n used left : Nat}
    (k : Nat) (pos : s 5 = ptr) (pending : s 6 = count) (chunk : s 28 = n)
    (debit : s 29 = used) (record : ptr+28 ≤ 2^64) (small : count < 2^31)
    (le : n ≤ count) (fits : left < 2^31) (bits : readLE mem 4 (ptr+24) = left)
    (ok : used ≤ left) :
    ∃ t, (region rv exit (k+6) 135 s).drive mem =
        (region rv exit k (if count-n = 0 then 141 else 69) t).drive
          (storeLE mem 4 (ptr+24) (left-used)) ∧
      t 6 = count-n ∧ t 7 = sx 32 (left-used) ∧ ∀ i, i ∉ [6,7] → t i = s i := by
  have signed : sx 32 (left-used) = left-used := by rw [sx, if_pos (by omega)]
  refine ⟨put (put (put s 7 left) 6 (count-n)) 7 (left-used), ?_, rfl, signed.symm, ?_⟩
  · rw [reloaded exit (k+4) pos debit record fits bits, if_neg (Nat.not_lt.mpr ok)]
    exact commit exit k pos pending chunk debit record small le fits ok
  · intro i stable
    simp at stable
    rw [put, if_neg stable.2, put, if_neg stable.1, put, if_neg stable.2]

end RegScript.RVCopyLiterals
