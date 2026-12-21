import RegScript.RV.Load.Word

namespace RegScript.RVReadLiterals
open RV64

set_option maxRecDepth 32768
set_option maxHeartbeats 900000

private def ones := 2^64-1

private def countRegs (a : Alu) (s : Registers) (high mask count test : Nat) :=
  let t := put (put (put s 16 high) 28 (a.plus 0 ones)) 7 (a.leftWord (a.plus 0 ones) (s 7))
  put (put (put t 7 mask) 16 count) 7 test

private theorem extract_step (a : Alu) (s : Registers) (k : Nat) :
    execute a code (k+8) 67 s =
      let high := a.right (s 5) 4
      let mask := a.xor (a.leftWord (a.plus 0 ones) (s 7)) ones
      let count := a.mask high mask
      let test := a.plus count ones
      let t := countRegs a s high mask count test
      .write 4 (a.plus (s 13) 12) (a.low count)
        (if test ≥ s 12 then execute a code k 127 t else execute a code k 75 t) := by rfl

private theorem size_step (a : Alu) (s : Registers) (k : Nat) :
    execute a code (k+3) 75 s =
      let shift := a.join (s 6) 2
      let size := a.right (s 5) (shift%64)
      let t := put (put s 12 shift) 20 size
      if s 17 < size then execute a code k 127 t else execute a code k 78 t := by rfl

def regenerated (word bytes : Nat) := word / 16 % 2^(4*bytes-2)
def compressed (word bytes : Nat) := word / 2^(4*bytes-2+4)

private theorem constants {bytes : Nat} (bounds : 3 ≤ bytes ∧ bytes ≤ 5) :
    rv.xor (rv.leftWord (rv.plus 0 ones) (4*bytes-2)) ones = 2^(4*bytes-2)-1 ∧
    rv.join (4*bytes) 2 % 64 = 4*bytes-2+4 ∧ 2^(4*bytes-2) ≤ 2^32 := by
  have h : ∀ i : Fin 6, 3 ≤ i.val →
      rv.xor (rv.leftWord (rv.plus 0 ones) (4*i.val-2)) ones = 2^(4*i.val-2)-1 ∧
      rv.join (4*i.val) 2 % 64 = 4*i.val-2+4 ∧ 2^(4*i.val-2) ≤ 2^32 := by decide +kernel
  exact h ⟨bytes, by omega⟩ bounds.1

private theorem valid_test {n limit : Nat} (small : n < 2^32) (fits : limit < 2^64) :
    rv.plus n ones ≥ limit ↔ ¬(0 < n ∧ n ≤ limit) := by
  change (n + (2^64-1))%2^64 ≥ limit ↔ _
  by_cases empty : n = 0
  · subst n
    omega
  · omega

private theorem count_step {s : Registers} {word bytes limit lit : Nat} (k : Nat)
    (header : s 5 = word) (bits : s 7 = 4*bytes-2) (cap : s 12 = limit)
    (record : s 13 = lit) (bounds : 3 ≤ bytes ∧ bytes ≤ 5)
    (fits : limit < 2^64) (room : lit+16 ≤ 2^64) :
    let count := regenerated word bytes
    ∃ t, execute rv code (k+8) 67 s =
      .write 4 (lit+12) count
        (execute rv code k (if 0 < count ∧ count ≤ limit then 75 else 127) t) ∧
      t 16 = count ∧ ∀ i, i ≠ 7 → i ≠ 16 → i ≠ 28 → t i = s i := by
  intro count
  obtain ⟨mask, _, small⟩ := constants bounds
  have low : count < 2^32 := Nat.lt_of_lt_of_le (Nat.mod_lt _ (by exact Nat.two_pow_pos _)) small
  have field : rv.mask (rv.right word 4) (2^(4*bytes-2)-1) = count := by
    change (word >>> 4) &&& (2^(4*bytes-2)-1) = _
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
    rfl
  refine ⟨countRegs rv s (rv.right word 4) (2^(4*bytes-2)-1) count (rv.plus count ones),
    ?_, rfl, ?_⟩
  · have step := extract_step rv s k
    dsimp only at step
    rw [header, bits, mask, field, cap, record, show rv.low count = count from Nat.mod_eq_of_lt low,
      show rv.plus lit 12 = lit+12 from Nat.mod_eq_of_lt (by omega)] at step
    by_cases ok : 0 < count ∧ count ≤ limit
    · rw [if_neg (fun h => (valid_test low fits).mp h ok)] at step
      rw [if_pos ok]
      exact step
    · rw [if_pos ((valid_test low fits).mpr ok)] at step
      rw [if_neg ok]
      exact step
  · intro i a b c
    simp only [countRegs, put, if_neg a, if_neg b, if_neg c]

/-- The count is installed even on failure. A zero count, an excessive
count and a short compressed payload all jump to the rejection epilogue. -/
theorem drive_sizes {s : Registers} {word bytes limit lit left : Nat} (k : Nat) (m : RAM)
    (header : s 5 = word) (scale : s 6 = 4*bytes) (bits : s 7 = 4*bytes-2)
    (cap : s 12 = limit) (record : s 13 = lit) (length : s 17 = left)
    (bounds : 3 ≤ bytes ∧ bytes ≤ 5) (fits : limit < 2^64) (room : lit+16 ≤ 2^64) :
    let count := regenerated word bytes
    let size := compressed word bytes
    let ok := 0 < count ∧ count ≤ limit ∧ size ≤ left
    ∃ j t, k ≤ j ∧ (execute rv code (k+11) 67 s).drive m =
      (execute rv code j (if ok then 78 else 127) t).drive (storeLE m 4 (lit+12) count) ∧
      t 16 = count ∧ (ok → t 20 = size) ∧
      ∀ i, i ≠ 7 → i ≠ 12 → i ≠ 16 → i ≠ 20 → i ≠ 28 → t i = s i := by
  intro count size ok
  obtain ⟨u, step, n, same⟩ := count_step (k+3) header bits cap record bounds fits room
  by_cases valid : 0 < count ∧ count ≤ limit
  · rw [if_pos valid] at step
    have more := size_step rv u k
    have shift : rv.right word (rv.join (4*bytes) 2 % 64) = size := by
      rw [(constants bounds).2.1]
      change word >>> _ = _
      rw [Nat.shiftRight_eq_div_pow]
      rfl
    dsimp only at more
    rw [(same 6 (by decide) (by decide) (by decide)).trans scale,
      (same 5 (by decide) (by decide) (by decide)).trans header, shift,
      (same 17 (by decide) (by decide) (by decide)).trans length] at more
    refine ⟨k, put (put u 12 (rv.join (4*bytes) 2)) 20 size, Nat.le_refl _,
      ?_, n, fun _ => rfl, ?_⟩
    · rw [step, Trace.drive, more]
      by_cases enough : size ≤ left
      · rw [if_neg (Nat.not_lt.mpr enough), if_pos (show ok from ⟨valid.1, valid.2, enough⟩)]
      · rw [if_pos (Nat.lt_of_not_ge enough), if_neg (show ¬ok from fun h => enough h.2.2)]
    · intro i a b c d e
      simp only [put, if_neg b, if_neg d, same i a c e]
  · have fail : ¬ok := fun h => valid ⟨h.1, h.2.1⟩
    refine ⟨k+3, u, by omega, ?_, n, fun h => (fail h).elim, fun i a _ c _ e => same i a c e⟩
    rw [if_neg valid] at step
    rw [step, Trace.drive, if_neg fail]

end RegScript.RVReadLiterals
