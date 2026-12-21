import RegScript.RV.Emit.Destination

namespace RegScript.RVEmitLiterals
open RV64 RVSlot Zstd
open RVPagedMatch (add_fits)

set_option maxRecDepth 8192
set_option maxHeartbeats 400000

private theorem piece_step (m : Alu) (s : Registers) (k : Nat) :
    execute m code (k+6) 41 s =
      .read 4 (m.plus (s 19) 8) fun pos =>
        let low := m.mask pos 2047
        let space := m.minus (s 26) low
        let t := put (put (put (put s 12 pos) 10 low) 11 space) 20 (m.plus (s 8) 0)
        if s 8 < space then execute m code (k+1) 47 t
        else execute m code k 47 (put t 20 (m.plus space 0)) := by rfl

private theorem space_eq (pos : Nat) : rv.minus 2048 (pos%2048) = 2048-pos%2048 := by
  change sub _ _ = _
  unfold sub
  omega

private theorem move {n : Nat} (small : n < 2^64) : rv.plus n 0 = n :=
  add_fits small

private theorem select {s : Registers} {out pos remaining : Nat} {mem : RAM}
    (k : Nat) (record : out+160 ≤ 2^64)
    (arg : s 19 = out) (page : s 26 = 2048)
    (pending : s 8 = remaining) (small : remaining < 2^31)
    (position : readLE mem 4 (out+8) = pos) :
    ∃ n u, k ≤ n ∧ (execute rv code (k+6) 41 s).drive mem = (execute rv code n 47 u).drive mem ∧
      (∀ i, (i < 10 ∨ 14 < i) → i ≠ 20 → u i = s i) ∧
      u 10 = pos%2048 ∧ u 12 = pos ∧ u 20 = min remaining (2048-pos%2048) := by
  have low : rv.mask pos 2047 = pos%2048 := Nat.and_two_pow_sub_one_eq_mod _ 11
  have atPos : rv.plus out 8 = out+8 := add_fits (by omega)
  rw [piece_step, arg, atPos, Trace.drive, position]
  dsimp only
  rw [low, page, space_eq, pending, move (by omega), move (by omega)]
  by_cases short : remaining < 2048-pos%2048
  · rw [if_pos short]
    refine ⟨k+1, _, by omega, rfl, ?_, rfl, rfl, (Nat.min_eq_left (Nat.le_of_lt short)).symm⟩
    intro i stable ne
    rw [put, if_neg ne, put, if_neg (by omega), put, if_neg (by omega), put, if_neg (by omega)]
  · rw [if_neg short]
    refine ⟨k, _, Nat.le_refl _, rfl, ?_, rfl, rfl, (Nat.min_eq_right (Nat.le_of_not_lt short)).symm⟩
    intro i stable ne
    rw [put, if_neg ne, put, if_neg ne, put, if_neg (by omega), put, if_neg (by omega),
      put, if_neg (by omega)]

/-- The position load determines both the clipped piece length and the
destination page. The consuming code at word 76 sees the original request
in x8 and the clipped count in x20. -/
theorem piece {s : Registers} {out base start pos remaining k : Nat} {body physical h}
    {mem : RAM}
    (ok : admit body physical = some h) (present : pos < h.size)
    (record : out+160 ≤ 2^64) (room : base+min h.size 131072 ≤ 2^64)
    (backing : start+h.tape.length ≤ 2^64)
    (arg : s 19 = out) (threshold : s 22 = 3) (page : s 26 = 2048)
    (pending : s 8 = remaining) (small : remaining < 2^31)
    (reads : consistent (RVDestination.events (schedule h) out base start pos) mem) :
    ∃ j t, k ≤ j ∧
      (execute rv code (k+33) 41 s).drive mem =
        (execute rv code j 76 t).drive
          (applyStores (RVDestination.events (schedule h) out base start pos) mem) ∧
      (∀ i, (i < 10 ∨ 14 < i) → i ≠ 20 → t i = s i) ∧
      t 10 = pos%2048 ∧ t 11 = base + pageSlot wordRead (schedule h) (pos/2048)*2048 ∧
      t 20 = min remaining (2048-pos%2048) := by
  obtain ⟨n, u, fuel, first, same, low, cursor, take⟩ :=
    select (mem := mem) (pos := pos) (k+27) record arg page pending small reads.1
  obtain ⟨j, t, le, kept, ptr, run⟩ :=
    destination (k := n-27) (mem := mem) ok present record room backing
      ((same 19 (by decide) (by decide)).trans arg) ((same 22 (by decide) (by decide)).trans threshold)
      low cursor reads.2
  rw [Nat.sub_add_cancel (by omega : 27 ≤ n)] at run
  exact ⟨j, t, by omega, first.trans run,
    fun i stable ne => (kept i (by omega)).trans (same i stable ne),
    (kept 10 (by decide)).trans low, ptr, (kept 20 (by decide)).trans take⟩

end RegScript.RVEmitLiterals
