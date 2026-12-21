import RegScript.RV.Emit.Image
import RegScript.RV.Match.Visit

namespace RegScript.RVEmitLiterals
open RV64
open RVPagedMatch (Unchanged Visit updated advance_values add_fits sub_small start_mask extend_word)

set_option maxRecDepth 16384
set_option maxHeartbeats 800000

private theorem advance_step (m : Alu) (s : Registers) (k : Nat) :
    execute m code (k+10) 206 s =
      .read 4 (m.plus (s 19) 8) fun old =>
      .read 8 (m.plus (s 19) 160) fun visitor =>
        let pos := m.signed 32 old
        let stop := m.addWord pos (s 20)
        let t := updated s pos visitor stop
        .write 4 (m.plus (s 19) 8) (m.low stop) <|
        if visitor = 0 then execute m code (k+5) 39 t else
        let low := m.mask stop 2047
        let u := put t 12 low
        if low = 0 then execute m code (k+3) 30 u else
        .read 4 (m.plus (s 19) 12) fun size =>
          let v := put u 12 (m.signed 32 size)
          if stop = m.signed 32 size then execute m code (k+1) 30 v
          else execute m code k 39 v := by rfl

/-- The position store precedes the conditional size load. A disabled
visitor needs no size field, and an exact page boundary bypasses it. -/
private theorem advance_dispatch {s : Registers} {m : RAM} {out pos n size visitor : Nat}
    (k : Nat) (record : out+176 ≤ 2^64) (within : pos+n ≤ size) (cap : size ≤ 4000000)
    (output : s 19 = out) (piece : s 20 = n)
    (cursor : readLE m 4 (out+8) = pos) (ptr : readLE m 8 (out+160) = visitor)
    (stored : visitor ≠ 0 → readLE m 4 (out+12) = size) :
    ∃ j t, k + (if Visit visitor (pos+n) size then 1 else 0) ≤ j ∧
      Unchanged s t 10 14 ∧ t 10 = pos ∧ t 11 = pos+n ∧ t 14 = visitor ∧
      (execute rv code (k+10) 206 s).drive m =
        (execute rv code j (if Visit visitor (pos+n) size then 30 else 39) t).drive
          (storeLE m 4 (out+8) (pos+n)) := by
  obtain ⟨old, inc, low, bits, count, _⟩ := advance_values s visitor within cap
  have keep : Unchanged s (updated s pos visitor (pos+n)) 10 14 := by
    unfold updated
    repeat first | exact .refl _ _ _ | refine Unchanged.write ?_ (by decide)
  have addr (i : Nat) (small : i ≤ 160) : rv.plus out i = out+i := add_fits (by omega)
  rw [advance_step, output, piece, addr 8 (by decide), addr 160 (by decide),
    addr 12 (by decide), Trace.drive, cursor, Trace.drive, ptr, old]
  dsimp only
  rw [inc, low, Trace.drive]
  by_cases disabled : visitor = 0
  · have skip : ¬Visit visitor (pos+n) size := fun h => h.1 disabled
    rw [if_pos disabled]
    simp only [if_neg skip]
    exact ⟨k+5, _, by omega, keep, rfl, rfl, rfl, rfl⟩
  rw [if_neg disabled, bits]
  have edgeKeep := keep.write (d := 12) (v := (pos+n)%2048) (by decide)
  by_cases edge : (pos+n)%2048 = 0
  · have due : Visit visitor (pos+n) size := ⟨disabled, .inl edge⟩
    rw [if_pos edge]
    simp only [if_pos due]
    exact ⟨k+3, _, by omega, edgeKeep, rfl, rfl, rfl, rfl⟩
  have load : readLE (storeLE m 4 (out+8) (pos+n)) 4 (out+12) = size :=
    (read_same _ _ fun _ _ _ => store_outside _ _ _ _ _ (by omega)).trans (stored disabled)
  rw [if_neg edge, Trace.drive, load, count]
  have sizeKeep := edgeKeep.write (d := 12) (v := size) (by decide)
  by_cases last : pos+n = size
  · have due : Visit visitor (pos+n) size := ⟨disabled, .inr last⟩
    rw [if_pos last]
    simp only [if_pos due]
    exact ⟨k+1, _, by omega, sizeKeep, rfl, rfl, rfl, rfl⟩
  · have skip : ¬Visit visitor (pos+n) size := fun h => last (h.2.resolve_left edge)
    rw [if_neg last]
    simp only [if_neg skip]
    exact ⟨k, _, by omega, sizeKeep, rfl, rfl, rfl, rfl⟩

theorem drive_skip {s : Registers} {m : RAM} {out pos n size visitor : Nat}
    (k : Nat) (record : out+176 ≤ 2^64) (within : pos+n ≤ size) (cap : size ≤ 4000000)
    (output : s 19 = out) (piece : s 20 = n)
    (cursor : readLE m 4 (out+8) = pos) (ptr : readLE m 8 (out+160) = visitor)
    (stored : visitor ≠ 0 → readLE m 4 (out+12) = size)
    (skip : ¬Visit visitor (pos+n) size) :
    ∃ j t, k ≤ j ∧ Unchanged s t 10 14 ∧
      (execute rv code (k+10) 206 s).drive m =
        (execute rv code j 39 t).drive (storeLE m 4 (out+8) (pos+n)) := by
  obtain ⟨j, t, fuel, keep, _, _, _, run⟩ :=
    advance_dispatch k record within cap output piece cursor ptr stored
  rw [if_neg skip] at fuel run
  exact ⟨j, t, fuel, keep, run⟩

private def visitRegs (m : Alu) (t : Registers) (first stop current arg : Nat) :=
  let length := m.subWord stop first
  let u := put (put (put t 13 first) 12 current) 10 arg
  let u := put (put u 15 (m.left first 32)) 13 length
  let u := put u 11 (m.right (m.left first 32) 32)
  let u := put (put u 13 (m.left length 32)) 13 (m.right (m.left length 32) 32)
  put u 1 (address 39)

private theorem visitor_step (m : Alu) (t : Registers) (k : Nat) :
    execute m code (k+9) 30 t =
      .read 8 (m.plus (t 19) 152) fun current =>
      .read 8 (m.plus (t 19) 168) fun arg =>
      dispatch code.length (jalrTarget (t 14) 0)
        (visitRegs m t (m.mask (t 10) (2^64-2048)) (t 11) current arg)
        (execute m code k) := by rfl

/-- The visitor receives the start of the page containing the old
position and the entire emitted span of that page. The call links to
word 39 and sees the updated cursor. -/
theorem drive_visit {s : Registers} {m : RAM} {out pos n size visitor current arg : Nat}
    (k : Nat) (record : out+176 ≤ 2^64) (within : pos+n ≤ size) (cap : size ≤ 4000000)
    (output : s 19 = out) (piece : s 20 = n)
    (cursor : readLE m 4 (out+8) = pos) (ptr : readLE m 8 (out+160) = visitor)
    (stored : visitor ≠ 0 → readLE m 4 (out+12) = size)
    (due : Visit visitor (pos+n) size) (target : ReturnAddress code.length visitor)
    (buffer : readLE m 8 (out+152) = current) (context : readLE m 8 (out+168) = arg) :
    ∃ t, (execute rv code (k+18) 206 s).drive m =
        (.tail visitor t, storeLE m 4 (out+8) (pos+n)) ∧
      t 1 = address 39 ∧ t 10 = arg ∧ t 11 = pos/2048*2048 ∧
      t 12 = current ∧ t 13 = pos+n-pos/2048*2048 ∧
      ∀ i, (i < 10 ∨ 15 < i) → i ≠ 1 → t i = s i := by
  obtain ⟨j, t, fuel, keep, old, stop, addressOf, run⟩ :=
    advance_dispatch (k+8) record within cap output piece cursor ptr stored
  rw [if_pos due] at fuel run
  obtain ⟨j, rfl⟩ : ∃ i, j = i+9 := ⟨j-9, by omega⟩
  let next := storeLE m 4 (out+8) (pos+n)
  have page : readLE next 8 (out+152) = current :=
    (read_same _ _ fun _ _ _ => store_outside _ _ _ _ _ (by omega)).trans buffer
  have ctx : readLE next 8 (out+168) = arg :=
    (read_same _ _ fun _ _ _ => store_outside _ _ _ _ _ (by omega)).trans context
  have addr (i : Nat) (small : i ≤ 168) : rv.plus (t 19) i = out+i := by
    rw [keep 19 (by decide), output]
    exact add_fits (by omega)
  refine ⟨visitRegs rv t (pos/2048*2048) (pos+n) current arg, ?_, rfl, rfl, ?_, rfl, ?_, ?_⟩
  · rw [run, visitor_step, addr 152 (by decide), addr 168 (by decide), old, stop,
      addressOf, start_mask (by omega), Trace.drive, page, Trace.drive, ctx,
      target_aligned target.fits target.aligned, dispatch, if_neg (fun h => h target.aligned),
      if_neg target.outside]
    rfl
  · simp [visitRegs, put]
    exact extend_word (n := pos/2048*2048) (by omega)
  · simp [visitRegs, put]
    rw [sub_small (by omega) (by omega), extend_word (by omega)]
  · intro i outside other
    simp [visitRegs, put, other, show i ≠ 10 by omega, show i ≠ 11 by omega,
      show i ≠ 12 by omega, show i ≠ 13 by omega, show i ≠ 15 by omega, keep i (by omega)]

end RegScript.RVEmitLiterals
