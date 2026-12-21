import RegScript.RV.Copy.Dispatch
import RegScript.RV.Copy.Region

/-! The outer coded-literal loop selects one stream and debits both
counts before entering the symbol loop. A zero available count skips
directly to the end-of-stream check. -/
namespace RegScript.RVCopyLiterals
open RV64

variable (exit : Nat → Nat → Registers → Trace)

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

private theorem count_step (m : Alu) (s : Registers) (k : Nat) :
    streamRegion m exit (k+3) 55 s =
      let t := put s 17 (m.plus (s 8) 0)
      if s 8 < s 6 then streamRegion m exit (k+1) 58 t
      else streamRegion m exit k 58 (put t 17 (m.plus (s 6) 0)) := by rfl

private def debited (m : Alu) (s : Registers) (stream left : Nat) :=
  let t := put (put s 5 stream) 28 (m.signed 32 left)
  let t := put (put t 7 (m.subWord (s 6) (s 17))) 5 (m.left stream 4)
  let t := put t 28 (m.subWord (m.signed 32 left) (s 17))
  put t 5 (m.plus (s 9) (m.left stream 4))

private theorem debit_step (m : Alu) (s : Registers) (k : Nat) :
    streamRegion m exit (k+9) 58 s =
      .read 4 (m.plus (s 9) 80) fun stream =>
      .read 4 (m.plus (s 9) 12) fun left =>
      .write 4 (m.plus (s 9) 88) (m.low (m.subWord (s 6) (s 17))) <|
      .write 4 (m.plus (s 9) 12) (m.low (m.subWord (m.signed 32 left) (s 17))) <|
        let t := debited m s stream left
        if s 6 = 0 then streamRegion m exit k 142 t else streamRegion m exit k 67 t := by rfl

private theorem bits_step (m : Alu) (s : Registers) (k : Nat) :
    streamRegion m exit (k+2) 67 s =
      .read 4 (m.plus (s 5) 24) fun bits =>
        streamRegion m exit k 69 (put (put s 7 (m.signed 32 bits)) 6 (m.plus (s 17) 0)) := by rfl

def startMem (m : RAM) (lit avail left count : Nat) :=
  storeLE (storeLE m 4 (lit+88) (avail-count)) 4 (lit+12) (left-count)

private theorem selected {s : Registers} {pending avail : Nat} (k : Nat)
    (request : s 8 = pending) (remaining : s 6 = avail)
    (small : pending < 2^31) (bound : avail < 2^31) :
    ∃ j t, k ≤ j ∧ streamRegion rv exit (k+3) 55 s = streamRegion rv exit j 58 t ∧
      t 17 = min pending avail ∧ ∀ i, i ≠ 17 → t i = s i := by
  rw [count_step exit, request, remaining, move (by omega), move (by omega)]
  by_cases short : pending < avail
  · rw [if_pos short, Nat.min_eq_left (by omega)]
    exact ⟨k+1, _, by omega, rfl, rfl, fun i other => if_neg other⟩
  · rw [if_neg short, Nat.min_eq_right (by omega)]
    refine ⟨k, _, by omega, rfl, rfl, ?_⟩
    intro i other
    rw [put, if_neg other, put, if_neg other]

private theorem sub_exact {x y : Nat} (le : y ≤ x) (small : x < 2^31) :
    rv.subWord x y = x-y ∧ rv.low (rv.subWord x y) = x-y := by
  have exactWord : subw x y = x-y := by
    unfold subw sx
    split <;> omega
  change subw x y = x-y ∧ subw x y % 2^32 = x-y
  rw [exactWord, Nat.mod_eq_of_lt (by omega)]
  exact ⟨rfl, rfl⟩

theorem startMem.read {m : RAM} {lit avail left count p n : Nat}
    (lo : lit+16 ≤ p) (hi : p+n ≤ lit+88) :
    readLE (startMem m lit avail left count) n p = readLE m n p := by
  apply read_same
  intro i a b
  rw [startMem, store_outside _ _ _ _ _ (by omega), store_outside _ _ _ _ _ (by omega)]

private theorem prepare {u : Registers} {m : RAM} {lit stream count avail left : Nat}
    (k : Nat) (ptr : u 9 = lit) (remaining : u 6 = avail) (take : u 17 = count)
    (record : lit+92 ≤ 2^64) (index : stream < 4)
    (bound : avail < 2^31) (total : left < 2^31)
    (fit : count ≤ avail) (enough : count ≤ left)
    (streamAt : readLE m 4 (lit+80) = stream) (leftAt : readLE m 4 (lit+12) = left) :
    ∃ v, (streamRegion rv exit (k+9) 58 u).drive m =
        (streamRegion rv exit k (if avail = 0 then 142 else 67) v).drive
          (startMem m lit avail left count) ∧
      v 5 = lit+16*stream ∧ v 6 = avail ∧ v 17 = count ∧ v 7 = avail-count ∧
      ∀ i, i ∉ [5,7,28] → v i = u i := by
  have addr (i : Nat) (hi : i ≤ 88) : rv.plus (u 9) i = lit+i := by
    rw [ptr, plus_fits (by omega)]
  have sign : rv.signed 32 left = left := if_pos total
  have ⟨diff, remainingStore⟩ := sub_exact fit bound
  have countStore := (sub_exact enough total).2
  refine ⟨debited rv u stream left, ?_, ?_, remaining, take, ?_, ?_⟩
  · rw [debit_step exit, addr 80 (by decide), addr 12 (by decide),
      addr 88 (by decide), Trace.drive, streamAt, Trace.drive, leftAt, remaining, take, sign,
      remainingStore, countStore, Trace.drive, Trace.drive]
    dsimp only [startMem]
    split <;> rfl
  · simp [debited, put]
    rw [ptr]
    change add lit (slli stream 4) = _
    rw [slli, Nat.shiftLeft_eq]
    unfold add
    omega
  · simp [debited, put]
    rw [remaining, take, diff]
  · intro i hi
    simp at hi
    simp [debited, put, hi.1, hi.2.1, hi.2.2]

/-- The inlined stream selection changes only the two count fields
in RAM. The first group receives the original stream bit count. -/
theorem drive_start {s : Registers} {m : RAM}
    {lit stream pending avail left bits : Nat} (k : Nat)
    (ptr : s 9 = lit) (request : s 8 = pending) (remaining : s 6 = avail)
    (record : lit+92 ≤ 2^64) (index : stream < 4)
    (small : pending < 2^31) (bound : avail < 2^31) (total : left < 2^31)
    (enough : min pending avail ≤ left)
    (streamAt : readLE m 4 (lit+80) = stream) (leftAt : readLE m 4 (lit+12) = left)
    (bitsAt : readLE m 4 (lit+16*stream+24) = bits) :
    let count := min pending avail
    ∃ j t, k ≤ j ∧ (streamRegion rv exit (k+14) 55 s).drive m =
        (streamRegion rv exit j (if avail = 0 then 142 else 69) t).drive
          (startMem m lit avail left count) ∧
      t 5 = lit+16*stream ∧ t 6 = count ∧ t 17 = count ∧
      t 7 = (if avail = 0 then 0 else sx 32 bits) ∧
      ∀ i, i ∉ [5,6,7,17,28] → t i = s i := by
  intro count
  obtain ⟨fuel, u, ge, step, take, kept⟩ := selected exit (k+11) request remaining small bound
  obtain ⟨j, rfl⟩ : ∃ j, fuel = j+11 := ⟨fuel-11, by omega⟩
  obtain ⟨v, run, pos, available, selectedCount, diff, fixed⟩ := prepare exit (k := j+2)
    ((kept 9 (by decide)).trans ptr) ((kept 6 (by decide)).trans remaining) take
    record index bound total (Nat.min_le_right ..) enough streamAt leftAt
  have stable (i : Nat) (hi : i ∉ [5,6,7,17,28]) : v i = s i := by
    simp at hi
    exact (fixed i (by simp; omega)).trans (kept i (by omega))
  rw [step, run]
  by_cases empty : avail = 0
  · simp only [if_pos empty]
    refine ⟨j+2, v, by omega, rfl, pos, ?_, selectedCount, ?_, stable⟩
    · unfold count
      omega
    · omega
  · simp only [if_neg empty]
    have atBits : rv.plus (v 5) 24 = lit+16*stream+24 := by rw [pos, plus_fits (by omega)]
    have moved : rv.plus (v 17) 0 = count := by rw [selectedCount, move (by omega)]
    have read : readLE (startMem m lit avail left count) 4 (lit+16*stream+24) = bits :=
      (startMem.read (by omega) (by omega)).trans bitsAt
    refine ⟨j, put (put v 7 (rv.signed 32 bits)) 6 count, by omega,
      ?_, pos, rfl, selectedCount, rfl, ?_⟩
    · rw [bits_step exit rv v j, atBits, Trace.drive, read, moved]
    · intro i hi
      have := stable i hi
      simp at hi
      rw [put, if_neg (by omega), put, if_neg (by omega), this]

end RegScript.RVCopyLiterals
