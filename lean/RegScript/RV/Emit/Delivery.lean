import RegScript.RV.Emit.Replay
import RegScript.RV.Emit.Service
import RegScript.RV.Match.Wire

namespace RegScript.RVEmitLiterals
open RV64 Zstd
open RVPagedMatch (Visit in_buffer pageData reported)

variable {visitor size ctx pos n : Nat}

/-- The observer sees the whole completed page, including bytes written by
earlier calls. The page may be short only at the declared end of output. -/
theorem Buffer.delivery {tape output : ByteArray} {base : Nat} {initial m : RAM}
    (buffer : Buffer tape base size initial output m)
    (endPos : output.size = pos+n) (positive : 0 < n)
    (within : pos+n ≤ size) (inside : pos%2048+n ≤ 2048) :
    deliveries visitor size ctx pos n (base + pageSlot wordRead tape (pos/2048)*2048) m =
      if Visit visitor (pos+n) size then [pageData ctx size (memory output.data) (pos/2048)]
      else [] := by
  rw [deliveries]
  split
  · rename_i due
    have hi := in_buffer tape within inside
    unfold Physical.address at hi
    unfold Buffer at buffer
    rw [Native.slotAt_eq, endPos] at buffer
    obtain ⟨count, content⟩ := Physical.advance (pageSlot wordRead tape) initial
      (memory output.data) positive inside within due.2
    simp only [pageData, ← count]
    congr 2
    refine Eq.trans ?_ content
    apply List.map_congr_left
    intro i mem
    have := List.mem_range.mp mem
    rw [Nat.add_assoc, buffer _ (by omega)]
  · rfl

private theorem reported_step {stop : Nat} (positive : 0 < n)
    (inside : pos%2048+n ≤ 2048) (fits : pos+n ≤ stop) (within : stop ≤ size) :
    reported visitor size pos stop =
      if Visit visitor (pos+n) size then pos/2048 :: reported visitor size (pos+n) stop
      else reported visitor size (pos+n) stop := by
  by_cases disabled : visitor = 0
  · simp [reported, Visit, disabled]
  simp only [reported, if_neg disabled]
  by_cases short : pos+n = size ∧ (pos+n)%2048 ≠ 0
  · have complete : Visit visitor (pos+n) size := ⟨disabled, .inr short.1⟩
    have done : stop = pos+n := by omega
    rw [if_pos complete, done, if_pos (show pos < pos+n ∧ _ from ⟨by omega, short⟩),
      if_neg (show ¬(pos+n < pos+n ∧ pos+n = size ∧ (pos+n)%2048 ≠ 0) by omega),
      show (pos+n)/2048 = pos/2048 by omega]
    simp
  have tail : (pos+n < stop ∧ stop = size ∧ stop%2048 ≠ 0) ↔
      pos < stop ∧ stop = size ∧ stop%2048 ≠ 0 := by omega
  simp only [tail]
  generalize (if pos < stop ∧ stop = size ∧ stop%2048 ≠ 0 then 1 else 0) = extra
  unfold Visit
  split
  · rw [show (pos+n)/2048 = pos/2048+1 by omega,
      show stop/2048+extra-pos/2048 = stop/2048+extra-(pos/2048+1)+1 by omega,
      List.range'_succ]
  · rw [show (pos+n)/2048 = pos/2048 by omega]

/-- Prepending a fragment to the remaining deliveries gives the interval's
page log in order. Only the bytes already emitted must agree. -/
theorem delivery_append {stop : Nat} {middle final : RAM}
    (positive : 0 < n) (inside : pos%2048+n ≤ 2048)
    (fits : pos+n ≤ stop) (within : stop ≤ size)
    (prior : ∀ i < pos+n, middle i = final i) :
    (if Visit visitor (pos+n) size then [pageData ctx size middle (pos/2048)] else []) ++
      (reported visitor size (pos+n) stop).map (pageData ctx size final) =
      (reported visitor size pos stop).map (pageData ctx size final) := by
  rw [reported_step positive inside fits within]
  split
  · rename_i due
    simp only [List.singleton_append, List.map_cons, List.cons.injEq, and_true]
    simp only [pageData]
    congr 1
    apply List.map_congr_left
    intro i mem
    have bound := List.mem_range.mp mem
    have := due.2
    exact prior _ (by omega)
  · rfl

end RegScript.RVEmitLiterals
