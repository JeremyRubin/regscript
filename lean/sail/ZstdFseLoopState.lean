import ZstdFseInitState
import ZstdFseStore

/-! Invariant of read_fse at the frequency check, after a field read,
    and during the run of zero symbols. The count moves between a3 and
    s6. The bytes beyond that count are still the original zero fill. -/
namespace RegScript.RV64.SailProof.ZstdOp.Fse

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def LoopReadKept (t u : Registers) : Prop :=
  ∀ i, i ≠ 9 → i ≠ 11 → i ≠ 18 → i ≠ 21 → i ≠ 22 → i ≠ 23 → i ≠ 24 → i ≠ 25 →
    i ≠ 30 → u i = t i

def LoopKept (t u : Registers) : Prop :=
  ∀ i, i ∉ [9,11,13,14,18,19,21,22,23,24,25,30] → u i = t i

structure LoopState (domain : Nat → Prop) (w : Registers) (m : RAM)
    (t : Registers) (a : RAM) (n : Nat) : Prop where
  input : Input domain w
  fixed : Fixed w t
  masks : WidthMasks t
  one : t 5 = 1
  three : t 6 = 3
  minusOne : t 17 = 2^64-1
  alphabet : t 15 = w 14
  depth : t 8 = log w m
  frequencies : t 20 = sp w+14
  cursor : t 12 = w 10
  table : t 10 = w 11
  limit : t 15 ≤ 53
  count : n ≤ t 15
  nonzero : t 14 ≤ n
  small : t 19 ≤ 512
  cached : t 30 < 8
  bits : t 18 < 2^t 30
  consumed : src w m < t 21
  endPtr : t 21 + t 9 = src w m + size w m
  pos : 0 < t 21
  fits : t 21 + t 9 < 2^64
  mapped : Mapped domain (t 9) (t 21)
  keep : ∀ i, i < sp w+14 ∨ sp w+120 ≤ i → a i = initRAM w m i
  zero : ∀ i, sp w+14+2*n ≤ i → i < sp w+120 → a i = 0

variable {domain : Nat → Prop} {w t u : Registers} {m a b : RAM} {n k : Nat}

theorem LoopReadKept.stable (kept : LoopReadKept t u) : LoopKept t u := by
  intro i h
  simp at h
  apply kept <;> omega

theorem Fixed.afterLoop (h : Fixed w t) (kept : LoopKept t u) : Fixed w u := by
  refine ⟨(kept 2 (by decide)).trans h.stack, ?_⟩
  intro i quiet ne free
  refine (kept i ?_).trans (h.kept i quiet ne free)
  simp [slots] at free
  simp [volatile] at quiet
  simp
  omega

theorem Fixed.afterRead (h : Fixed w t) (kept : LoopReadKept t u) : Fixed w u :=
  h.afterLoop kept.stable

theorem LoopState.initial (input : Input domain w) (ready : InitReady w m t)
    (limit : w 14 ≤ 53) (nonempty : size w m ≠ 0)
    (fits : src w m + size w m < 2^64) (mapped : Mapped domain (size w m) (src w m)) :
    LoopState domain w m t (initRAM w m) (t 13) := by
  have := ready.srcNext
  have := ready.left
  refine ⟨input, ready.fixed, ready.masks, ready.one, ready.three, ready.minusOne,
    ready.alphabet, ready.depth, ready.frequencies, ready.cursor, ready.table, ?_, ?_, ?_,
    ready.small, ?_, ?_, by omega, by omega, by omega, by omega, ?_, fun _ _ => rfl, ?_⟩
  · rw [ready.alphabet]; exact limit
  · rw [ready.count]; omega
  · rw [ready.nonzero]; omega
  · rw [ready.cached]; decide
  · have byteFit : byte w m < 256 := read_fits m 1 (src w m)
    rw [ready.bits, ready.cached]
    omega
  · exact fun i lo hi => mapped i (by omega) (by omega)
  · intro i lo hi
    exact initRAM.zero w m i (by omega) hi

theorem LoopState.zeroSymbol (h : LoopState domain w m t a n)
    (i : Nat) (lower : n ≤ i) (upper : i < 53) :
    readLE a 2 (sp w+14+2 * i) = 0 := by
  rw [readLE, readLE, h.zero _ (by omega) (by omega), h.zero _ (by omega) (by omega)]
  rfl

theorem LoopState.transfer (h : LoopState domain w m t a n) (kept : LoopKept t u)
    (count : k ≤ t 15) (nonzero : u 14 ≤ k) (small : u 19 ≤ t 19)
    (ptr : t 21 ≤ u 21) (endPtr : u 21 + u 9 = t 21 + t 9)
    (cached : u 30 < 8) (bits : u 18 < 2^u 30)
    (keep : ∀ i, i < sp w+14 ∨ sp w+120 ≤ i → b i = initRAM w m i)
    (zero : ∀ i, sp w+14+2*k ≤ i → i < sp w+120 → b i = 0) :
    LoopState domain w m u b k := by
  have masks : WidthMasks u :=
    ⟨(kept 16 (by decide)).trans h.masks.two, (kept 7 (by decide)).trans h.masks.pairs,
      (kept 28 (by decide)).trans h.masks.quads, (kept 29 (by decide)).trans h.masks.bytes,
      (kept 31 (by decide)).trans h.masks.scale⟩
  have alphabet := kept 15 (by decide)
  refine ⟨h.input, h.fixed.afterLoop kept, masks, (kept 5 (by decide)).trans h.one,
    (kept 6 (by decide)).trans h.three, (kept 17 (by decide)).trans h.minusOne,
    alphabet.trans h.alphabet, (kept 8 (by decide)).trans h.depth,
    (kept 20 (by decide)).trans h.frequencies, (kept 12 (by decide)).trans h.cursor,
    (kept 10 (by decide)).trans h.table, alphabet.symm ▸ h.limit, alphabet.symm ▸ count,
    nonzero, Nat.le_trans small h.small, cached, bits, Nat.lt_of_lt_of_le h.consumed ptr,
    endPtr.trans h.endPtr, Nat.lt_of_lt_of_le h.pos ptr, endPtr.symm ▸ h.fits, ?_, keep, zero⟩
  exact fun i lo hi => h.mapped i (by omega) (by omega)

theorem LoopState.afterRead (h : LoopState domain w m t a (t 13)) (kept : LoopReadKept t u)
    (ptr : u 21 = t 21+n) (remaining : u 9 = t 9-n) (bound : n ≤ t 9)
    (bits : u 18 < 2^u 30) (cached : u 30 < 8) :
    LoopState domain w m u a (u 13) := by
  have idx : u 13 = t 13 := by apply kept <;> decide
  have nz : u 14 = t 14 := by apply kept <;> decide
  have rem : u 19 = t 19 := by apply kept <;> decide
  refine h.transfer kept.stable ?_ ?_ (by omega) (by omega) (by omega) cached bits h.keep ?_
  · rw [idx]; exact h.count
  · rw [idx, nz]; exact h.nonzero
  · rw [idx]; exact h.zero

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Fse
