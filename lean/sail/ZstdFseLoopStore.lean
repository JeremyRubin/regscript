import ZstdFseLoopState

/-! One frequency fills the next two bytes. The new suffix starts just
    after those bytes, including for a zero frequency. The later skip
    can only shorten that suffix and never writes another halfword. -/
namespace RegScript.RV64.SailProof.ZstdOp.Fse

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable {domain : Nat → Prop} {w t u : Registers} {m a : RAM}

theorem LoopState.bounds (h : LoopState domain w m t a (t 13)) (room : t 13 < t 15)
    (live : 0 < t 19) (value : t 23 ≤ t 19+1) : StoreBounds t := by
  have := h.input.top
  have := h.input.fits 2
  have := h.frequencies
  exact ⟨room, h.limit, h.nonzero, live, h.small, value, by omega⟩

theorem LoopState.storedKeep (h : LoopState domain w m t a (t 13)) (room : t 13 < t 15)
    (i : Nat) (away : i < sp w+14 ∨ sp w+120 ≤ i) :
    storedFrequency t a i = initRAM w m i := by
  have := h.limit
  have := h.frequencies
  exact (storedFrequency.keep (by unfold frequencyAddr; omega)).trans (h.keep i away)

theorem LoopState.storedSymbol (h : LoopState domain w m t a (t 13))
    (bounds : StoreBounds t) {n : Nat} (limit : n ≤ 53) (i : Nat) (idx : i < n) :
    readLE (storedFrequency t a) 2 (sp w+14+2 * i) =
      if i < t 13 then readLE a 2 (sp w+14+2 * i)
      else if i = t 13 then frequencyBits (t 23) else 0 := by
  have addr : frequencyAddr t = sp w+14+2 * t 13 := by rw [frequencyAddr, h.frequencies]
  by_cases here : i = t 13
  · rw [if_neg (by omega), if_pos here, here, ← addr]
    exact storedFrequency.read bounds
  have same : readLE (storedFrequency t a) 2 (sp w+14+2 * i) = readLE a 2 (sp w+14+2 * i) :=
    read_same _ _ fun j lo hi => storedFrequency.keep (by omega)
  rw [same, if_neg here]
  split
  · rfl
  exact h.zeroSymbol i (by omega) (by omega)

theorem LoopState.afterStore (h : LoopState domain w m t a (t 13)) (room : t 13 < t 15)
    (out : StoredFrequency t u) : LoopState domain w m u (storedFrequency t a) (u 22) := by
  have same : LoopKept t u := by
    intro i free
    simp at free
    apply out.kept <;> omega
  have ptr : u 21 = t 21 := by apply out.kept <;> decide
  have left : u 9 = t 9 := by apply out.kept <;> decide
  have cached : u 30 = t 30 := by apply out.kept <;> decide
  have data : u 18 = t 18 := by apply out.kept <;> decide
  have := out.count
  have := h.nonzero
  refine h.transfer same (by omega) ?_ ?_ (by omega) (by omega) ?_ ?_ (h.storedKeep room) ?_
  · rw [out.nonzero]
    split <;> omega
  · rw [out.remaining]
    omega
  · rw [cached]; exact h.cached
  · rw [data, cached]; exact h.bits
  intro i lo hi
  have := h.frequencies
  exact (storedFrequency.keep (by unfold frequencyAddr; omega)).trans (h.zero i (by omega) hi)

theorem LoopState.afterLatch (h : LoopState domain w m t a (t 22)) :
    LoopState domain w m (put t 13 (t 22)) a (t 22) := by
  have kept : LoopKept t (put t 13 (t 22)) := by
    intro i free
    simp at free
    rw [put, if_neg (by omega)]
  exact h.transfer kept h.count h.nonzero (Nat.le_refl _) (Nat.le_refl _) rfl
    h.cached h.bits h.keep h.zero

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Fse
