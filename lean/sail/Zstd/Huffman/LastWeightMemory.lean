import Zstd.Huffman.LastWeightState

/-! The frame log, bins and weight array are disjoint. In particular
    the rank-one load sees the final increment when the residual is one. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block.LastWeight

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 450000

variable {domain : Nat → Prop} {t r : Registers} {a : RAM} {ws : List Nat}

theorem Input.mapped (h : Input domain t r a ws) (x : Nat) (good : x ≤ 11) :
    Mapped domain 4 (Histogram.slot t x) := by
  unfold Histogram.slot
  exact fun p lo hi => h.bins p (by omega) (by omega)

theorem Input.loggedBin (h : Input domain t r a ws) (x : Nat) (good : x ≤ 11) :
    readLE (logged t a ws) 4 (Histogram.slot t x) = ws.count x := by
  have := h.apart
  refine (read_same 4 _ ?_).trans (h.read x good)
  unfold Histogram.slot
  exact fun p lo hi => store_outside _ _ _ _ _ (by omega)

theorem Input.bin (h : Input domain t r a ws) (x : Nat) (good : x ≤ 11) :
    readLE (counted t a ws) 4 (Histogram.slot t x) = (full ws).count x := by
  have := h.small
  have cap : ws.count x ≤ ws.length := List.count_le_length
  rw [full,List.count_append]
  by_cases eq : last ws = x
  · rw [counted,eq,read_store _ _ _ _ (by omega)]
    simp
  have stable : readLE (counted t a ws) 4 (Histogram.slot t x) =
      readLE (logged t a ws) 4 (Histogram.slot t x) := by
    apply read_same
    unfold counted Histogram.slot
    exact fun p lo hi => store_outside _ _ _ _ _ (by omega)
  rw [stable,h.loggedBin x good]
  simp [eq]

theorem Input.finishedBin (h : Input domain t r a ws) (x : Nat) (good : x ≤ 11) :
    readLE (finished t a ws) 4 (Histogram.slot t x) = (full ws).count x := by
  have := h.small
  refine (read_same 4 _ ?_).trans (h.bin x good)
  unfold Histogram.slot
  exact fun p lo hi => store_outside _ _ _ _ _ (by omega)

theorem Input.finalByte (h : Input domain t r a ws) :
    (finished t a ws (t 2+212+ws.length)).toNat = last ws := by
  simp only [finished,storeLE,if_true]
  exact Nat.mod_eq_of_lt (by have := h.lastBound; omega)

theorem Input.finalLog (h : Input domain t r a ws) :
    readLE (finished t a ws) 4 (t 10+8) = log ws := by
  have := h.small
  have := h.apart
  have := h.lastBound
  have bound : readLE (logged t a ws) 4 (t 10+8) = log ws :=
    read_store _ _ _ _ (by have := h.logBound; omega)
  refine (read_same 4 _ ?_).trans bound
  intro p lo hi
  rw [finished,store_outside _ _ _ _ _ (by omega),counted,
    store_outside _ _ _ _ _ (by unfold Histogram.slot; omega)]

theorem finished.stable (t : Registers) (a : RAM) (ws : List Nat) (small : last ws ≤ 11) :
    Stable t a (finished t a ws) ws := by
  intro p frame table byte
  rw [finished,store_outside _ _ _ _ _ (by omega),counted,
    store_outside _ _ _ _ _ (by unfold Histogram.slot; omega),logged,store_outside _ _ _ _ _ frame]

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block.LastWeight
