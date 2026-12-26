import Zstd.Huffman.CanonicalState

/-! Before iteration i, bins 1 through i contain offsets. The
    remaining bins retain the original counts. Register 5 holds
    the next offset, the sum of the preceding rank widths. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block.Canonical

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 500000

structure Ranked (v : Registers) (m a : RAM) (ws : List Nat) (log i : Nat) : Prop where
  read : ∀ w, 0 < w → w ≤ log → readLE a 4 (Histogram.slot v w) =
    if w ≤ i then rankStart ws w else ws.count w
  outside : ∀ p, Outside v log p → a p = m p

structure Rank (v r : Registers) (ws : List Nat) (log i : Nat) : Prop where
  keep : Keep v r
  head : r 5 = rankStart ws (i+1)
  ptr : r 6 = Histogram.slot v (i+1)
  width : r 11 = log+1
  index : r 15 = i
  limit : r 16 = ws.length
  endPtr : r 17 = Histogram.slot v (log+1)

variable {domain : Nat → Prop} {v r : Registers} {a m : RAM}
  {ws : List Nat} {log i : Nat}

theorem Ranked.next (h : Input domain v m ws log) (mem : Ranked v m a ws log i)
    (more : i < log) :
    Ranked v m (storeLE a 4 (Histogram.slot v (i+1)) (rankStart ws (i+1))) ws log (i+1) := by
  have := h.cap
  have := h.rankBound (w := i+1) (by omega) (by omega)
  constructor
  · intro w lo hi
    by_cases eq : w = i+1
    · subst w
      rw [if_pos (Nat.le_refl _),read_store _ _ _ _ (by omega)]
    have same : readLE (storeLE a 4 (Histogram.slot v (i+1)) (rankStart ws (i+1))) 4
        (Histogram.slot v w) = readLE a 4 (Histogram.slot v w) := by
      apply read_same
      unfold Histogram.slot
      exact fun p lo hi => store_outside _ _ _ _ _ (by omega)
    rw [same,mem.read w lo hi]
    split <;> split <;> first | rfl | omega
  intro p away
  rw [store_outside _ _ _ _ _ (by unfold Histogram.slot; unfold Outside at away; omega)]
  exact mem.outside p away

theorem Input.initRank (h : Input domain v m ws log) : Rank v (init rv v) ws log 0 := by
  have := h.length
  have := h.small
  have := h.hi
  have := h.top
  refine ⟨?_,?_,?_,?_,h.even,?_,?_⟩
  · intro j free
    simp at free
    simp only [init,put,free,↓reduceIte]
  · simp [init,put,rankStart,rv,add]
  · change add (v 2) 476 = _
    unfold Histogram.slot add
    omega
  · change rv.plus (v 17) 1 = _
    rw [h.depth]
    exact Nat.mod_eq_of_lt (by omega)
  · change addw (v 11) 1 = _
    unfold addw sx
    split <;> omega
  change add (add (v 2) 476) (slli (v 17) 32 >>> 30) = _
  rw [h.depth,Histogram.slot,slli,Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow]
  unfold add
  omega

private theorem scale (x i : Nat) (narrow : i < 32) (small : x <<< i < 2^31) :
    rv.leftWord x i = x <<< i := by
  change sllw _ _ = _
  rw [sllw,slli,Nat.mod_eq_of_lt narrow,Nat.mod_eq_of_lt (by omega : x <<< i < 2^64),
    Nat.mod_eq_of_lt (by omega),sx,if_pos small]

theorem Rank.step (h : Input domain v m ws log) (reg : Rank v r ws log i) (more : i < log) :
    Rank v (offset rv r (ws.count (i+1))) ws log (i+1) := by
  have := h.top
  have := h.hi
  have := h.small
  have := h.cap
  have bound := h.rankBound (w := i+2) (by omega) (by omega)
  rw [rankStart.next] at bound
  have bin : ws.count (i+1) ≤ ws.length := List.count_le_length
  have good : ws.count (i+1) <<< i < 2^31 :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left ..) bound) (by omega)
  have signed : rv.signed 32 (ws.count (i+1)) = ws.count (i+1) := if_pos (by omega)
  refine ⟨?_,?_,?_,reg.width,?_,reg.limit,reg.endPtr⟩
  · intro j free
    have keep := reg.keep j free
    simp at free
    simp only [offset,put,free,↓reduceIte,keep]
  · change rv.plus (rv.leftWord (rv.signed 32 (ws.count (i+1))) (r 15)) (r 5) = _
    rw [signed,reg.index,reg.head,scale _ _ (by omega) good,rankStart.next,
      Nat.add_comm (rankStart ws (i+1))]
    exact Nat.mod_eq_of_lt (by omega)
  · change add (r 6) 4 = _
    rw [reg.ptr]
    unfold Histogram.slot add
    omega
  · change rv.plus (r 15) 1 = _
    rw [reg.index]
    exact Nat.mod_eq_of_lt (by omega)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block.Canonical
