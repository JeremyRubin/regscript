import Zstd.Sequence.Emit

/-! The suffix updates only its output bytes, the position and the
    literal descriptor above the emitter stack. Both kinds leave the
    position at the end of the newly emitted bytes. -/
namespace RegScript.RV64.SailProof.ZstdOp.Emit

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {domain : Nat → Prop} {w : Registers} {m : RAM} {base src kind pos : Nat}

private theorem emitRAM.stable (w : Registers) (m : RAM) (base src kind pos i : Nat)
    (lit : i < w 12 ∨ w 12+16 ≤ i) (out : i < base+pos ∨ base+pos+w 13 ≤ i) :
    emitRAM w m base src kind pos i = advancedAt w m pos i := by
  rw [emitRAM,drained,store_outside _ _ _ _ _ (by omega)]
  split
  · rw [shifted,store_outside _ _ _ _ _ (by omega),Link.moveBytes,if_neg (by omega)]
  exact if_neg (by omega)

theorem Resident.outside (h : Resident domain w m base src kind pos) (i : Nat)
    (above : w 2 ≤ i) (position : i < w 11+8 ∨ w 11+12 ≤ i)
    (lit : i < w 12 ∨ w 12+16 ≤ i) (out : i < base+pos ∨ base+pos+w 13 ≤ i) :
    emitRAM w m base src kind pos i = m i := by
  rw [emitRAM.stable _ _ _ _ _ _ i lit out,advancedAt,store_outside _ _ _ _ _ position,h.keep i above]

theorem Resident.position (h : Resident domain w m base src kind pos)
    (away : base+pos+w 13 ≤ w 11+8 ∨ w 11+12 ≤ base+pos) :
    readLE (emitRAM w m base src kind pos) 4 (w 11+8) = pos+w 13 := by
  have := h.separate
  have := h.size
  rw [read_same (other := advancedAt w m pos) _ _
    (fun i lo hi => emitRAM.stable w m base src kind pos i (by omega) (by omega))]
  exact (read_store _ _ _ _ (by omega)).trans (Nat.add_comm _ _)

theorem Resident.read (h : Resident domain w m base src kind pos)
    (output : Destination domain w (base+pos)) (source : w 2 ≤ src)
    (away : src+w 13 ≤ w 11+8 ∨ w 11+12 ≤ src) (i : Nat) (inside : i < w 13) :
    emitRAM w m base src kind pos (base+pos + i) = m (src + if kind = 0 then i else 0) := by
  have := output.away
  rw [emitRAM,drained,store_outside _ _ _ _ _ (by omega)]
  split
  · rw [shifted,store_outside _ _ _ _ _ (by omega),Link.moveBytes.read i inside,
      advancedAt,store_outside _ _ _ _ _ (by omega),h.keep _ (by omega)]
  rw [Link.fillBytes,if_pos (by omega)]
  simp

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Emit
