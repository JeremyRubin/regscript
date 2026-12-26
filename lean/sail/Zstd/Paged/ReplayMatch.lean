import Zstd.Paged.HistoryStream
import Zstd.Paged.MatchRun
import RegScript.ZstdReplayPiece

/-! Only the seed of a match needs the source page. The rest comes
    from the repeated period within the destination fragment. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged.Match

open ZstdMatch (pieceLength pagePieces copyPieces)

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 500000


variable {domain : Nat → Prop} {o : Output} {m a bytes initial next : RAM}
  {pos n count dist len : Nat}

theorem preparedRAM.buffer (h : o.Layout domain) (live : pos < o.size)
    (before : o.Buffer m initial bytes pos) (dist : Nat) :
    o.Buffer (preparedRAM o m pos dist) initial bytes pos := by
  intro i hi
  have := h.recordBuffer
  unfold preparedRAM
  rw [o.note_outside _ _ _ _ live (fun nz => by have := h.bufferLast nz; omega),
    o.install_outside _ _ _ (by omega),before i hi]

theorem copied.owners (h : o.Layout domain) (hist : o.History m initial bytes pos)
    (live : pos < o.size) (room : pos%2048+n ≤ 2048) (dist : Nat) :
    o.Owners (copied o m pos dist n) (pos/2048+1) := by
  apply hist.installed h live
  intro i lo hi
  have := h.recordBuffer
  have := o.slot_lt (pos/2048)
  rw [copied.outside _ _ _ _ _ _ (by unfold Output.address Output.page; omega),
    preparedRAM, o.note_outside _ _ _ _ live (fun nz => by have := h.recordLast nz; omega)]

theorem copied.buffer (h : o.Layout domain) (before : o.Buffer m initial bytes pos)
    (live : pos < o.size) (positive : 0 < dist) (prior : dist ≤ pos)
    (available : Zstd.available o.slot pos dist)
    (room : pos%2048+n ≤ 2048) (source : (pos-dist)%2048+n ≤ 2048) :
    o.Buffer (copied o m pos dist n) initial (ZstdCopy.copy bytes pos dist n) (pos+n) := by
  have prepared := preparedRAM.buffer h live before dist
  intro i hi
  rw [Zstd.Physical.replay_piece _ _ _ positive prior room, copied,period,
    o.address_eq,o.address_eq]
  simp only [Nat.add_assoc,Nat.add_le_add_iff_left,Nat.add_lt_add_iff_left,Nat.add_sub_add_left]
  split
  · rename_i inside
    let j := i - Zstd.Physical.address o.slot pos
    have lt : j < n := by unfold j; omega
    have upper : j%dist < min dist n :=
      Nat.lt_min.mpr ⟨Nat.mod_lt _ positive,Nat.lt_of_le_of_lt (Nat.mod_le _ _) lt⟩
    have fits : Zstd.Physical.address o.slot (pos-dist) + j%dist < 131072 := by
      have := o.slot_lt ((pos-dist)/2048)
      unfold Zstd.Physical.address
      omega
    rw [prepared _ fits]
    exact Zstd.Physical.seed _ _ _ (n := n) prior available
      (by unfold pieceLength; change j%dist < _; omega)
  exact prepared i hi

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Match
