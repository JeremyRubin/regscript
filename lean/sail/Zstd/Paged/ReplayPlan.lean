import Zstd.Paged.MatchRun
import RegScript.ZstdPlan

/-! The linked planner writes a 16-bit destination page for each
    source fragment. Position updates and data writes leave it intact. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged.Match

open ZstdMatch (pieceLength pagePieces copyPieces)

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 500000


variable {domain : Nat → Prop} {o : Output} {m a bytes initial next : RAM}
  {pos n count dist len : Nat}

variable {src : Nat}

def Recorded (o : Output) (m a : RAM) (pos dist len : Nat) : Prop :=
  o.last ≠ 0 → ∀ src, src*2048 < o.size →
    readLE a 2 (o.last+2*src) =
      Zstd.Native.stores src (readLE m 2 (o.last+2*src)) pos dist len

theorem copied.mark (h : o.Layout domain) (live : pos < o.size)
    (room : pos%2048+n ≤ 2048) (dist : Nat)
    (enabled : o.last ≠ 0) (page : src*2048 < o.size) :
    readLE (o.after (copied o m pos dist n) pos n) 2 (o.last+2*src) =
      if (pos-dist)/2048 = src then pos/2048 else readLE m 2 (o.last+2*src) := by
  have record := h.recordLast enabled
  have buffer := h.bufferLast enabled
  unfold Output.lastBytes at record buffer
  have := h.limit
  have := o.slot_lt (pos/2048)
  have stable : readLE (o.after (copied o m pos dist n) pos n) 2 (o.last+2*src) =
      readLE (preparedRAM o m pos dist) 2 (o.last+2*src) := by
    apply read_same
    intro i lo hi
    rw [Output.after, store_outside _ _ _ _ _ (by omega)]
    exact copied.outside _ _ _ _ _ _ (by unfold Output.address Output.page; omega)
  rw [stable,preparedRAM,Output.note,if_neg enabled]
  split
  · rename_i same
    rw [same]
    exact read_store _ _ _ _ (by omega)
  apply read_same
  intro i lo hi
  rw [store_outside _ _ _ _ _ (by omega),o.install_outside _ _ _ (by omega)]

theorem run.recorded (h : o.Layout domain) (cap : pos+len ≤ o.size)
    (success : (run o m pos dist len).1 = 1) :
    Recorded o m (run o m pos dist len).2.1 pos dist len := by
  induction len using Nat.strongRecOn generalizing pos m with
  | ind len ih =>
    intro enabled src page
    rw [run] at success ⊢
    by_cases live : 0 < len
    · rw [dif_pos live] at success ⊢
      split at success
      · rename_i owned
        rw [if_pos owned]
        dsimp only at success ⊢
        obtain ⟨positive,small,room,_⟩ := ZstdMatch.piece_bounds (p := pos) (d := dist) live
        have rest := ih (len-pieceLength pos dist len) (by omega) (by omega) success
        rw [rest enabled src page,copied.mark h (by omega) room dist enabled page]
        conv => rhs; rw [Zstd.Native.stores,dif_pos live]
      contradiction
    rw [dif_neg live,Zstd.Native.stores,dif_neg live]

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Match
