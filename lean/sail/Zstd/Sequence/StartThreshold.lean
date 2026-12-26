import Zstd.Sequence.StartLog
import Zstd.Sequence.StartWidth

/-! Both marker paths reach one unsigned threshold check. The word
    addition is exact because the compressed block has at most 128 KiB
    and the last byte contributes at most seven data bits. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 50000

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {u t v : Registers}
  {m : RAM} {fuel start : Nat}

private theorem StartCode.floor (code : StartCode (loadLinked text 0) start)
    (image : Link.Image text) {w : Registers} (nz : w 14 ≠ 0) (hi : w 14 < 256)
    (hit : Link.AtPC text domain s fuel (if w 14 ≠ 1 then start+795 else start+209) w m) :
    ∃ k v, Link.AtPC text domain s (fuel+k) (start+823) v m ∧
      v 14 = (w 14).log2 ∧ ∀ i, i ≠ 14 → i ≠ 16 → i ≠ 17 → v i = w i := by
  by_cases one : w 14 = 1
  · rw [if_neg (show ¬ w 14 ≠ 1 from fun ne => ne one)] at hit
    refine ⟨2, _, hit.then_tail image (by decide) (code.one rv w), ?_, ?_⟩
    · rw [one]
      rfl
    intro i ne _ _
    rw [put,if_neg ne]
  rw [if_pos one] at hit
  have spread := hit.then_tail image (by decide) (code.spread rv w)
  have pairs := spread.then_tail image (by decide) (code.pairs rv _)
  have done := pairs.then_tail image (by decide) (code.count rv _)
  exact ⟨28, markerLog rv w, done, markerLog.value (Nat.pos_of_ne_zero nz) hi, markerLog.keep rv w⟩

theorem StartCode.threshold (code : StartCode (loadLinked text 0) start)
    (image : Link.Image text) (h : StartInput domain u t m) (live : startSize u m ≠ 0)
    (nz : startByte u m ≠ 0)
    (hit : Link.AtPC text domain s fuel (start+201) (markerRegs u t m) (startRAM u t m)) :
    ∃ k v, StartReady u t m v ∧
      Link.AtPC text domain s (fuel+k) (start+startExit u m) v (startRAM u t m) := by
  obtain ⟨k,v,path,power,same⟩ := code.floor image (w := widthRegs u t m)
    nz (startByte.bound u m) (code.width image h hit)
  have ready := h.widthReady live nz power same
  refine ⟨8+k+2, _, ready, ?_⟩
  rw [← Nat.add_assoc fuel (8+k) 2, ← Nat.add_assoc fuel 8 k]
  have check := code.enough rv v
  dsimp only at check
  have left : rv.addWord (v 14) (v 15) = startLeft u m := ready.left
  have width : v 13 = startWidth u m := ready.width
  simp only [startExit, live, nz, false_or]
  split
  · rw [if_pos (by omega)] at check
    exact path.then_tail image (by decide) check
  rw [if_neg (by omega)] at check
  exact path.then_tail image (by decide) check

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block
