import Zstd.Huffman.HistogramUpdate

/-! Select one counter and apply the linked load, increment, store
    and loop-back branch. The counter index is already validated. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block.Histogram

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {t v : Registers} {m a : RAM}
  {start fuel x : Nat} {ws done rest : List Nat}

private theorem updateTrace (code : Code (loadLinked text 0) start) (op : Alu) (v : Registers) :
    runSegment (loadLinked text 0) op 8 (start+328) v =
      .read 4 (op.plus (v 29) 0) fun bin =>
        let r := nextRegs op v bin
        .write 4 (op.plus (v 29) 0) (op.low (r 21))
          (if r 28 ≠ 0 then .tail (address (start+320)) r else .tail (address (start+336)) r) :=
  code.update op v

theorem Code.increment (code : Code (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+328) v a) (h : Input domain t m ws)
    (splitAt : ws = done ++ x::rest) (state : Indexed t v done x (x::rest).length)
    (bins : Bins t m a done) (good : x ≤ 11) :
    ∃ r b, State t r (done ++ [x]) rest.length ∧ Bins t m b (done ++ [x]) ∧
      Link.AtPC text domain s (fuel+8) (if rest.length ≠ 0 then start+320 else start+336) r b := by
  have small := h.small
  rw [splitAt,List.length_append] at small
  obtain ⟨fixed,count⟩ := state.advance h.top small good
  refine ⟨_,_,fixed,bins.add good (by simp only [List.length_cons] at small; omega),?_⟩
  have fits : Histogram.slot t x < 2^64 := by have := h.top; unfold Histogram.slot; omega
  have mapped : Mapped domain 4 (Histogram.slot t x) := by
    unfold Histogram.slot
    exact fun p lo hi => h.bins p (by omega) (by omega)
  have cnt : done.count x ≤ done.length := List.count_le_length
  have value : rv.low (nextRegs rv v (done.count x) 21) = done.count x+1 := by
    rw [count]
    exact Nat.mod_eq_of_lt (by omega)
  have left : nextRegs rv v (done.count x) 28 = rest.length := fixed.remaining
  apply hit.then_segment image (by decide)
  rw [updateTrace code,state.addr,show rv.plus (Histogram.slot t x) 0 = Histogram.slot t x from Nat.mod_eq_of_lt fits]
  refine Link.Reaches.load mapped (bins.read x good) ?_
  dsimp only
  rw [left]
  refine Link.Reaches.store value ?_
  split <;> exact Link.Reaches.tail _ _ _ _

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block.Histogram
