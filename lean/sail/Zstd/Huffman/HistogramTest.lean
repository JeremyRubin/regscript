import Zstd.Huffman.HistogramState

/-! The unsigned comparison after subtracting 2048 accepts exactly
    the inclusive range from one to 2047. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block.Histogram

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {t r : Registers} {m a : RAM}
  {start fuel : Nat} {ws : List Nat}

private theorem reject (x offset threshold : Nat) (small : x < 2^31)
    (o : offset = 2^64-2048) (k : threshold = 2^64-2047) :
    rv.addWord x offset < rv.plus 0 threshold ↔ ¬ (0 < x ∧ x < 2048) := by
  change addw x offset < add 0 threshold ↔ _
  unfold addw sx add
  split <;> omega

private def tested (op : Alu) (r : Registers) :=
  put (put r 17 (op.addWord (r 16) (2^64-2048))) 5 (op.plus 0 (2^64-2047))

private theorem testFields (op : Alu) (base : Base t r) :
    Base t (tested op r) ∧ tested op r 16 = r 16 := by
  refine ⟨⟨?_,base.work,base.next,base.left⟩,rfl⟩
  intro j free
  have kept := base.keep j free
  simp at free
  simp only [tested,put,free,↓reduceIte,kept]

private theorem testTrace (code : Code (loadLinked text 0) start) (op : Alu) (r : Registers) :
    runSegment (loadLinked text 0) op 3 (start+336) r =
      if op.addWord (r 16) (2^64-2048) < op.plus 0 (2^64-2047) then
        .tail (address (start+502)) (tested op r)
      else .tail (address (start+339)) (tested op r) :=
  code.test op r

theorem Code.finish (code : Code (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+336) r a) (small : ws.length ≤ 255)
    (state : State t r ws 0) (bins : Bins t m a ws) :
    Result text domain s start t m ws := by
  have step := testTrace code rv r
  have := state.bound
  rw [state.total] at step
  have bad := reject (sum ws) (2^64-2048) (2^64-2047) (by omega) rfl rfl
  obtain ⟨base,total⟩ := testFields rv state.toBase
  refine ⟨fuel+3,_,a,base,bins.outside,?_⟩
  split
  · next ok =>
    rw [if_neg (fun lt => (bad.mp lt) ok.2)] at step
    exact ⟨bins,total.trans state.total,hit.then_tail image (by decide) step⟩
  next no =>
    rw [if_pos (bad.mpr (fun pass => no ⟨state.good,pass⟩))] at step
    exact hit.then_tail image (by decide) step

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block.Histogram
