import Zstd.Sequence.TransitionLook
import Zstd.Sequence.TransitionFields
import Zstd.Sequence.Initial
import Zstd.Sequence.Stores

/-! If the extra bits and the state transitions fit in 57 bits, the
    previous window has enough usable bits even with maximal padding.
    Otherwise reload from the remaining cursor. The next three reads
    can use the same bounds and cursor equation on either path. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block

open Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {domain : Nat → Prop} {s : Cpu} {u w : Registers} {m a : RAM}
  {work fuel off x y step : Nat} {q : SequenceStart}

theorem zstdTransitionWindow
    (hit : Link.AtPC text domain s fuel (if w 7 < 58 then ZstdPC.block+1100 else ZstdPC.block+1072) w a)
    (total : w 7 = off+x+y+step) (pos : w 1 = q.left-(off+x+y))
    (word : w 28 = window q.input q.left (off+x)) (shift : w 6 = y)
    (limit : w 19 = 63) (stack : w 2 = sp u) (region : Region domain u m work)
    (st : StateSlots u work a q.input q.tables q.ll q.off q.ml) (bounds : q.Bounds)
    (size : q.input.size ≤ 131072) (width : y ≤ 16) (bits : step ≤ 27)
    (enough : off+x+y+step ≤ q.left) :
    ∃ n r left used, r 6 = window q.input left used ∧ r 31 = left-used ∧ r 31 = w 1 ∧
      used+step ≤ 57 ∧ used+step ≤ left ∧
      (∀ i, i ∉ [6,7,19,23,28,29,30,31] → r i = w i) ∧
      Link.AtPC text domain s n (ZstdPC.block+1123) r a := by
  have := bounds.remaining
  by_cases reuse : w 7 < 58
  · rw [if_pos reuse] at hit
    obtain ⟨r,value,cursor,same,done⟩ := zstdTransitionReuse hit (by omega) word shift (by omega)
    refine ⟨_,r,q.left,off+x+y,value,cursor.trans pos,cursor,by omega,enough,?_,done⟩
    intro i free
    simp at free
    exact same i (by simp; omega)
  rw [if_neg reuse] at hit
  let n := (w 1+7)/8
  have bound : n ≤ q.input.size := by unfold n; omega
  have := st.cursor.bound
  have := region.input.range
  have := region.input.top
  have := region.input.fits 2
  obtain ⟨t,loaded,_,keep,ready⟩ := zstdTransitionLook hit limit (n := n) rfl (by omega)
    (by omega : u 11+u 12-q.input.size+n < 2^64) (by omega)
    (fun i lo hi => region.input.mapped i (by omega) (by omega))
    (by rw [stack]; exact st.base)
    (fun i lo hi => region.input.source i (by omega) (by omega))
  have cursor := keep 1 (by decide)
  obtain ⟨r,value,rest,same,done⟩ :=
    zstdTransitionAlign ready cursor (by omega) loaded st.cursor.bytes rfl bound
  refine ⟨_,r,w 1,0,value,rest.trans cursor,rest.trans cursor,by omega,by omega,?_,done⟩
  intro i free
  refine Eq.trans (same i ?_) (keep i free)
  simp at free
  simp
  omega

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block
