import Zstd.Sequence.CopyDispatchState
import Link.Fill

/-! The branch on length precedes the branch on the literal type.
    Consequently the empty case needs no premise about the source. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {w : Registers} {m : RAM}
  {start fuel base pos n tag src : Nat}

theorem CopyDispatchCode.beginRun (code : CopyDispatchCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+1214) w m)
    (h : CopyDispatchInput domain w m base pos n) :
    Link.AtPC text domain s (fuel+8) (if n = 0 then start+1368 else start+1222)
      (copyEnter rv w base) (copyCountRAM m (w 2) n) := by
  have := h.top
  have addr : rv.plus (rv.plus (w 8) (w 12)) 0 = w 8+w 12 := by
    rw [show rv.plus (w 8) (w 12) = w 8+w 12 from Nat.mod_eq_of_lt h.out]
    exact Nat.mod_eq_of_lt h.out
  apply hit.then_segment image (by decide)
  rw [code.enter,addr,show rv.plus (w 2) 32 = w 2+32 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load h.output h.ptr ?_
  dsimp only
  refine Link.Reaches.store h.values.1 ?_
  rw [h.count]
  split <;> exact Link.Reaches.tail _ _ _ _

private theorem CopyDispatchCode.tagRun (code : CopyDispatchCode (loadLinked text 0) start)
    (image : Link.Image text) {t : Registers} {stack dst : Nat}
    (hit : Link.AtPC text domain s fuel (start+1222) t (copyCountRAM m stack n))
    (sp : t 2 = stack) (out : t 12 = dst) (top : stack+108 < 2^64)
    (mapped : Mapped domain 4 (stack+104))
    (kind : readLE (copyDispatchRAM m stack n dst) 4 (stack+104) = tag) (plain : tag ≤ 1) :
    Link.AtPC text domain s (fuel+3) (if tag = 0 then start+1235 else start+1225)
      (put t 10 tag) (copyDispatchRAM m stack n dst) := by
  have low : rv.signed 32 tag = tag := if_pos (by omega : tag < 2^31)
  apply hit.then_segment image (by decide)
  rw [code.tag,sp,show rv.plus stack 24 = stack+24 from Nat.mod_eq_of_lt (by omega),
    show rv.plus stack 104 = stack+104 from Nat.mod_eq_of_lt (by omega)]
  unfold copyDispatchRAM at kind ⊢
  refine Link.Reaches.store out (Link.Reaches.load mapped kind ?_)
  dsimp only
  rw [low,show put t 10 tag 10 = tag from rfl]
  split <;> exact Link.Reaches.tail _ _ _ _

theorem CopyDispatchCode.select (code : CopyDispatchCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+1214) w m)
    (h : CopyDispatchInput domain w m base pos n) (live : n ≠ 0)
    (kind : readLE m 4 (w 2+104) = tag) (plain : tag ≤ 1) :
    ∃ t, t 10 = tag ∧ t 12 = base+pos ∧ (∀ i, i ∉ [10,12] → t i = w i) ∧
      Link.AtPC text domain s (fuel+11) (if tag = 0 then start+1235 else start+1225)
        t (copyDispatchRAM m (w 2) n (base+pos)) := by
  have ready := code.beginRun image hit h
  rw [if_neg live] at ready
  obtain ⟨_,dst,keep⟩ := h.values
  have tagged := code.tagRun image ready (keep 2 (by decide)) dst h.top
    (fun i lo hi => h.stack i (by omega) (by omega))
    ((copyDispatchRAM.tag m (w 2) n (base+pos)).trans kind) plain
  refine ⟨_,rfl,?_,?_,tagged⟩
  · rw [put,if_neg (by decide)]
    exact dst
  intro i free
  rw [put,if_neg (by simp at free; omega)]
  exact keep i free

theorem CopyDispatchCode.rawRun (code : CopyDispatchCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+1214) w m)
    (h : CopyDispatchInput domain w m base pos n) (live : n ≠ 0)
    (kind : readLE m 4 (w 2+104) = 0) (source : readLE m 8 (w 2+96) = src) :
    ∃ r, r 10 = 1 ∧ r 12 = base+pos ∧ r 19 = src ∧
      (∀ i, i ∉ [10,12,19] → r i = w i) ∧
      Link.AtPC text domain s (fuel+14) (if n ≠ 1 then start+1355 else start+1238)
        r (copyDispatchRAM m (w 2) n (base+pos)) := by
  obtain ⟨t,_,dst,keep,test⟩ := code.select image hit h live kind (by decide)
  rw [if_pos rfl] at test
  have := h.top
  refine ⟨put (put t 19 src) 10 1,rfl,dst,rfl,?_,?_⟩
  · intro i free
    simp at free
    simp only [put,free,↓reduceIte]
    exact keep i (by simp; omega)
  apply test.then_segment image (k := 3) (by decide)
  rw [code.raw,keep 2 (by decide),show rv.plus (w 2) 96 = w 2+96 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (fun i lo hi => h.stack i (by omega) (by omega))
    ((copyDispatchRAM.source m (w 2) n (base+pos)).trans source) ?_
  dsimp only
  rw [keep 22 (by decide),h.count,show put (put t 19 src) 10 (rv.plus 0 1) 10 = 1 from rfl]
  split <;> exact Link.Reaches.tail _ _ _ _

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block
