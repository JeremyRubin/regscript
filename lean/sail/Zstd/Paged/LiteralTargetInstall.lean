import VerifierFetch
import Zstd.Paged.LiteralTargetLookup

/-! At a page boundary the first 64 destinations are implicit.
    Every later one comes from the tape. Both write the new owner
    and cache the page address before the first store to the page. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged.Literal

open Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 450000

variable {domain : Nat → Prop} {o : Output} {m : RAM} {s : Cpu}
  {w t u : Registers} {fuel pos i : Nat}

theorem targetCode : TargetCode (loadLinked text 0) ZstdPC.emit := zstd_paged_literal_target

private theorem selectSlot (hit : Link.AtPC text domain s fuel (ZstdPC.emit+50) w m)
    (h : o.Layout domain) (st : o.Stored m) (ptr : w 19 = o.ptr) (threshold : w 22 = 3)
    (value : w 12 = pos) (live : pos < o.size) :
    ∃ k t, Preserved w t ∧ t 10 = w 10 ∧ t 11 = pos/2048 ∧ t 12 = o.slot (pos/2048) ∧
      Link.AtPC text domain s k (ZstdPC.emit+69) t m := by
  have := h.limit
  have index : pageIndex rv w 11 = pos/2048 := by
    change w 12 >>> 11 = _
    rw [value,Nat.shiftRight_eq_div_pow]
  have high : pageIndex rv w 13 = pos/131072 := by
    change w 12 >>> 17 = _
    rw [value,Nat.shiftRight_eq_div_pow]
  have keep : Preserved w (pageIndex rv w) := by
    unfold pageIndex
    exact ((Preserved.put_reg _ 11 _ rfl).trans (Preserved.put_reg _ 13 _ rfl)).trans
      (Preserved.put_reg _ 12 _ rfl)
  have test : Link.AtPC text domain s (fuel+4)
      (if pos/2048 < 64 then ZstdPC.emit+69 else ZstdPC.emit+54) (pageIndex rv w) m := by
    apply hit.then_segment verifier_image (by decide)
    rw [targetCode.first]
    dsimp only
    simp only [high,show pos/131072 = 0 ↔ pos/2048 < 64 by omega]
    split <;> exact Link.Reaches.tail _ _ _ _
  by_cases early : pos/2048 < 64
  · rw [if_pos early] at test
    refine ⟨_,_,keep,rfl,index,?_,test⟩
    rw [Output.slot,RVSlot.optimized,if_pos early]
    change rv.plus (pageIndex rv w 11) 0 = _
    rw [index]
    exact Nat.mod_eq_of_lt (by omega)
  rw [if_neg early] at test
  obtain ⟨k,t,same,slot,back⟩ := targetCode.scheduled verifier_image test h st
    ((keep 19 rfl).trans ptr) ((keep 22 rfl).trans threshold) index early (by omega)
  refine ⟨k,t,?_,same 10 (by decide),(same 11 (by decide)).trans index,slot,back⟩
  intro i quiet
  refine (same i ?_).trans (keep i quiet)
  change i ≤ 11 ∨ 14 < i
  simp [volatile] at quiet
  omega

private theorem installed (h : o.Layout domain) (w : Registers)
    (ptr : w 19 = o.ptr) (slot : w 12 = o.slot i) :
    let t := arrive rv w o.base
    Preserved w t ∧ t 10 = w 10 ∧ t 11 = o.page i ∧ rv.plus (t 13) 24 = o.owner i := by
  have := o.slot_lt i
  have := h.recordTop
  have := h.bufferTop
  have offset : rv.leftWord (w 12) 11 = o.slot i * 2048 := by
    rw [slot]
    change sllw (o.slot i) 11 = _
    rw [sllw,slli,Nat.shiftLeft_eq,show 11%32 = 11 by decide]
    unfold sx
    split <;> omega
  have twice : rv.left (w 12) 1 = 2 * o.slot i := by
    rw [slot]
    change slli (o.slot i) 1 = _
    rw [slli,Nat.shiftLeft_eq]
    omega
  intro t
  refine ⟨?_,rfl,?_,?_⟩
  · intro j quiet
    have free : j ≠ 11 ∧ j ≠ 13 ∧ j ≠ 14 := by simp [volatile] at quiet; omega
    simp only [t,arrive,put,free,↓reduceIte]
  · change rv.plus o.base (rv.leftWord (w 12) 11) = _
    rw [offset]
    exact Nat.mod_eq_of_lt (by omega)
  change rv.plus (rv.plus (w 19) (rv.left (w 12) 1)) 24 = _
  rw [twice,ptr,show rv.plus o.ptr (2 * o.slot i) = o.ptr+2 * o.slot i from
    Nat.mod_eq_of_lt (by omega)]
  unfold Output.owner
  exact (Nat.mod_eq_of_lt (by omega : o.ptr+2 * o.slot i+24 < 2^64)).trans (by omega)

theorem install (hit : Link.AtPC text domain s fuel (ZstdPC.emit+50) w m)
    (h : o.Layout domain) (st : o.Stored m) (ptr : w 19 = o.ptr) (threshold : w 22 = 3)
    (value : w 12 = pos) (live : pos < o.size) (boundary : pos%2048 = 0) :
    ∃ k t, Preserved w t ∧ t 10 = w 10 ∧ t 11 = o.page (pos/2048) ∧
      Link.AtPC text domain s k (ZstdPC.emit+76) t (o.install m pos) := by
  have := h.limit
  have := h.recordTop
  obtain ⟨k,u,keep,same,index,slot,path⟩ := selectSlot hit h st ptr threshold value live
  obtain ⟨save,low,page,owner⟩ := installed h u ((keep 19 rfl).trans ptr) slot
  refine ⟨k+7,_,keep.trans save,low.trans same,page,?_⟩
  apply path.then_segment verifier_image (by decide)
  rw [targetCode.install,keep 19 rfl,ptr,show rv.plus o.ptr 0 = o.ptr from Nat.mod_eq_of_lt (by omega),
    show rv.plus o.ptr 152 = o.ptr+152 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (fun i lo hi => h.record i lo (by omega)) st.base ?_
  dsimp only
  rw [owner,page,index,show rv.half (pos/2048) = pos/2048 from Nat.mod_eq_of_lt (by omega),
    Output.install,if_pos boundary]
  exact Link.Reaches.store rfl (Link.Reaches.store rfl (Link.Reaches.tail _ _ _ _))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Literal
