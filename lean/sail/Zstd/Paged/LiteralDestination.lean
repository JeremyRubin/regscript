import Zstd.Paged.LiteralTargetInstall

/-! Each fragment stops at the end of its page. At an interior offset
    the destination is the cached page, so there is no tape read. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged

open Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 180000

variable {domain : Nat → Prop} {o : Output} {m : RAM} {s : Cpu}
  {w t u : Registers} {fuel pos i : Nat}


private theorem room_values (op : Alu) (w : Registers) (pos : Nat) :
    let r := Literal.room op w pos
    r 10 = op.mask pos 2047 ∧ r 11 = op.minus (w 26) (op.mask pos 2047) ∧
      r 12 = pos ∧ r 20 = op.plus (w 8) 0 ∧
      (∀ i, i ≠ 20 → volatile i = false → r i = w i) := by
  refine ⟨rfl,rfl,rfl,rfl,?_⟩
  intro i ne quiet
  have free : i ≠ 10 ∧ i ≠ 11 ∧ i ≠ 12 := by simp [volatile] at quiet; omega
  simp only [Literal.room,put,ne,free,↓reduceIte]

private theorem offset_eq (pos : Nat) : rv.mask pos 2047 = pos%2048 :=
  Nat.and_two_pow_sub_one_eq_mod pos 11

private theorem room_eq (pos : Nat) : rv.minus 2048 (pos%2048) = 2048-pos%2048 := by
  change sub 2048 (pos%2048) = _
  unfold sub
  omega

private theorem clip {text : List Nat} (image : Link.Image text)
    (code : Literal.TargetCode (loadLinked text 0) ZstdPC.emit) (r : Registers)
    (path : Link.AtPC text domain s fuel
      (if w 8 < 2048-pos%2048 then ZstdPC.emit+47 else ZstdPC.emit+46) r m)
    (mask : r 10 = pos%2048) (left : r 11 = 2048-pos%2048) (position : r 12 = pos)
    (size : r 20 = w 8) (keep : ∀ i, i ≠ 20 → volatile i = false → r i = w i) :
    ∃ k t, (∀ i, i ≠ 20 → volatile i = false → t i = w i) ∧
      t 20 = min (w 8) (2048-pos%2048) ∧ t 10 = pos%2048 ∧ t 12 = pos ∧
      Link.AtPC text domain s k (ZstdPC.emit+47) t m := by
  by_cases less : w 8 < 2048-pos%2048
  · rw [if_pos less] at path
    rw [Nat.min_eq_left (by omega)]
    exact ⟨_,r,keep,size,mask,position,path⟩
  rw [if_neg less] at path
  have step := code.clip rv r
  rw [left,show rv.plus (2048-pos%2048) 0 = 2048-pos%2048 from Nat.mod_eq_of_lt (by omega)] at step
  rw [Nat.min_eq_right (by omega)]
  refine ⟨_,put r 20 (2048-pos%2048),?_,rfl,mask,position,path.then_tail image (by decide) step⟩
  intro i ne quiet
  rw [put,if_neg ne]
  exact keep i ne quiet

private theorem fragment {text : List Nat} (image : Link.Image text)
    (code : Literal.TargetCode (loadLinked text 0) ZstdPC.emit) (hit : Link.AtPC text domain s fuel (ZstdPC.emit+41) w m)
    (h : o.Layout domain) (atPos : o.At m pos) (ptr : w 19 = o.ptr)
    (length : w 8 < 2^31) (page : w 26 = 2048) :
    ∃ k t, (∀ i, i ≠ 20 → volatile i = false → t i = w i) ∧
      t 20 = min (w 8) (2048-pos%2048) ∧ t 10 = pos%2048 ∧ t 12 = pos ∧
      Link.AtPC text domain s k (ZstdPC.emit+47) t m := by
  let r := Literal.room rv w pos
  obtain ⟨mask,left,position,size,keep⟩ := room_values rv w pos
  rw [offset_eq] at mask
  rw [page,offset_eq,room_eq] at left
  rw [show rv.plus (w 8) 0 = w 8 from Nat.mod_eq_of_lt (by omega)] at size
  have path : Link.AtPC text domain s (fuel+5)
      (if w 8 < 2048-pos%2048 then ZstdPC.emit+47 else ZstdPC.emit+46) r m := by
    have := h.recordTop
    apply hit.then_segment image (by decide)
    rw [code.size,ptr,show rv.plus o.ptr 8 = o.ptr+8 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i lo hi => h.record i (by omega) (by omega)) atPos.position ?_
    dsimp only
    rw [show Literal.room rv w pos 11 = 2048-pos%2048 from left]
    split <;> exact Link.Reaches.tail _ _ _ _
  exact clip image code r path mask left position size keep

theorem literalDestination (hit : Link.AtPC text domain s fuel (ZstdPC.emit+41) w m)
    (h : o.Layout domain) (st : o.Stored m) (atPos : o.At m pos) (live : pos < o.size)
    (ptr : w 19 = o.ptr) (length : w 8 < 2^31) (three : w 22 = 3) (page : w 26 = 2048) :
    ∃ k t, (∀ i, i ≠ 20 → volatile i = false → t i = w i) ∧
      t 20 = min (w 8) (2048-pos%2048) ∧ t 11 = o.page (pos/2048) ∧ t 10 = pos%2048 ∧
      Link.AtPC text domain s k (ZstdPC.emit+76) t (o.install m pos) := by
  obtain ⟨k,t,keep,size,offset,value,path⟩ := fragment verifier_image Literal.targetCode hit h atPos ptr length page
  have step := Literal.targetCode.test rv t
  rw [offset] at step
  by_cases boundary : pos%2048 = 0
  · rw [if_pos boundary] at step
    obtain ⟨j,u,same,eq,actual,back⟩ := Literal.install
      (path.then_tail verifier_image (by decide) step) h st ((keep 19 (by decide) rfl).trans ptr)
      ((keep 22 (by decide) rfl).trans three) value live boundary
    exact ⟨j,u,fun i ne q => (same i q).trans (keep i ne q),
      (same 20 rfl).trans size,actual,eq.trans offset,back⟩
  rw [if_neg boundary] at step
  have current := path.then_tail verifier_image (by decide) step
  refine ⟨k+1+2,put t 11 (o.page (pos/2048)),?_,size,rfl,offset,?_⟩
  · intro i ne quiet
    have free : i ≠ 11 := by simp [volatile] at quiet; omega
    rw [put,if_neg free,keep i ne quiet]
  have := h.recordTop
  apply current.then_segment verifier_image (by decide)
  rw [Literal.targetCode.current,keep 19 (by decide) rfl,ptr,
    show rv.plus o.ptr 152 = o.ptr+152 from Nat.mod_eq_of_lt (by omega),Output.install,if_neg boundary]
  exact Link.Reaches.load (fun i lo hi => h.record i (by omega) (by omega))
    (atPos.current boundary) (Link.Reaches.tail _ _ _ _)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged
