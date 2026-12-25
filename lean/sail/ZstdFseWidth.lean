import ZstdFseWidthBits

/-! A live frequency starts by checking the alphabet bound. The resulting
    width selects either the cached-bit path or the input refill path.
    Both exits leave the bit reservoir and source position unchanged. -/
namespace RegScript.RV64.SailProof.ZstdOp.Fse

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

structure WidthReady (w t : Registers) : Prop where
  value : t 22 = (w 19+1).log2
  low : 1 ≤ t 22
  high : t 22 ≤ 9
  kept : ∀ i, i ≠ 11 → i ≠ 22 → i ≠ 24 → t i = w i

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {m : RAM}
  {w t : Registers} {fuel start : Nat}

theorem WidthReady.masks (res : WidthReady w t) (h : WidthMasks w) : WidthMasks t :=
  ⟨(res.kept 16 (by decide) (by decide) (by decide)).trans h.two,
   (res.kept 7 (by decide) (by decide) (by decide)).trans h.pairs,
   (res.kept 28 (by decide) (by decide) (by decide)).trans h.quads,
   (res.kept 29 (by decide) (by decide) (by decide)).trans h.bytes,
   (res.kept 31 (by decide) (by decide) (by decide)).trans h.scale⟩

private theorem widthReady (h : WidthMasks w) (live : 0 < w 19) (small : w 19 ≤ 512) :
    WidthReady w (widthRegs rv w (w 19+1)) := by
  have value := widthRegs.value (x := w 19+1) h (by omega) (by omega)
  have nz : w 19+1 ≠ 0 := by omega
  refine ⟨value, ?_, ?_, fun _ a b _ => widthRegs.keep rv w _ a b⟩
  · rw [value]
    exact Nat.le_of_not_lt (fun bad => (show ¬w 19+1 < 2^1 by omega) ((Nat.log2_lt nz).mp bad))
  · rw [value]
    exact Nat.le_of_lt_succ ((Nat.log2_lt nz).mpr (by omega))

private theorem WidthReady.mark (h : WidthReady w t) : WidthReady w (put t 24 (w 21)) := by
  refine ⟨h.value, h.low, h.high, fun i a b c => ?_⟩
  rw [put, if_neg c]
  exact h.kept i a b c

theorem WidthCode.run (code : WidthCode (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+68) w m) (h : WidthMasks w)
    (live : 0 < w 19) (small : w 19 ≤ 512) (ptr : w 21 < 2^64) :
    if w 13 ≥ w 15 then Link.AtPC text domain s (fuel+1) (start+20) w m
    else ∃ t, WidthReady w t ∧
      if w 30 ≥ (w 19+1).log2 then
        t 24 = w 21 ∧ Link.AtPC text domain s (fuel+30) (start+122) t m
      else t 24 = w 24 ∧ Link.AtPC text domain s (fuel+28) (start+100) t m := by
  have room := code.room rv w
  split
  · next full =>
    rw [if_pos full] at room
    exact hit.then_tail image (by decide) room
  next free =>
    rw [if_neg free] at room
    have next := hit.then_tail image (by decide) room
    have one : rv.addWord (w 19) 1 = w 19+1 := by
      change addw _ _ = _
      rw [addw, Nat.mod_eq_of_lt (by omega), sx, if_pos (by omega)]
    have seed := code.seed rv w
    rw [one, h.two, if_pos (by omega)] at seed
    have startBits := next.then_tail image (by decide) seed
    have filled := startBits.then_tail image (by decide) (code.spread rv _)
    let t := widthRegs rv w (w 19+1)
    have done : Link.AtPC text domain s (fuel+27) (start+99) t m :=
      filled.then_tail image (by decide) (code.count rv _)
    have res : WidthReady w t := widthReady h live small
    have test := code.enough rv t
    rw [res.kept 30 (by decide) (by decide) (by decide), res.value] at test
    by_cases ok : w 30 ≥ (w 19+1).log2
    · rw [if_pos ok] at test
      have enough := done.then_tail image (by decide) test
      have ready := code.ready rv t
      have same : rv.plus (t 21) 0 = w 21 := by
        rw [res.kept 21 (by decide) (by decide) (by decide)]
        exact Nat.mod_eq_of_lt ptr
      rw [same] at ready
      refine ⟨_, res.mark, ?_⟩
      rw [if_pos ok]
      exact ⟨rfl, enough.then_tail image (by decide) ready⟩
    · rw [if_neg ok] at test
      refine ⟨_, res, ?_⟩
      rw [if_neg ok]
      exact ⟨widthRegs.keep rv w _ (by decide) (by decide), done.then_tail image (by decide) test⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Fse
