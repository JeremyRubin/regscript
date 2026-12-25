import ZstdBlockHeader

/-! Classify raw and run-length headers, and reject any truncated
  header, including both Huffman literal kinds. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {domain : Nat → Prop} {text : List Nat} {s : Cpu} {w t : Registers}
  {m : RAM} {start fuel pc : Nat}

structure Plain (w t : Registers) (b : Nat) : Prop extends Fixed w t where
  state : t 10 = w 10
  data : t 11 = w 11
  len : t 12 = w 12
  out : t 13 = w 13
  limit : t 14 = w 14
  first : t 8 = b
  mode : t 15 = kind b
  width : t 17 = plainWidth b

def headerBytes (b : Nat) := if 1 < kind b then codedWidth b else plainWidth b

theorem EntryCode.plain (code : EntryCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel start w m)
    (h : Input domain w) (nonempty : w 12 ≠ 0) (raw : kind (byte w m) ≤ 1) :
    ∃ t, Plain w t (byte w m) ∧ Link.AtPC text domain s (fuel+27)
      (if w 12 < plainWidth (byte w m) then start+502 else start+27) t (tagMem w m) := by
  have atTag := code.classify image hit h nonempty
  rw [if_neg (by omega)] at atTag
  let b := byte w m
  let r := put (tagged w m) 16 (b &&& 4)
  have width := code.width rv (tagged w m)
  have fixed : Fixed w r := (tagged.fixed w m).keep (Preserved.put_reg _ 16 _ rfl)
  have ready : ∃ t, Plain w t b ∧ Link.AtPC text domain s (fuel+26) (start+26) t (tagMem w m) := by
    by_cases short : b &&& 4 = 0
    · rw [if_pos (show rv.mask (tagged w m 8) 4 = 0 from short)] at width
      have one := (atTag.then_tail image (by decide) width).weaken 2
      rw [show 2+(fuel+22+2) = fuel+26 by omega] at one
      refine ⟨r, ⟨fixed, rfl, rfl, rfl, rfl, rfl, rfl, lowKind _, ?_⟩, one⟩
      rw [plainWidth, if_pos short]; rfl
    rw [if_neg (show rv.mask (tagged w m 8) 4 ≠ 0 from short)] at width
    have long := atTag.then_tail image (by decide) width
    let n := rv.plus (r 19) 3
    have extended : Fixed w (put r 19 n) :=
      fixed.put (i := 19) (.inr (by decide)) (by decide) n
    refine ⟨_, ⟨extended.keep (Preserved.put_reg _ 17 _ rfl), rfl, rfl, rfl, rfl, rfl, rfl,
      lowKind _, ?_⟩, long.then_tail image (by decide) (code.wide _ _)⟩
    change rv.right n 1 = _
    have := formatBound b
    have size : n = format b+3 := by
      unfold n
      rw [show r 19 = format b from formatEq _]
      exact Nat.mod_eq_of_lt (by omega)
    rw [size, plainWidth, if_neg short]
    exact Nat.shiftRight_eq_div_pow _ _
  obtain ⟨t, regs, more⟩ := ready
  have check := code.check rv t
  rw [regs.len, regs.width] at check
  refine ⟨t, regs, ?_⟩
  apply more.then_segment image (k := 1) (by decide)
  rw [check]
  unfold b
  split <;> exact Link.Reaches.tail _ _ _ _

theorem EntryCode.codedHeader (code : EntryCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel start w m)
    (h : Input domain w) (nonempty : w 12 ≠ 0) (coded : 1 < kind (byte w m)) :
    let t := entropy rv (tagged w m)
    Fixed w t ∧ t 16 = codedWidth (byte w m) ∧ Link.AtPC text domain s (fuel+26)
      (if w 12 < codedWidth (byte w m) then start+502 else start+41) t (tagMem w m) := by
  have atTag := code.classify image hit h nonempty
  rw [if_pos coded] at atTag
  let b := byte w m
  let t := entropy rv (tagged w m)
  have count : t 16 = codedWidth b := by
    change rv.plus (rv.plus (tagged w m 19) (rv.ltU (tagged w m 19) 1)) 2 = _
    rw [show tagged w m 19 = format b from formatEq _]
    have := formatBound b
    change add (add (format b) (sltu (format b) 1)) 2 = _
    unfold add sltu codedWidth
    split <;> split <;> omega
  have fixed : Fixed w t := by
    apply (tagged.fixed w m).keep
    intro i quiet
    have away : i ≠ 16 := by simp [volatile] at quiet; omega
    simp only [t, entropy, put, away, ↓reduceIte]
  refine ⟨fixed, count, ?_⟩
  have step := code.coded rv (tagged w m)
  change runSegment _ _ _ _ _ = (if tagged w m 12 < t 16 then _ else _) at step
  rw [count, show tagged w m 12 = w 12 from rfl] at step
  apply atTag.then_segment image (k := 4) (by decide)
  rw [step]
  unfold b
  split <;> exact Link.Reaches.tail _ _ _ _

theorem EntryCode.truncated (code : EntryCode (loadLinked text 0) start)
    (ret : ReturnCode (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel start w m) (h : Input domain w)
    (link : w 1 = address pc) (nonempty : w 12 ≠ 0)
    (short : w 12 < headerBytes (byte w m)) :
    ∃ u, Preserved w u ∧ u 10 = 0 ∧ Link.AtPC text domain s (fuel+44) pc u (tagMem w m) := by
  unfold headerBytes at short
  split at short
  · rename_i coded
    obtain ⟨fixed, _, jump⟩ := code.codedHeader image hit h nonempty coded
    rw [if_pos short] at jump
    have extra := jump.weaken 1
    rw [show 1+(fuel+26) = fuel+27 by omega] at extra
    exact ret.rejectAt image h.toStack link extra fixed (tagMem.scratch w m)
  obtain ⟨t, regs, jump⟩ := code.plain image hit h nonempty (by omega)
  rw [if_pos short] at jump
  exact ret.rejectAt image h.toStack link jump regs.toFixed (tagMem.scratch w m)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block
