import ZstdFseValueState

/-! From the filled frequency field to the store in read_fse. Only
    the byte-refill path inspects memory. A failed refill enters the
    zero-result return without touching the caller's cursor. -/
namespace RegScript.RV64.SailProof.ZstdOp.Fse

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

structure ValueRejected (w t : Registers) : Prop where
  zero : t 11 = 0
  size : t 9 = w 9
  kept : ValueKept w t

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {m : RAM}
  {w t : Registers} {fuel start : Nat}

private theorem ValueCode.consume (code : ValueCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+144) t m)
    (h : ValueInput w) (p : ValuePrepared w m t) (need : NeedsExtra w) :
    ∃ n u, n ≤ 8 ∧ ValueReady w m u ∧ Link.AtPC text domain s (fuel+n) (start+152) u m := by
  have result := p.extra h need
  have step := code.extra rv t
  dsimp only at step result
  by_cases zero : bitRegs rv t 11 = 0
  · rw [if_pos zero] at result step
    exact ⟨4,_, by decide,result,hit.then_tail image (by decide) step⟩
  · rw [if_neg zero] at result step
    have mid := hit.then_tail image (by decide) step
    exact ⟨8,_, by decide,result,mid.then_tail image (by decide) (code.adjust rv _)⟩

private theorem ValueCode.load (code : ValueCode (loadLinked text 0) start)
    (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+139) (put t 11 0) m)
    (a : Extracted w t) (h : ValueInput w) (mapped : Mapped domain 1 (w 24)) :
    Link.AtPC text domain s (fuel+5) (start+144)
      (fetchRegs rv (put t 11 0) (m (w 24)).toNat) m := by
  apply hit.then_segment image (k := 5) (by decide)
  have pos : rv.plus (put t 11 0 24) 0 = w 24 := by
    change add (t 24) 0 = _
    rw [a.ptr,add,Nat.add_zero,Nat.mod_eq_of_lt h.ptr]
  rw [code.fetch,pos]
  exact Link.Reaches.load mapped (show readLE m 1 (w 24) = (m (w 24)).toNat by simp [readLE])
    (Link.Reaches.tail _ _ _ _)

private theorem Extracted.rejected (a : Extracted w t) : ValueRejected w (put t 11 0) := by
  refine ⟨rfl,a.kept 9 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide),?_⟩
  intro i b c d e f g j
  rw [put,if_neg c]
  exact a.retained i b c d e f g j

private theorem ValueCode.fresh {a : Registers} (code : ValueCode (loadLinked text 0) start) (image : Link.Image text)
    (input : Link.AtPC text domain s fuel (start+136) a m) (parsed : Extracted w a)
    (h : ValueInput w) (need : NeedsExtra w) (none : pendingBits w = 0)
    (mapped : NeedsByte w → w 9 ≠ 0 → w 24 ≠ 0 → Mapped domain 1 (w 24)) :
    ∃ n t, n ≤ 16 ∧
      (if ValueShort w then ValueRejected w t else ValueReady w m t) ∧
      Link.AtPC text domain s (fuel+n) (if ValueShort w then start+21 else start+152) t m := by
  have load : NeedsByte w := ⟨need,none⟩
  have length := code.length rv a
  dsimp only at length
  have size : a 9 = w 9 := parsed.kept _ (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  rw [size] at length
  by_cases zero : w 9 = 0
  · have short : ValueShort w := ⟨load,.inl zero⟩
    rw [if_pos zero] at length
    refine ⟨2,put a 11 0,by decide,?_,?_⟩
    · rw [if_pos short]; exact parsed.rejected
    · rw [if_pos short]; exact input.then_tail image (by decide) length
  rw [if_neg zero] at length
  have count : Link.AtPC text domain s (fuel+2) (start+138) (put a 11 0) m :=
    input.then_tail image (by decide) length
  have pointer := code.pointer rv (put a 11 0)
  rw [show put a 11 0 24 = w 24 from parsed.ptr] at pointer
  by_cases null : w 24 = 0
  · have short : ValueShort w := ⟨load,.inr null⟩
    rw [if_pos null] at pointer
    refine ⟨3,put a 11 0,by decide,?_,?_⟩
    · rw [if_pos short]; exact parsed.rejected
    · rw [if_pos short]; exact count.then_tail image (by decide) pointer
  rw [if_neg null] at pointer
  have valid := count.then_tail image (by decide) pointer
  have fetched := code.load image valid parsed h (mapped load zero null)
  obtain ⟨n,u,limit,result,done⟩ :=
    code.consume image fetched h (parsed.loaded h m load zero) need
  have ok : ¬ValueShort w := fun q => q.2.elim zero null
  refine ⟨8+n,u,by omega,?_,?_⟩
  · rw [if_neg ok]; exact result
  · rw [if_neg ok,← Nat.add_assoc]; exact done

private theorem ValueCode.branch {a : Registers} (code : ValueCode (loadLinked text 0) start) (image : Link.Image text)
    (first : Link.AtPC text domain s fuel (start+130) a m)
    (parsed : Extracted w a) (h : ValueInput w)
    (mapped : NeedsByte w → w 9 ≠ 0 → w 24 ≠ 0 → Mapped domain 1 (w 24)) :
    ∃ n t, n ≤ 18 ∧
      (if ValueShort w then ValueRejected w t else ValueReady w m t) ∧
      Link.AtPC text domain s (fuel+n) (if ValueShort w then start+21 else start+152) t m := by
  have test := code.threshold rv a
  rw [parsed.threshold,parsed.low] at test
  by_cases need : ¬NeedsExtra w
  · rw [if_neg need] at test
    have next := first.then_tail image (by decide) test
    have no : ¬NeedsByte w := fun q => need q.1
    have ok : ¬ValueShort w := fun q => no q.1
    refine ⟨3,put a 21 (rv.plus (a 24) 0),by decide,?_,?_⟩
    · rw [if_neg ok]
      exact (parsed.cached m no).short need
    · rw [if_neg ok]
      exact next.then_tail image (by decide) (code.short rv a)
  replace need := Classical.byContradiction need
  rw [if_pos need] at test
  have check := first.then_tail image (by decide) test
  have empty := code.empty rv a
  rw [parsed.count] at empty
  by_cases none : pendingBits w = 0
  · rw [if_pos none] at empty
    have input := check.then_tail image (by decide) empty
    obtain ⟨n,u,limit,result,done⟩ := code.fresh image input parsed h need none mapped
    refine ⟨2+n,u,by omega,result,?_⟩
    rw [← Nat.add_assoc]
    exact done
  · rw [if_neg none] at empty
    have available := check.then_tail image (by decide) empty
    have cached := available.then_tail image (by decide) (code.cached rv a)
    have no : ¬NeedsByte w := fun q => none q.2
    have ok : ¬ValueShort w := fun q => no q.1
    obtain ⟨n,u,limit,result,done⟩ := code.consume image cached h (parsed.cached m no) need
    refine ⟨4+n,u,by omega,?_,?_⟩
    · rw [if_neg ok]; exact result
    · rw [if_neg ok,← Nat.add_assoc]; exact done

/-- The domain assumption applies only to the single byte read at +139.
    A short or null input skips that load and reaches the failure epilogue. -/
theorem ValueCode.run (code : ValueCode (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+122) w m) (h : ValueInput w)
    (mapped : NeedsByte w → w 9 ≠ 0 → w 24 ≠ 0 → Mapped domain 1 (w 24)) :
    ∃ n t, n ≤ 26 ∧
      (if ValueShort w then ValueRejected w t else ValueReady w m t) ∧
      Link.AtPC text domain s (fuel+n) (if ValueShort w then start+21 else start+152) t m := by
  have first := hit.then_tail image (by decide) (code.extract rv w)
  obtain ⟨n,u,limit,result,done⟩ := code.branch image first (extractRegs.result h) h mapped
  refine ⟨8+n,u,by omega,result,?_⟩
  rw [← Nat.add_assoc]
  exact done

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Fse
