import ZstdResident

/-! Keep only the two live register-save areas and Output.size across
  the block call. The output position may change freely. -/
namespace RegScript.RV64.SailProof.ZstdOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {m a z : RAM}
  {w v t u : Registers} {start decoder reader pc fuel : Nat}

def live (v : Registers) (i : Nat) : Prop :=
  (inner v+152 ≤ i ∧ i < stack v) ∨ (stack v+192 ≤ i ∧ i < v 2) ∨
    (stack v+20 ≤ i ∧ i < stack v+24)

structure ReturnFrame (v w : Registers) (m a : RAM) : Prop where
  fits : ∀ i, w i < 2^64
  bytes : ∀ i, live v i → a i = setup v w m i

theorem ReturnFrame.keep (frame : ReturnFrame v w m a)
    (same : ∀ i, live v i → z i = a i) : ReturnFrame v w m z :=
  ⟨frame.fits, fun i h => (same i h).trans (frame.bytes i h)⟩

theorem ReturnFrame.size (frame : ReturnFrame v w m a) (h : DirectEntry domain v) :
    readLE a 4 (stack v+20) = v 14 := by
  refine Eq.trans (read_same _ _ ?_) (direct.words (m := m) h.toEntry h.small).2.2.1
  intro i lo hi
  exact (frame.bytes i (.inr (.inr ⟨lo, hi⟩))).trans (setup.keep h (.inr (by omega)))

theorem Arguments.fits (args : Arguments v w start) (h : DirectEntry domain v)
    (hit : Link.AtPC text domain s fuel decoder w a) : ∀ i, w i < 2^64 := by
  obtain ⟨_, _, entry, _⟩ := hit
  intro i
  by_cases physical : 0 < i ∧ i < 32
  · obtain ⟨word, eq, _⟩ := entry.gprs ⟨i-1, by omega⟩
    change word.toNat = w (i-1+1) at eq
    rw [Nat.sub_add_cancel physical.1] at eq
    rw [← eq]
    exact word.isLt
  rw [args.fixed i (by simp [volatile]; omega) (by omega) (by simp [slots]; omega)]
  exact h.fits i

theorem DecodeCode.unwind (code : DecodeCode (loadLinked text 0) decoder reader)
    (outer : EntryCode (loadLinked text 0) start decoder) (image : Link.Image text)
    (h : DirectEntry domain v) (link : v 1 = address pc) (args : Arguments v w start)
    (regs : LocalRegs v w t) (frame : ReturnFrame v w m a)
    (hit : Link.AtPC text domain s fuel (decoder+127) t a) :
    ∃ u, Preserved v u ∧ u 10 = t 10 ∧ Link.AtPC text domain s (fuel+23) pc u a := by
  have := h.innerTop
  have := h.top
  have savedInner : ∀ x ∈ decodeSlots, x.2+8 ≤ 256 ∧ Mapped domain 8 (t 2+x.2) ∧
      readLE a 8 (t 2+x.2) = w x.1 := by
    intro x mem
    have := decodeInside x mem
    have := (show ∀ y ∈ decodeSlots, 152 ≤ y.2 by decide) x mem
    rw [regs.sp]
    refine ⟨decodeInside x mem, fun i lo hi => h.localStack i (by omega) (by omega), ?_⟩
    refine Eq.trans (read_same _ _ ?_) (Link.saved_words (size := 256) (base := inner v)
      (m := direct v m) frame.fits decodeInside (by decide) x mem)
    intro i lo hi
    rw [frame.bytes i (.inl ⟨by omega, by omega⟩), setup,
      store_outside _ _ _ _ _ (by omega), store_outside _ _ _ _ _ (by omega)]
  obtain ⟨r, same, result, pop⟩ := code.pop.run image hit
    (by rw [regs.sp, args.sp, h.innerTop]) (frame.fits 2) args.link
    (by decide) (by decide) (by decide) regs.fixed savedInner
  have savedOuter : ∀ i, stack v+192 ≤ i → i < v 2 → a i = saved v m i := by
    intro i lo hi
    rw [frame.bytes i (.inr (.inl ⟨lo, hi⟩)), setup.keep h (.inr (by omega)), direct,
      store_outside _ _ _ _ _ (by omega), store_outside _ _ _ _ _ (by omega),
      cleared, Link.fillBytes, if_neg (by omega)]
  obtain ⟨u, intact, value, back⟩ := outer.finish image h.toEntry link pop
    ((same 2 rfl).trans args.sp)
    (fun i q ne free => (same i q).trans (args.fixed i q ne free)) savedOuter
  exact ⟨u, intact, value.trans result, back⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp
