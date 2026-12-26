import ZstdReturn

/-! The decoder can reject before it has set up the prefix reader. Only
    the stack and saved registers are needed to return in this case. -/
namespace RegScript.RV64.SailProof.ZstdOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {m : RAM}
  {w v t : Registers} {start decoder reader pc fuel k : Nat}

private theorem setupAbove (room : 256 ≤ stack v) {i : Nat} (hi : stack v ≤ i) :
    setup v w m i = direct v m i := by
  have top : inner v+256 = stack v := Nat.sub_add_cancel room
  rw [setup, store_outside _ _ _ _ _ (by omega), store_outside _ _ _ _ _ (by omega)]
  apply Spill.untouched_byte
  intro x mem
  have := decodeInside x mem
  omega

private theorem earlyReturn (code : DecodeCode (loadLinked text 0) decoder reader)
    (outer : EntryCode (loadLinked text 0) start decoder) (image : Link.Image text)
    (h : Entry domain v) (room : 256 ≤ stack v) (localStack : Mapped domain 256 (inner v))
    (link : v 1 = address pc) (args : Arguments v w start)
    (entry : Link.AtPC text domain s fuel decoder w (direct v m))
    (hit : Link.AtPC text domain s k (decoder+127) t (setup v w m))
    (zero : t 10 = 0) (sp : t 2 = inner v)
    (fixed : ∀ i, volatile i = false → i ≠ 2 → i ∉ decodeSlots.map Prod.fst → t i = w i) :
    ∃ n u, Preserved v u ∧ u 10 = 0 ∧ Link.AtPC text domain s n pc u (setup v w m) := by
  have top : inner v+256 = stack v := Nat.sub_add_cancel room
  have fits : ∀ i, w i < 2^64 := by
    obtain ⟨_, _, ready, _⟩ := entry
    intro i
    by_cases physical : 0 < i ∧ i < 32
    · obtain ⟨word, eq, _⟩ := ready.gprs ⟨i-1, by omega⟩
      change word.toNat = w (i-1+1) at eq
      rw [Nat.sub_add_cancel physical.1] at eq
      rw [← eq]
      exact word.isLt
    rw [args.fixed i (by simp [volatile]; omega) (by omega) (by simp [slots]; omega)]
    exact h.fits i
  have savedInner : ∀ x ∈ decodeSlots, x.2+8 ≤ 256 ∧ Mapped domain 8 (t 2+x.2) ∧
      readLE (setup v w m) 8 (t 2+x.2) = w x.1 := by
    intro x mem
    have := decodeInside x mem
    have := (show ∀ y ∈ decodeSlots, 152 ≤ y.2 by decide) x mem
    rw [sp]
    refine ⟨decodeInside x mem, fun i lo hi => localStack i (by omega) (by omega), ?_⟩
    refine Eq.trans (read_same _ _ ?_) (Link.saved_words (size := 256) (base := inner v)
      (m := direct v m) fits decodeInside (by decide) x mem)
    intro i lo hi
    rw [setup, store_outside _ _ _ _ _ (by omega), store_outside _ _ _ _ _ (by omega)]
  obtain ⟨r, same, result, pop⟩ := code.pop.run image hit
    (by rw [sp, args.sp, top]) (fits 2) args.link
    (by decide) (by decide) (by decide) fixed savedInner
  have savedOuter : ∀ i, stack v+192 ≤ i → i < v 2 → setup v w m i = saved v m i := by
    intro i lo hi
    rw [setupAbove room (by omega), direct, store_outside _ _ _ _ _ (by omega),
      store_outside _ _ _ _ _ (by omega), cleared, Link.fillBytes, if_neg (by omega)]
  obtain ⟨u, intact, value, back⟩ := outer.finish image h link pop
    ((same 2 rfl).trans args.sp)
    (fun i q ne free => (same i q).trans (args.fixed i q ne free)) savedOuter
  exact ⟨_, u, intact, value.trans (result.trans zero), back⟩

theorem DecodeCode.earlyReject (code : DecodeCode (loadLinked text 0) decoder reader)
    (outer : EntryCode (loadLinked text 0) start decoder) (image : Link.Image text)
    (h : Entry domain v) (room : 256 ≤ stack v) (localStack : Mapped domain 256 (inner v))
    (link : v 1 = address pc) (args : Arguments v w start)
    (hit : Link.AtPC text domain s fuel decoder w (direct v m))
    (small : v 14 ≤ 131072) (bad : v 10 = 0 ∨ v 13 = 0 ∨ v 14 = 0) :
    ∃ n u, Preserved v u ∧ u 10 = 0 ∧ Link.AtPC text domain s n pc u (setup v w m) := by
  have := h.top
  have top : inner v+256 = stack v := Nat.sub_add_cancel room
  have := h.fits 2
  have move : rv.plus (stack v) (2^64-256) = inner v := by
    change (stack v+(2^64-256)) % 2^64 = _
    omega
  have enter : Link.AtPC text domain s (fuel+17)
      (if v 10 = 0 then decoder+127 else decoder+17) (put w 2 (inner v)) (setup v w m) := by
    apply hit.then_segment image (k := 17) (by decide)
    rw [code.enter, args.sp, move, args.body, args.len, args.work]
    dsimp only
    rw [show rv.plus (inner v) 136 = inner v+136 from Nat.mod_eq_of_lt (by omega),
      show rv.plus (inner v) 144 = inner v+144 from Nat.mod_eq_of_lt (by omega)]
    apply Link.Reaches.save (size := 256) (by omega) decodeInside
    apply Link.Reaches.store rfl
    apply Link.Reaches.store rfl
    split <;> exact Link.Reaches.tail _ _ _ _
  by_cases work : v 10 = 0
  · rw [if_pos work] at enter
    apply earlyReturn code outer image h room localStack link args hit enter
      (args.work.trans work) rfl
    intro i _ ne _
    simp only [put, ne, ↓reduceIte]
  rw [if_neg work] at enter
  obtain ⟨base, _, size, _⟩ := direct.words (m := m) h small
  let a := put (put (put w 2 (inner v)) 8 (stack v+8)) 11 (v 13)
  have output : Link.AtPC text domain s (fuel+20)
      (if v 13 = 0 then decoder+126 else decoder+20) a (setup v w m) := by
    apply enter.then_segment image (k := 3) (by decide)
    rw [code.output, show put w 2 (inner v) 13 = stack v+8 from args.out,
      show rv.plus (stack v+8) 0 = stack v+8 from Nat.mod_eq_of_lt (by omega)]
    have load : readLE (setup v w m) 8 (stack v+8) = v 13 :=
      (read_same _ _ (fun _ lo hi => setupAbove room (by omega))).trans base
    refine Link.Reaches.load (fun i lo hi => h.mapped i (by omega) (by omega)) load ?_
    dsimp only
    split <;> exact Link.Reaches.tail _ _ _ _
  by_cases null : v 13 = 0
  · rw [if_pos null] at output
    have reject := output.then_tail image (by decide) (code.reject _ _)
    apply earlyReturn code outer image h room localStack link args hit reject rfl rfl
    intro i q ne free
    have other : i ≠ 8 ∧ i ≠ 10 ∧ i ≠ 11 := by
      simp [decodeSlots] at free; simp [volatile] at q; omega
    simp only [a, put, other, ne, ↓reduceIte]
  rw [if_neg null] at output
  have empty := (bad.resolve_left work).resolve_left null
  have width : Link.AtPC text domain s (fuel+22) (decoder+126) (put a 11 (v 14))
      (setup v w m) := by
    apply output.then_segment image (k := 2) (by decide)
    rw [code.size, show a 8 = stack v+8 from rfl,
      show rv.plus (stack v+8) 12 = stack v+20 from Nat.mod_eq_of_lt (by omega)]
    have load : readLE (setup v w m) 4 (stack v+20) = v 14 :=
      (read_same _ _ (fun _ lo hi => setupAbove room (by omega))).trans size
    refine Link.Reaches.load (fun i lo hi => h.mapped i (by omega) (by omega)) load ?_
    dsimp only
    rw [show rv.signed 32 (v 14) = v 14 from if_pos (by omega), if_pos empty]
    exact Link.Reaches.tail _ _ _ _
  have reject := width.then_tail image (by decide) (code.reject _ _)
  apply earlyReturn code outer image h room localStack link args hit reject rfl rfl
  intro i q ne free
  have other : i ≠ 8 ∧ i ≠ 10 ∧ i ≠ 11 := by
    simp [decodeSlots] at free; simp [volatile] at q; omega
  simp only [a, put, other, ne, ↓reduceIte]

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp
