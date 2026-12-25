import ZstdBlockCode

/-! compressed_block returns through a common epilogue. The compiler
  delays copying a1 to a0 until after the stack has been restored.
  No local scratch byte is assumed to survive the call. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def sp (w : Registers) := w 2-848
def saved (w : Registers) (m : RAM) := applyStores (Spill.saves w (sp w) slots) m

structure Stack (domain : Nat → Prop) (w : Registers) : Prop where
  fits : ∀ i, w i < 2^64
  space : 848 ≤ w 2
  mapped : Mapped domain 848 (sp w)

structure Fixed (w t : Registers) : Prop where
  stack : t 2 = sp w
  kept : ∀ i, volatile i = false → i ≠ 2 → i ∉ slots.map Prod.fst → t i = w i

def Scratch (w : Registers) (m a : RAM) :=
  ∀ i, i < sp w ∨ sp w+744 ≤ i → a i = saved w m i

variable {domain : Nat → Prop} {text : List Nat} {s : Cpu} {w t u : Registers}
  {m a : RAM} {start fuel pc i x n p : Nat}

theorem Stack.top (h : Stack domain w) : sp w+848 = w 2 := Nat.sub_add_cancel h.space

theorem inside : ∀ x ∈ slots, x.2+8 ≤ 848 := by decide

theorem Fixed.put (fixed : Fixed w t) (free : volatile i = true ∨ i ∈ slots.map Prod.fst)
    (ne : i ≠ 2) (x : Nat) : Fixed w (put t i x) := by
  refine ⟨by rw [RV64.put, if_neg (Ne.symm ne), fixed.stack], ?_⟩
  intro j quiet other unspilled
  have away : j ≠ i := by
    rintro rfl
    rcases free with tmp | slot
    · rw [tmp] at quiet; contradiction
    exact unspilled slot
  rw [RV64.put, if_neg away, fixed.kept j quiet other unspilled]

theorem Fixed.keep (fixed : Fixed w t) (same : Preserved t u) : Fixed w u :=
  ⟨(same 2 rfl).trans fixed.stack, fun i quiet ne free =>
    (same i quiet).trans (fixed.kept i quiet ne free)⟩

theorem Scratch.store (scratch : Scratch w m a) (lo : sp w ≤ p) (hi : p+n ≤ sp w+744)
    (x : Nat) : Scratch w m (storeLE a n p x) := by
  intro i away
  rw [store_outside _ _ _ _ _ (by omega), scratch i away]

theorem Scratch.outside (scratch : Scratch w m a) (space : 848 ≤ w 2)
    (i : Nat) (away : i < sp w ∨ w 2 ≤ i) : a i = m i := by
  have : sp w+848 = w 2 := Nat.sub_add_cancel space
  rw [scratch i (by omega)]
  apply Spill.untouched_byte
  intro x mem
  have := inside x mem
  omega

private theorem reload {xs : List (Nat × Nat)} {caller : Registers}
    (words : ∀ x ∈ xs, t 2+x.2 < 2^64 ∧ Mapped domain 8 (t 2+x.2) ∧
      readLE a 8 (t 2+x.2) = caller x.1) (stack : 2 ∉ xs.map Prod.fst) (target : Nat) :
    Link.Reaches domain (Spill.restore rv (t 2) (.tail target) xs t) a
      ⟨target, Spill.reset caller xs t, a⟩ := by
  induction xs generalizing t with
  | nil => exact Link.Reaches.tail _ _ _ _
  | cons x xs ih =>
    obtain ⟨fits, mapped, value⟩ := words x List.mem_cons_self
    simp only [List.map_cons, List.mem_cons, not_or] at stack
    rw [Spill.restore, show rv.plus (t 2) x.2 = t 2+x.2 from Nat.mod_eq_of_lt fits]
    refine Link.Reaches.load mapped value ?_
    have rest := ih (t := put t x.1 (caller x.1)) (by
      rw [show put t x.1 (caller x.1) 2 = t 2 from if_neg stack.1]
      exact fun y mem => words y (List.mem_cons_of_mem _ mem)) stack.2
    rw [show put t x.1 (caller x.1) 2 = t 2 from if_neg stack.1] at rest
    exact rest

theorem ReturnCode.finish (code : ReturnCode (loadLinked text 0) start)
    (image : Link.Image text) (h : Stack domain w) (link : w 1 = address pc)
    (hit : Link.AtPC text domain s fuel (start+503) t a) (fixed : Fixed w t)
    (value : t 11 < 2^64)
    (savedWords : ∀ i, sp w+744 ≤ i → i < w 2 → a i = saved w m i) :
    ∃ u, Preserved w u ∧ u 10 = t 11 ∧ Link.AtPC text domain s (fuel+16) pc u a := by
  have := h.fits 2
  have := h.top
  let r := Spill.reset w slots t
  have pop : Link.AtPC text domain s (fuel+13) (start+516) r a := by
    apply hit.then_segment image (k := 13) (by decide)
    rw [code.pop]
    apply reload (caller := w) _ (by decide)
    intro x mem
    have := inside x mem
    have := (show ∀ y ∈ slots, 744 ≤ y.2 by decide) x mem
    rw [fixed.stack]
    refine ⟨by omega, fun i lo hi => h.mapped i (by omega) (by omega), ?_⟩
    exact (read_same _ _ (fun i lo hi => savedWords i (by omega) (by omega))).trans
      (Link.saved_words (size := 848) h.fits inside (by decide) x mem)
  have spBack : r 2 = sp w := by
    have : r 2 = t 2 := rfl
    exact this.trans fixed.stack
  have dest : r 1 = address pc := (Spill.reset_eq (.inr (by decide))).trans link
  have fits : address pc < 2^64 := link ▸ h.fits 1
  refine ⟨put (put r 2 (w 2)) 10 (t 11), ?_, rfl, ?_⟩
  · intro i quiet
    rw [RV64.put, if_neg (by simp [volatile] at quiet; omega)]
    by_cases other : i = 2
    · subst i; rfl
    rw [RV64.put, if_neg other]
    apply Spill.reset_eq
    by_cases slot : i ∈ slots.map Prod.fst
    · exact .inr slot
    exact .inl (fixed.kept i quiet other slot)
  apply pop.then_segment image (k := 3) (by decide)
  rw [code.ret, dest, target_aligned fits (by unfold address origin; omega),
    spBack, show rv.plus (sp w) 848 = w 2 from (Nat.mod_eq_of_lt (by omega)).trans h.top,
    show r 11 = t 11 from rfl, show rv.plus (t 11) 0 = t 11 from Nat.mod_eq_of_lt value,
    dispatch_zero]
  exact Link.Reaches.tail _ _ _ _

theorem ReturnCode.rejectAt (code : ReturnCode (loadLinked text 0) start)
    (image : Link.Image text) (h : Stack domain w) (link : w 1 = address pc)
    (hit : Link.AtPC text domain s fuel (start+502) t a) (fixed : Fixed w t)
    (scratch : Scratch w m a) :
    ∃ u, Preserved w u ∧ u 10 = 0 ∧ Link.AtPC text domain s (fuel+17) pc u a := by
  have pop := hit.then_tail image (by decide) (code.reject _ _)
  exact code.finish image h link pop (fixed.keep (Preserved.put_reg _ 11 _ rfl))
    (show 0 < 2^64 by decide) (fun i lo _ => scratch i (.inr lo))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block
