import InputReturn

/-! Combine the workspace and deque verdicts. Only a successful run
  with a nonnull output reaches the receipt copy. -/
namespace RegScript.RV64.SailProof.Input

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {m a : RAM}
  {w u caller : Registers} {pc base start fuel out : Nat} {ok : Bool}
variable {valid finished : Bool}

theorem Fixed.write (fixed : Fixed base caller w) (i x : Nat) (temp : volatile i = true) :
    Fixed base caller (put w i x) := by
  refine ⟨?_, ?_⟩
  · have ne : 2 ≠ i := by intro eq; subst i; contradiction
    rw [put, if_neg ne, fixed.sp]
  intro j quiet ne free
  have other : j ≠ i := by intro eq; subst i; simp [quiet] at temp
  rw [put, if_neg other]
  exact fixed.held j quiet ne free

structure DecisionCode (code : List Insn) (start : Nat) : Prop where
  test : ∀ op w, runSegment code op 2 (start+289) w =
    .read 8 (op.plus (w 2) 16) fun ptr =>
      .tail (address (start+291)) (put (put w 17 (op.mask (w 10) (w 8))) 10 ptr)
  output : ∀ op w, runSegment code op 1 (start+291) w =
    if w 10 = 0 then .tail (address (start+262)) w else .tail (address (start+292)) w
  success : ∀ op w, runSegment code op 1 (start+292) w =
    if w 17 = 0 then .tail (address (start+262)) w else .tail (address (start+293)) w

theorem DecisionCode.run (code : DecisionCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+289) w m)
    (stack : Stack domain base caller pc m) (fixed : Fixed base caller w)
    (work : w 10 = finished.toNat) (deque : w 8 = valid.toNat)
    (dest : readLE m 8 (base+16) = out) :
    let ok := finished && valid
    ∃ t, Fixed base caller t ∧ t 17 = ok.toNat ∧
      if out = 0 ∨ ok = false then Link.AtPC text domain s (fuel+4) (start+262) t m
      else Link.AtPC text domain s (fuel+4) (start+293) t m := by
  let ok := finished && valid
  let t := put (put w 17 ok.toNat) 10 out
  have mask : rv.mask (w 10) (w 8) = ok.toNat := by
    rw [work, deque]
    cases finished <;> cases valid <;> rfl
  have first : Link.AtPC text domain s (fuel+2) (start+291) t m := by
    apply hit.then_segment image (by decide)
    have := stack.room
    have := stack.top
    rw [code.test, mask, fixed.sp, show rv.plus base 16 = base+16 from Nat.mod_eq_of_lt (by omega)]
    exact Link.Reaches.load (fun k lo hi => stack.mapped k (by omega) (by omega)) dest
      (Link.Reaches.tail _ _ _ _)
  refine ⟨t, (fixed.write 17 _ (by decide)).write 10 _ (by decide), rfl, ?_⟩
  have ptr := code.output rv t
  rw [show t 10 = out from rfl] at ptr
  by_cases null : out = 0
  · rw [if_pos null] at ptr
    rw [if_pos (.inl null)]
    have step := (first.then_tail image (by decide) ptr).weaken 1
    rwa [show 1+(fuel+2+1) = fuel+4 by omega] at step
  rw [if_neg null] at ptr
  have next := first.then_tail image (by decide) ptr
  have branch := code.success rv t
  rw [show t 17 = ok.toNat from rfl] at branch
  by_cases fail : ok = false
  · rw [if_pos (by rw [fail]; rfl)] at branch
    rw [if_pos (.inr fail)]
    exact next.then_tail image (by decide) branch
  have one : ok = true := by cases h : ok; exact (fail h).elim; rfl
  rw [if_neg (by rw [one]; decide)] at branch
  rw [if_neg (not_or.mpr ⟨null,fail⟩)]
  exact next.then_tail image (by decide) branch

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Input
