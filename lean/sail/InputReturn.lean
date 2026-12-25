import Link.Epilogue

/-! The common verify_input return restores the caller and moves the
  verdict from a7 to a0 after popping the 496-byte stack frame. -/
namespace RegScript.RV64.SailProof.Input

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {m a : RAM}
  {w u caller : Registers} {pc base start fuel out : Nat} {ok : Bool}

def slots : List (Nat × Nat) := [(1,488),(8,480),(9,472),(18,464),(19,456),(20,448),(21,440)]

def ReturnCode (code : List Insn) (start : Nat) :=
  ∀ op w, runSegment code op 10 (start+262) w =
    Spill.restore op (w 2) (fun t =>
      dispatch code.length (jalrTarget (t 1) 0)
        (put (put t 2 (op.plus (t 2) 496)) 10 (op.plus (t 17) 0))
        (runSegment code op 0)) slots w

structure Stack (domain : Nat → Prop) (base : Nat) (caller : Registers)
    (pc : Nat) (m : RAM) : Prop where
  top : base+496 = caller 2
  room : caller 2 < 2^64
  link : caller 1 = address pc
  mapped : Mapped domain 496 base
  saved : ∀ x ∈ slots, readLE m 8 (base+x.2) = caller x.1

structure Fixed (base : Nat) (caller w : Registers) : Prop where
  sp : w 2 = base
  held : ∀ i, volatile i = false → i ≠ 2 → i ∉ slots.map Prod.fst → w i = caller i

theorem Stack.keep (stack : Stack domain base caller pc m)
    (same : ∀ k, base+440 ≤ k → k < base+496 → a k = m k) : Stack domain base caller pc a := by
  refine {stack with saved := ?_}
  intro x mem
  have bounds : ∀ y ∈ slots, 440 ≤ y.2 ∧ y.2+8 ≤ 496 := by decide
  have := bounds x mem
  exact (read_same _ _ (fun k lo hi => same k (by omega) (by omega))).trans (stack.saved x mem)

theorem ReturnCode.run (code : ReturnCode (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+262) w m)
    (stack : Stack domain base caller pc m) (fixed : Fixed base caller w) (bit : w 17 = ok.toNat) :
    ∃ t, Preserved caller t ∧ t 10 = ok.toNat ∧ Link.AtPC text domain s (fuel+10) pc t m := by
  let t := Spill.reset caller slots w
  have top := stack.top
  have room := stack.room
  have target : address pc < 2^64 := by
    rw [← stack.link]
    have link : readLE m 8 (base+488) = caller 1 := stack.saved (1,488) (by decide)
    rw [← link]
    exact read_fits m 8 _
  have ret : t 1 = address pc := (Spill.reset_eq (.inr (by decide))).trans stack.link
  have sp : rv.plus (t 2) 496 = caller 2 := by
    change rv.plus (w 2) 496 = _
    rw [fixed.sp]
    exact (Nat.mod_eq_of_lt (by omega)).trans top
  have result : rv.plus (t 17) 0 = ok.toNat := by
    change rv.plus (w 17) 0 = _
    rw [bit]
    cases ok <;> rfl
  refine ⟨put (put t 2 (caller 2)) 10 ok.toNat, ?_, rfl, ?_⟩
  · intro i quiet
    have ne : i ≠ 10 := by intro eq; subst i; contradiction
    rw [put, if_neg ne]
    by_cases stack : i = 2
    · subst i; rfl
    rw [put, if_neg stack]
    apply Spill.reset_eq
    by_cases mem : i ∈ slots.map Prod.fst
    · exact .inr mem
    exact .inl (fixed.held i quiet stack mem)
  apply hit.then_segment image (by decide)
  rw [code rv w, fixed.sp]
  have addr (n : Nat) (small : n ≤ 488) : rv.plus base n = base+n :=
    Nat.mod_eq_of_lt (by omega)
  have field (n : Nat) (small : n ≤ 488) : Mapped domain 8 (base+n) :=
    fun k lo hi => stack.mapped k (by omega) (by omega)
  unfold slots
  rw [Spill.restore, addr 488 (by decide)]
  refine Link.Reaches.load (field 488 (by decide)) (stack.saved (1,488) (by decide)) ?_
  rw [Spill.restore, addr 480 (by decide)]
  refine Link.Reaches.load (field 480 (by decide)) (stack.saved (8,480) (by decide)) ?_
  rw [Spill.restore, addr 472 (by decide)]
  refine Link.Reaches.load (field 472 (by decide)) (stack.saved (9,472) (by decide)) ?_
  rw [Spill.restore, addr 464 (by decide)]
  refine Link.Reaches.load (field 464 (by decide)) (stack.saved (18,464) (by decide)) ?_
  rw [Spill.restore, addr 456 (by decide)]
  refine Link.Reaches.load (field 456 (by decide)) (stack.saved (19,456) (by decide)) ?_
  rw [Spill.restore, addr 448 (by decide)]
  refine Link.Reaches.load (field 448 (by decide)) (stack.saved (20,448) (by decide)) ?_
  rw [Spill.restore, addr 440 (by decide)]
  refine Link.Reaches.load (field 440 (by decide)) (stack.saved (21,440) (by decide)) ?_
  rw [Spill.restore]
  change Link.Reaches domain (dispatch _ (jalrTarget (t 1) 0)
    (put (put t 2 (rv.plus (t 2) 496)) 10 (rv.plus (t 17) 0)) _) m _
  rw [ret, target_aligned target (by unfold address origin; omega), sp, result, dispatch_zero]
  exact Link.Reaches.tail _ _ _ _

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Input
