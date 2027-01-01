import ExecPolicyTruth

/-! Return a Boolean from VERIFY. Failed lookup takes
  the error exit, while the truth result takes the kind-19 branch. -/
namespace RegScript.RV64.SailProof.PolicyOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

variable {domain : Nat → Prop} {v w t u : Registers} {s : Cpu} {m a : RAM}
  {text bytes : List Nat} {pc policy fuel source operand addr p len : Nat}
  {sel : UInt8} {bs : List UInt8}

theorem Frame.answer {ok : Bool} (frame : Frame domain v w pc m)
    (layout : Layout (loadLinked text 0) policy) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (policy+886) w m) (bit : w 10 = ok.toNat) :
    Answer text domain s v pc m ok := by
  obtain ⟨t, held, result, out⟩ := frame.finish layout image hit
  exact ⟨_, t, held, result.trans bit, out⟩

theorem Frame.abort (frame : Frame domain v w pc m)
    (layout : Layout (loadLinked text 0) policy) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (policy+885) w m) :
    Answer text domain s v pc m false :=
  (frame.put 10 _ (by decide)).answer layout image
    (hit.then_tail image (by decide) (layout.fail rv w)) rfl

theorem VerifyCode.result {ok : Bool}
    (code : VerifyCode (loadLinked text 0) policy operand)
    (layout : Layout (loadLinked text 0) policy) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (policy+613) w m)
    (frame : Frame domain v w pc m) (kind : w 18 = 19) (bit : w 10 = ok.toNat) :
    Answer text domain s v pc m ok := by
  have step := code.verify rv w
  dsimp only at step
  rw [if_pos (show w 18 = put w 11 (rv.plus 0 19) 11 from kind)] at step
  exact (frame.put 11 _ (by decide)).answer layout image
    (hit.then_tail image (by decide) step) bit

theorem Active.keep (h : Active domain v w pc m) (regs : Preserved w t)
    (same : ∀ k, base v+592 ≤ k → k < v 2 → a k = m k) : Active domain v t pc a :=
  ⟨h.toFrame.keep regs same, (regs 8 rfl).trans h.machine, (regs 9 rfl).trans h.dest,
    (regs 18 rfl).trans h.kind, (regs 19 rfl).trans h.reader⟩

/-- The shared NOT and VERIFY scan has produced a Boolean.
    The kind and destination are still live for the next branch. -/
def Tested (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v : Registers)
    (pc policy : Nat) (m : RAM) (ok : Bool) :=
  ∃ fuel t, Active domain v t pc m ∧ t 10 = ok.toNat ∧
    Link.AtPC text domain s fuel (policy+613) t m

theorem Active.temp {d x : Nat} (h : Active domain v w pc m) (ok : volatile d = true) :
    Active domain v (put w d x) pc m :=
  h.keep (.put_reg _ _ _ ok) (fun _ _ _ => rfl)

theorem VerifyCode.test (code : VerifyCode (loadLinked text 0) policy operand)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (policy+152) w m)
    (frame : Active domain v w pc m)
    (ptr : readLE m 8 (base v+16) = p) (size : readLE m 8 (base v+24) = bs.length)
    (value : SourceOp.Borrow domain m p bs) :
    Tested text domain s v pc policy m (ReleaseWords.truth bs) := by
  have := frame.stack.top
  have := frame.stack.fits 2
  let t := put w 12 bs.length
  have length : Link.AtPC text domain s (fuel+2)
      (if bs.length = 0 then policy+559 else policy+154) t m := by
    apply hit.then_segment image (by decide)
    rw [code.size, frame.sp,
      show rv.plus (base v) 24 = base v+24 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i lo hi => frame.stack.mapped i (by omega) (by omega)) size ?_
    split <;> exact Link.Reaches.tail _ _ _ _
  have current : Active domain v t pc m := frame.temp rfl
  cases bs with
  | nil =>
    simp only [List.length_nil, ↓reduceIte] at length
    exact ⟨_, _, current.temp rfl, rfl, length.then_tail image (by decide) (code.empty rv t)⟩
  | cons b bs =>
    rw [if_neg (by simp)] at length
    have room := value.room
    rw [List.length_cons] at room
    let u := put (put t 10 p) 11 b.toNat
    have first : Link.AtPC text domain s (fuel+2+3)
        (if b.toNat = 0 then policy+607 else policy+157) u m := by
      apply length.then_segment image (by decide)
      rw [code.first, current.sp,
        show rv.plus (base v) 16 = base v+16 from Nat.mod_eq_of_lt (by omega)]
      refine Link.Reaches.load (fun i lo hi => frame.stack.mapped i (by omega) (by omega)) ptr ?_
      dsimp only
      rw [show rv.plus p 0 = p from Nat.mod_eq_of_lt (by omega)]
      refine Link.Reaches.load (fun k lo hi => value.mapped k lo (by rw [List.length_cons]; omega))
        (value.bytes 0 b rfl) ?_
      split <;> exact Link.Reaches.tail _ _ _ _
    have live : Active domain v u pc m := (current.temp rfl).temp rfl
    split at first
    · rename_i zero
      let r := put u 12 (rv.plus p (b::bs).length)
      have start : Link.AtPC text domain s (fuel+2+3+1) (policy+608) r m :=
        first.then_tail image (by decide) (code.init rv u)
      obtain ⟨n,t',held,_,bit,back⟩ := code.loop.run (.inl ⟨rfl,rfl,rfl⟩) image start value rfl
        (show rv.plus p (b::bs).length = _ from Nat.mod_eq_of_lt value.room)
      have frame' : Active domain v r pc m := live.temp rfl
      have same := frame'.keep held (a := m) (fun _ _ _ => rfl)
      refine ⟨_,_,same.temp rfl,?_,back.then_tail image (by decide) (code.bit rv t')⟩
      change rv.ltU 0 (t' 11) = _
      rw [show r 11 = 0 from zero] at bit
      by_cases h : t' 11 = 0
      · rw [ReleaseWords.truth, ((bit.mp h).2),h]; rfl
      have no : (b::bs).all (· == 0) = false := Bool.eq_false_iff.mpr (fun all => h (bit.mpr ⟨rfl,all⟩))
      rw [ReleaseWords.truth,no]
      exact if_pos (Nat.pos_of_ne_zero h)
    · rename_i ne
      have nz : b ≠ 0 := fun eq => ne (by rw [eq];rfl)
      refine ⟨_,_,live.temp rfl,?_,first.then_tail image (by decide) (code.yes rv u)⟩
      simp [ReleaseWords.truth,beq_eq_false_iff_ne.mpr nz]
      rfl

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp
