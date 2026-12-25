import ExecPolicyPairFetch

/-! Reject the first mismatched descriptor before entering the
  cost calculation. Every branch leaves the receipt unchanged. -/
namespace RegScript.RV64.SailProof.PolicyOp.Schnorr

noncomputable section

set_option maxRecDepth 1024
set_option maxHeartbeats 250000

open Verifier Pair CSource.Charge

structure LengthCode (code : List Insn) (policy : Nat) : Prop where
  key : ∀ op w, runSegment code op 3 (policy+552) w =
    .read 4 (op.plus (w 8) 332) fun width =>
    .read 8 (op.plus (w 2) 24) fun len =>
      let t := put (put w 13 width) 10 len
      if len ≠ width then .tail (address (policy+987)) t else .tail (address (policy+555)) t
  signature : ∀ op w, runSegment code op 4 (policy+555) w =
    .read 8 (op.plus (w 2) 568) fun len =>
      let size := op.left (w 13) 1
      let t := put (put (put w 15 len) 11 size) 10 (op.plus 0 0)
      if len ≠ size then .tail (address (policy+988)) t else .tail (address (policy+559)) t
  message : ∀ w, runSegment code rv 3 (policy+559) w =
    .read 8 (rv.plus (w 2) 552) fun len =>
      let t := put (put w 12 len) 14 32
      if len ≠ 32 then .tail (address (policy+988)) t else .tail (address (policy+562)) t

variable {domain : Nat → Prop} {s : Cpu} {v w : Registers} {m : RAM}
  {text : List Nat} {pc policy fuel i j d width : Nat} {work : Work} {pk sig msg : Bytes}

theorem LengthCode.run (code : LengthCode (loadLinked text 0) policy)
    (layout : Layout (loadLinked text 0) policy) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (policy+552) w m) (active : Active domain v w pc m)
    (state : VerifyMachine domain v m work)
    (key : Span domain v m 16 i pk) (signature : Span domain v m 560 j sig)
    (message : Span domain v m 544 d msg)
    (curve : readLE m 4 (v 10+332) = width) (small : width ≤ 66) :
    if pk.length ≠ width ∨ sig.length ≠ 2*width ∨ msg.length ≠ 32 then
      Answer text domain s v pc m false
    else ∃ u, Active domain v u pc m ∧ u 13 = width ∧ u 11 = 2*width ∧ u 15 = 2*width ∧
      Link.AtPC text domain s (fuel+3+4+3) (policy+562) u m := by
  have := active.stack.top
  have := active.stack.fits 2
  have := state.room
  let t := put (put w 13 width) 10 pk.length
  have first : Link.AtPC text domain s (fuel+3)
      (if pk.length ≠ width then policy+987 else policy+555) t m := by
    apply hit.then_segment image (by decide)
    rw [code.key, active.machine, active.sp,
      show rv.plus (v 10) 332 = v 10+332 from Nat.mod_eq_of_lt (by omega),
      show rv.plus (base v) 24 = base v+24 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun k lo hi => state.mapped k (by omega) (by omega)) curve ?_
    refine Link.Reaches.load (fun k lo hi => active.stack.mapped k (by omega) (by omega)) key.size ?_
    dsimp only
    split <;> exact .tail _ _ _ _
  have held : Active domain v t pc m :=
    active.keep (Preserved.trans (.put_reg _ _ _ rfl) (.put_reg _ _ _ rfl)) (fun _ _ _ => rfl)
  by_cases bad : pk.length ≠ width
  · rw [if_pos bad] at first
    rw [if_pos (Or.inl bad)]
    exact held.toFrame.abort layout image first
  rw [if_neg bad] at first
  let u := put (put (put t 15 sig.length) 11 (2*width)) 10 0
  have second : Link.AtPC text domain s (fuel+3+4)
      (if sig.length ≠ 2*width then policy+988 else policy+559) u m := by
    apply first.then_segment image (by decide)
    rw [code.signature, held.sp,
      show rv.plus (base v) 568 = base v+568 from Nat.mod_eq_of_lt (by omega),
      show t 13 = width from rfl,
      show rv.left width 1 = 2*width by simp only [rv, slli, Nat.shiftLeft_eq]; omega]
    refine Link.Reaches.load (fun k lo hi => active.stack.mapped k (by omega) (by omega))
      signature.size ?_
    dsimp only
    split <;> exact .tail _ _ _ _
  have kept : Active domain v u pc m := by
    apply held.keep _ (fun _ _ _ => rfl)
    exact Preserved.trans (Preserved.trans (.put_reg _ _ _ rfl) (.put_reg _ _ _ rfl))
      (.put_reg _ _ _ rfl)
  by_cases wrong : sig.length ≠ 2*width
  · rw [if_pos wrong] at second
    rw [if_pos (Or.inr (Or.inl wrong))]
    exact kept.toFrame.answer layout image second rfl
  rw [if_neg wrong] at second
  let r := put (put u 12 msg.length) 14 32
  have third : Link.AtPC text domain s (fuel+3+4+3)
      (if msg.length ≠ 32 then policy+988 else policy+562) r m := by
    apply second.then_segment image (by decide)
    rw [code.message, kept.sp,
      show rv.plus (base v) 552 = base v+552 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun k lo hi => active.stack.mapped k (by omega) (by omega))
      message.size ?_
    dsimp only
    split <;> exact .tail _ _ _ _
  have live : Active domain v r pc m :=
    kept.keep (Preserved.trans (.put_reg _ _ _ rfl) (.put_reg _ _ _ rfl)) (fun _ _ _ => rfl)
  by_cases invalid : msg.length ≠ 32
  · rw [if_pos invalid] at third
    rw [if_pos (Or.inr (Or.inr invalid))]
    exact live.toFrame.answer layout image third rfl
  rw [if_neg invalid] at third
  rw [if_neg (by omega)]
  exact ⟨r, live, rfl, rfl, show sig.length = 2*width by omega, third⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Schnorr
