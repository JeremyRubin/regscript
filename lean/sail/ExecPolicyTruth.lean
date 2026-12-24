import ExecPolicyVerifyCode
import SourceBorrow
import RegScript.ReleaseWords

/-! Packed truth short-circuits at the first nonzero byte.
  The deque pointer makes a trailing 0x80 true as well. -/
namespace RegScript.RV64.SailProof.PolicyOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

variable {domain : Nat → Prop} {v w t u : Registers} {s : Cpu} {m a : RAM}
  {text bytes : List Nat} {pc policy fuel source operand addr p len : Nat}
  {sel : UInt8} {bs : List UInt8}

private theorem VerifyCode.nonzero (code : VerifyCode (loadLinked text 0) policy operand)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (policy+166) w m)
    (packed : w 13 ≠ 0) :
    ∃ n t, Preserved w t ∧ t 12 = 1 ∧ Link.AtPC text domain s n (policy+598) t m := by
  have step := code.sign rv w
  dsimp only at step
  split at step
  · exact ⟨_, _, .put_reg _ _ _ rfl, rfl, hit.then_tail image (by decide) step⟩
  have next := hit.then_tail image (by decide) step
  have take := code.packed (put w 12 (rv.plus 0 1))
  rw [if_pos (show put w 12 (rv.plus 0 1) 13 ≠ 0 from packed)] at take
  exact ⟨_, _, .put_reg _ _ _ rfl, rfl, next.then_tail image (by decide) take⟩

theorem VerifyCode.scan {b : UInt8}
    (code : VerifyCode (loadLinked text 0) policy operand) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (policy+162) w m)
    (value : SourceOp.Borrow domain m p (b::bs)) (cursor : w 14+w 11 = p)
    (limit : w 10 = w 11+(b::bs).length) (packed : w 13 ≠ 0) :
    ∃ n t, Preserved w t ∧ t 12 = (ReleaseWords.truth (b::bs)).toNat ∧
      Link.AtPC text domain s n (policy+598) t m := by
  induction bs generalizing w p fuel b with
  | _ =>
    have room := value.room
    rw [List.length_cons] at room limit
    let r := byteRegs rv w b.toNat
    have held : Preserved w r := by
      unfold r byteRegs
      iterate 2 refine Preserved.trans ?_ (.put_reg _ _ _ rfl)
      exact .put_reg _ _ _ rfl
    have next : r 11 = w 11+1 := Nat.mod_eq_of_lt (by omega)
    have step : Link.AtPC text domain s (fuel+4)
        (if b.toNat = 0 then policy+161 else policy+166) r m := by
      apply hit.then_segment image (by decide)
      rw [code.byte, show rv.plus (w 14) (w 11) = p from (Nat.mod_eq_of_lt (by omega)).trans cursor,
        show rv.plus p 0 = p from Nat.mod_eq_of_lt (by omega)]
      refine Link.Reaches.load (fun k lo hi =>
        value.mapped k lo (by rw [List.length_cons]; omega)) (value.bytes 0 b rfl) ?_
      dsimp only
      split <;> exact Link.Reaches.tail _ _ _ _
    by_cases empty : b.toNat = 0
    · rw [if_pos empty] at step
      have edge := code.limit r
      have zero : b = 0 := UInt8.toNat_inj.mp empty
      rw [zero] at value ⊢
      first
      | rw [if_pos (show r 10 = r 11 from limit.trans next.symm)] at edge
        have back := (step.then_tail image (by decide) edge).then_tail image (by decide)
          (code.zero rv r)
        exact ⟨_, _, held.trans (.put_reg _ _ _ rfl), rfl, back⟩
      | rename_i c cs ih
        rw [if_neg (show r 10 ≠ r 11 by change w 10 ≠ _; rw [List.length_cons] at limit; omega)] at edge
        obtain ⟨n, t, same, result, back⟩ := ih (step.then_tail image (by decide) edge)
          value.tail (by change w 14+r 11 = p+1; omega)
          (by change w 10 = _; omega) packed
        exact ⟨n, t, held.trans same, result, back⟩
    rw [if_neg empty] at step
    obtain ⟨n, t, same, one, back⟩ := code.nonzero image step packed
    have ne : b ≠ 0 := fun eq => empty (by rw [eq]; rfl)
    have diff : (b == 0) = false := beq_eq_false_iff_ne.mpr ne
    exact ⟨n, t, held.trans same, by simp [ReleaseWords.truth, diff, one], back⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp
