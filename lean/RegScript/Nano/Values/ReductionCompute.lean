import RegScript.Nano.Values.ReductionPublish
import RegScript.Nano.Values.ReductionSource

namespace RegScript.NanoBase.WalkReduction
open CandidateProbe OperandFrame PresentedExecution ControlBranch MountedTrace ReleaseReduction
private abbrev cs := RawSpend.cells

set_option maxRecDepth 8192
set_option maxHeartbeats 700000

theorem compute_eq (i : Input s extra) (regions : BorrowedRegions i) (refs os)
    (f : Frame (M s extra)) (st : ReleaseMachine.State) (held : holds i refs os f st)
    (dst : Nat) (rhs flags : UInt8) (x y : Bytes)
    (lhs : valueOf ((WalkFields.inputs (fieldArea s cs extra)).inside WalkFields.left) f = x)
    (small : x.length ≤ 520)
    (vector : ¬ flags.toNat < 128 →
      valueOf ((WalkFields.inputs (fieldArea s cs extra)).inside WalkFields.right) f = y ∧ y.length ≤ 520) :
    Option.Rel (holds i refs os)
      (eval (compute (MountedSeed.store s extra) (fieldArea s cs extra) (reductionArea s cs extra)
        (by decide) dst rhs flags) f)
      ((output rhs flags x y).bind (fun v => (ReleaseMachine.write dst v st).map Prod.snd)) := by
  let fields := fieldArea s cs extra
  let work := reductionArea s cs extra
  let a := (WalkFields.inputs fields).inside WalkFields.left
  let b := (WalkFields.inputs fields).inside WalkFields.right
  let imm := if flags.toNat < 128 then some rhs else none
  let ys := if flags.toNat < 128 then List.replicate x.length rhs else y
  let n := flags.toNat % 8 + 1
  let body := match decode (flags.toNat / 8 % 16) with
    | none => WalkValue.fail
    | some mode =>
      (Plan.action (accumulate a b work mode imm x.length)).seq
        (finish (MountedSeed.store s extra) (WalkFields.output fields) work (by decide) dst n)
  have sized : eval (compute (MountedSeed.store s extra) fields work (by decide) dst rhs flags) f =
      if ys.length=x.length then eval body f else none := by
    rw [compute,TapeInvocation.selectWord _ 520 x.length _ f ((value_length a f).trans (congrArg List.length lhs)) small]
    by_cases broadcast : flags.toNat < 128
    · simp only [broadcast,if_true,ys,body,imm,List.length_replicate];rfl
    · obtain ⟨right,fit⟩ := vector broadcast
      rw [if_neg broadcast,TapeInvocation.selectWord _ 520 y.length _ f
        ((value_length b f).trans (congrArg List.length right)) fit]
      simp only [body,imm,ys,broadcast,if_false]
      split <;> rfl
  rw [sized]
  unfold output
  cases tag : decode (flags.toNat / 8 % 16) with
  | none =>
    simp only [body,tag]
    split <;> exact .none
  | some mode =>
    simp only [body,tag]
    by_cases same : ys.length=x.length
    · have input : ys = match imm with
        | none => valueOf b f
        | some byte => List.replicate x.length byte := by
        by_cases broadcast : flags.toNat < 128
        · simp [ys,imm,broadcast]
        · simp only [ys,imm,broadcast,if_false];exact (vector broadcast).1.symm
      have sep : before fields work := fieldReductionSeparate s extra
      have freeA : before a work := fun j => sep ((Product.left _ _).pin (WalkFields.left.pin j))
      have freeB : before b work := fun j => sep ((Product.left _ _).pin (WalkFields.right.pin j))
      obtain ⟨g,ran,total,keep⟩ := accumulate_eq a b work mode imm freeA freeB f x ys lhs input same small
      rw [if_pos same,eval,eval,ran,Option.bind_some]
      change Option.Rel _ _ (((reduce mode x ys).bind _).bind _)
      rw [total,Option.bind_some]
      have saved := (reductionTemporary s extra).holds i regions refs os f g st held keep
      exact finish_eq i regions refs os g st saved dst n _ (by unfold n;omega) (by unfold n;omega) rfl
    · rw [if_neg same]
      have failed : reduce mode x ys = none := by simp [reduce,guard,same,failure]
      change Option.Rel _ _ (((reduce mode x ys).bind _).bind _)
      rw [failed]
      exact .none

end RegScript.NanoBase.WalkReduction
