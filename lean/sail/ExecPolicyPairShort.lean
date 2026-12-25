import ExecPolicyPairScan
import ExecPolicyUnary

/-! AND and OR skip the second scan when the first truth value
  determines the answer. Both paths join the same Boolean writer. -/
namespace RegScript.RV64.SailProof.PolicyOp.Pair

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

variable {domain : Nat → Prop} {v w : Registers} {s : Cpu} {m : RAM}
  {text : List Nat} {pc policy fuel i j putBool first loop : Nat} {xs ys : Bytes}

private theorem ShortCircuit.emitZero (code : ShortCircuit (loadLinked text 0) policy)
    (writer : Unary.Code (loadLinked text 0) policy putBool) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (policy+958) w m) (active : Active domain v w pc m) :
    Unary.AtPut text domain s v pc policy putBool m false := by
  have next := hit.then_tail image (by decide) (code.zero rv w)
  exact writer.transfer image next (active.toFrame.put 12 _ (by decide))
    active.machine active.dest rfl

private theorem ShortCircuit.right (code : ShortCircuit (loadLinked text 0) policy)
    (writer : Unary.Code (loadLinked text 0) policy putBool) (image : Link.Image text)
    (test : RightCode (loadLinked text 0) policy first loop)
    (hit : Link.AtPC text domain s fuel first w m) (active : Active domain v w pc m)
    (right : Span domain v m 560 j ys) (size : w 10 = ys.length) (packed : w 11 ≠ 0) :
    Unary.AtPut text domain s v pc policy putBool m (ReleaseWords.truth ys) := by
  have edge := test.empty w
  cases ys with
  | nil =>
    rw [if_pos (show w 10 = 0 from size)] at edge
    exact code.emitZero writer image (hit.then_tail image (by decide) edge) active
  | cons b bs =>
    rw [if_neg (by simp [size])] at edge
    have next := hit.then_tail image (by decide) edge
    have := active.stack.top
    have := active.stack.fits 2
    have start : Link.AtPC text domain s (fuel+1+4) (loop+1) (startRight rv w j) m := by
      apply next.then_segment image (by decide)
      rw [test.start, active.sp,
        show rv.plus (base v) 560 = base v+560 from Nat.mod_eq_of_lt (by omega)]
      exact Link.Reaches.load (fun k lo hi => active.stack.mapped k (by omega) (by omega))
        right.pointer (Link.Reaches.tail _ _ _ _)
    have held : Preserved w (startRight rv w j) := by
      unfold startRight
      iterate 2 refine Preserved.trans ?_ (.put_reg _ _ _ rfl)
      exact .put_reg _ _ _ rfl
    obtain ⟨n, t, same, _, _, one, back⟩ := test.scan.scan image start right.value rfl
      (by change w 10 = 0 + _; rw [Nat.zero_add, size]) packed
    have ready : Active domain v t pc m :=
      active.keep (held.trans same) (fun _ _ _ => rfl)
    cases bit : ReleaseWords.truth (b::bs) with
    | false =>
      rw [if_neg (by simp [bit])] at back
      exact code.emitZero writer image back ready
    | true =>
      rw [if_pos bit] at back
      exact writer.transfer image back ready.toFrame ready.machine ready.dest (one bit (by simp))

theorem ShortCircuit.run (code : ShortCircuit (loadLinked text 0) policy)
    (writer : Unary.Code (loadLinked text 0) policy putBool) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (if v 12 = 8 then policy+203 else policy+875) w m)
    (active : Active domain v w pc m) (left : Span domain v m 16 i xs)
    (right : Span domain v m 560 j ys) (leftSize : w 13 = xs.length) (rightSize : w 10 = ys.length)
    (ptr : w 14 = i) (packed : w 11 ≠ 0) :
    Unary.AtPut text domain s v pc policy putBool m
      (if v 12 = 8 then ReleaseWords.truth xs && ReleaseWords.truth ys
       else ReleaseWords.truth xs || ReleaseWords.truth ys) := by
  by_cases kind : v 12 = 8
  · rw [if_pos kind] at hit ⊢
    have edge := code.andEmpty w
    cases xs with
    | nil =>
      rw [if_pos (show w 13 = 0 from leftSize)] at edge
      exact code.emitZero writer image (hit.then_tail image (by decide) edge) active
    | cons b bs =>
      rw [if_neg (by simp [leftSize])] at edge
      have next := hit.then_tail image (by decide) edge
      have start := next.then_tail image (by decide) (code.andStart rv w)
      have held : Preserved w (startAnd rv w) :=
        Preserved.trans (.put_reg _ _ _ rfl) (.put_reg _ _ _ rfl)
      obtain ⟨n, t, same, len, pool, _, back⟩ := code.andScan.scan image start left.value ptr
        (by change w 13 = 0 + _; rw [Nat.zero_add, leftSize]) packed
      have ready : Active domain v t pc m :=
        active.keep (held.trans same) (fun _ _ _ => rfl)
      cases bit : ReleaseWords.truth (b::bs) with
      | false =>
        rw [if_neg (by simp [bit])] at back
        exact code.emitZero writer image back ready
      | true =>
        rw [if_pos bit] at back
        exact code.right writer image code.andRight back ready right (len.trans rightSize)
          (fun eq => packed (pool.symm.trans eq))
  rw [if_neg kind] at hit ⊢
  have edge := code.orEmpty w
  cases xs with
  | nil =>
    rw [if_pos (show w 13 = 0 from leftSize)] at edge
    exact code.right writer image code.orRight (hit.then_tail image (by decide) edge)
      active right rightSize packed
  | cons b bs =>
    rw [if_neg (by simp [leftSize])] at edge
    have next := hit.then_tail image (by decide) edge
    have start := next.then_tail image (by decide) (code.orStart rv w)
    have held : Preserved w (startOr rv w) :=
      Preserved.trans (.put_reg _ _ _ rfl) (.put_reg _ _ _ rfl)
    obtain ⟨n, t, same, len, pool, one, back⟩ := code.orScan.scan image start left.value ptr
      (by change w 13 = 0 + _; rw [Nat.zero_add, leftSize]) packed
    have ready : Active domain v t pc m :=
      active.keep (held.trans same) (fun _ _ _ => rfl)
    cases bit : ReleaseWords.truth (b::bs) with
    | false =>
      rw [if_neg (by simp [bit])] at back
      exact code.right writer image code.orRight back ready right (len.trans rightSize)
        (fun eq => packed (pool.symm.trans eq))
    | true =>
      rw [if_pos bit] at back
      exact writer.transfer image back ready.toFrame ready.machine ready.dest (one bit (by simp))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Pair
