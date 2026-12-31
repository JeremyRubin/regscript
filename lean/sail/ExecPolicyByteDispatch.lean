import ExecPolicyByteDispatchCode

/-! Select the output width and branch to BYTEREV, INVERT or the
  binary loop, leaving the machine receipt and input spans intact. -/
namespace RegScript.RV64.SailProof.PolicyOp.ByteOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 400000

open Verifier

variable {domain : Nat → Prop} {v w : Registers} {s : Cpu} {m : RAM}
  {text : List Nat} {pc policy fuel i j : Nat} {xs ys : Bytes}

private theorem DispatchCode.width (code : DispatchCode (loadLinked text 0) policy)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (policy+262) w m)
    (active : Active domain v w pc m)
    (first : Pair.Span domain v m 576 i xs) (second : Pair.Span domain v m 560 j ys)
    (leftSafe : Safe v i xs) (rightSafe : Safe v j ys)
    (right : w 10 = ys.length) (left : w 11 = xs.length) (limit : max xs.length ys.length ≤ 520) :
    ∃ n u, Ready domain v u pc m i j xs ys ∧ Link.AtPC text domain s n (policy+265) u m := by
  have select := code.sizes rv w
  dsimp only at select
  rw [right, left, show rv.plus xs.length 0 = xs.length from Nat.mod_eq_of_lt (by omega)] at select
  have held := active.keep (.put_reg _ 13 xs.length rfl) (fun _ _ _ => rfl)
  by_cases large : ys.length < xs.length
  · rw [if_pos large] at select
    refine ⟨_, _, ⟨held, first, second, leftSafe, rightSafe, right, left, ?_, limit⟩,
      hit.then_tail image (by decide) select⟩
    exact (Nat.max_eq_left (Nat.le_of_lt large)).symm
  rw [if_neg large] at select
  have next := hit.then_tail image (by decide) select
  have copy := code.right rv (put w 13 xs.length)
  rw [show put w 13 xs.length 10 = ys.length from right,
    show rv.plus ys.length 0 = ys.length from Nat.mod_eq_of_lt (by omega)] at copy
  refine ⟨_, _, ⟨held.keep (.put_reg _ 13 ys.length rfl) (fun _ _ _ => rfl),
    first, second, leftSafe, rightSafe, right, left, ?_, limit⟩,
    next.then_tail image (by decide) copy⟩
  exact (Nat.max_eq_right (Nat.le_of_not_lt large)).symm

private theorem Ready.tag (ready : Ready domain v w pc m i j xs ys) (kind : Nat) :
    Ready domain v (put w 12 kind) pc m i j xs ys :=
  ⟨ready.toActive.keep (.put_reg _ _ _ rfl) (fun _ _ _ => rfl),
    ready.first, ready.second, ready.leftSafe, ready.rightSafe,
    ready.rightSize, ready.leftSize, ready.size, ready.bound⟩

private theorem DispatchCode.dispatch (code : DispatchCode (loadLinked text 0) policy)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (policy+265) w m)
    (ready : Ready domain v w pc m i j xs ys) :
    ∃ n u, Ready domain v u pc m i j xs ys ∧ Link.AtPC text domain s n
      (if v 12 = 41 then policy+475 else if v 12 = 40 then policy+269 else policy+487) u m := by
  have rev := code.reverse rv w
  dsimp only at rev
  rw [ready.kind, show put w 12 (rv.plus 0 41) 12 = 41 from rfl] at rev
  split
  · rename_i reverse
    rw [if_pos reverse] at rev
    exact ⟨_, _, ready.tag _, hit.then_tail image (by decide) rev⟩
  rename_i other
  rw [if_neg other] at rev
  have next := hit.then_tail image (by decide) rev
  let r := put w 12 (rv.plus 0 41)
  have inv := code.invert rv r
  dsimp only at inv
  rw [show r 18 = v 12 from ready.kind, show put r 12 (rv.plus 0 40) 12 = 40 from rfl] at inv
  simp only [ne_eq, ite_not] at inv
  split <;> rename_i kind
  · rw [if_pos kind] at inv
    exact ⟨_, _, (ready.tag _).tag _, next.then_tail image (by decide) inv⟩
  rw [if_neg kind] at inv
  exact ⟨_, _, (ready.tag _).tag _, next.then_tail image (by decide) inv⟩

theorem DispatchCode.run (code : DispatchCode (loadLinked text 0) policy)
    (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (policy+261) w m)
    (active : Active domain v w pc m)
    (first : Pair.Span domain v m 576 i xs) (second : Pair.Span domain v m 560 j ys)
    (leftSafe : Safe v i xs) (rightSafe : Safe v j ys)
    (right : w 10 = ys.length) (limit : max xs.length ys.length ≤ 520) :
    ∃ n u, Ready domain v u pc m i j xs ys ∧ Link.AtPC text domain s n
      (if v 12 = 41 then policy+475 else if v 12 = 40 then policy+269 else policy+487) u m := by
  have step : Link.AtPC text domain s (fuel+1) (policy+262) (put w 11 xs.length) m := by
    have := active.stack.top
    have := active.stack.fits 2
    apply hit.then_segment image (by decide)
    rw [code.left, active.sp,
      show rv.plus (base v) 584 = base v+584 from Nat.mod_eq_of_lt (by omega)]
    exact Link.Reaches.load (fun k lo hi => active.stack.mapped k (by omega) (by omega))
      first.size (.tail _ _ _ _)
  obtain ⟨_, _, ready, branch⟩ := code.width image step
    (active.keep (.put_reg _ _ _ rfl) (fun _ _ _ => rfl))
    first second leftSafe rightSafe right rfl limit
  exact code.dispatch image branch ready

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.ByteOp
