import ExecPolicyByteChargePrice

/-! A funded byte operation selects the output width before branching
  to BYTEREV, INVERT or the binary loop. The receipt stores leave both
  borrowed input spans unchanged. -/
namespace RegScript.RV64.SailProof.PolicyOp.ByteOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 400000

open Verifier WalkBatch CSource.Charge

variable {domain : Nat → Prop} {v w : Registers} {s : Cpu} {m : RAM}
  {text : List Nat} {pc policy fuel i j : Nat} {work : Work} {xs ys : Bytes}

private theorem ChargeCode.width (code : ChargeCode (loadLinked text 0) policy)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (policy+288) w m)
    (active : Active domain v w pc m)
    (first : Pair.Span domain v m 560 i xs) (second : Pair.Span domain v m 544 j ys)
    (leftSafe : Safe v i xs) (rightSafe : Safe v j ys)
    (right : w 10 = ys.length) (left : w 11 = xs.length) (limit : max xs.length ys.length ≤ 520) :
    ∃ n u, Ready domain v u pc m i j xs ys ∧ Link.AtPC text domain s n (policy+291) u m := by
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

private theorem ChargeCode.dispatch (code : ChargeCode (loadLinked text 0) policy)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (policy+291) w m)
    (ready : Ready domain v w pc m i j xs ys) :
    ∃ n u, Ready domain v u pc m i j xs ys ∧ Link.AtPC text domain s n
      (if v 12 = 41 then policy+576 else if v 12 = 40 then policy+295 else policy+588) u m := by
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

theorem ChargeCode.run (code : ChargeCode (loadLinked text 0) policy)
    (layout : Layout (loadLinked text 0) policy) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (policy+277) w m)
    (active : Active domain v w pc m) (data : VerifyMachine domain v m work)
    (first : Pair.Span domain v m 560 i xs) (second : Pair.Span domain v m 544 j ys)
    (leftSafe : Safe v i xs) (rightSafe : Safe v j ys)
    (right : w 10 = ys.length) (limit : max xs.length ys.length ≤ 520) :
    if work.remaining.toNat < VM.units (xs.length+ys.length) then Answer text domain s v pc m false
    else
      let a := receipt v m (bodyCost work (VM.units (xs.length+ys.length)))
      ∃ n u, Ready domain v u pc a i j xs ys ∧ Link.AtPC text domain s n
        (if v 12 = 41 then policy+576 else if v 12 = 40 then policy+295 else policy+588) u a := by
  have check := code.balance image hit active data first.size right limit
  let r := priced rv w xs.length work.remaining.toNat
  have held : Active domain v r pc m := by
    apply active.keep _ (fun _ _ _ => rfl)
    unfold r priced
    iterate 4 refine Preserved.trans ?_ (.put_reg _ _ _ rfl)
    exact .put_reg _ _ _ rfl
  split
  · rename_i short
    rw [if_pos short] at check
    exact held.toFrame.abort layout image check
  rename_i enough
  rw [if_neg enough] at check
  have step := code.pay image check held data rfl (priced.price right limit) limit
    (Nat.le_of_not_lt enough)
  let next := bodyCost work (VM.units (xs.length+ys.length))
  have := data.above
  have live : Active domain v (paid rv r work.spent.toNat) pc (receipt v m next) := by
    apply held.keep _ (fun k lo hi => receipt_outside _ _ _ _ (by omega))
    unfold paid
    iterate 2 refine Preserved.trans ?_ (.put_reg _ _ _ rfl)
    exact .put_reg _ _ _ rfl
  obtain ⟨_, _, ready, branch⟩ := code.width image step live
    (first.paid active.stack.top data.above (by decide) next)
    (second.paid active.stack.top data.above (by decide) next) leftSafe rightSafe right rfl limit
  exact code.dispatch image branch ready

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.ByteOp
