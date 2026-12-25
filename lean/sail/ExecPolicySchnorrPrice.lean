import ExecPolicySchnorrPriceSelect

/-! Named domains use fixed costs. For any explicit descriptor with
  bounded width, only the width enters the fee. Both tests reject if
  the remaining work falls short, before either receipt store. -/
namespace RegScript.RV64.SailProof.PolicyOp.SchnorrPrice

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier CSource.Charge
open VM (schnorrParams)

variable {domain : Nat → Prop} {v w : Registers} {s : Cpu} {m : RAM}
  {text : List Nat} {pc policy fuel width : Nat} {work : Work} {d : VM.Domain}

private theorem resolved (d : VM.Domain) :
    let width := (schnorrParams d).1
    let tag := rv.signed 32 (curveId d)
    (if tag = 0 then 199 else if tag = 1 then 2999 else max (scaled width) (measured width)) =
      (schnorrParams d).2 := by
  cases d with
  | named id =>
    have cases : id.val = 0 ∨ id.val = 1 := by omega
    rcases cases with eq | eq <;> simp only [curveId, schnorrParams, eq] <;> rfl
  | explicit n fields => rfl

private theorem Code.priced (code : Code (loadLinked text 0) policy) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (policy+562) w m) (active : Active domain v w pc m)
    (machine : VerifyMachine domain v m work) (id : readLE m 4 (v 10+328) = curveId d)
    (width : w 13 = (schnorrParams d).1) (twice : w 11 = 2*(schnorrParams d).1)
    (bound : (schnorrParams d).1 ≤ 66) :
    ∃ one : Bool, ∃ n u, Active domain v u pc m ∧ u 10 = (schnorrParams d).2 ∧
      u 13 = w 13 ∧ u 15 = w 15 ∧
      Link.AtPC text domain s n (policy + if one then 584 else 1107) u m := by
  obtain ⟨_, t, live, value, tag, key, sig, next⟩ :=
    code.choose image hit active machine id width twice bound
  have fee := resolved d
  dsimp only at fee
  by_cases zero : rv.signed 32 (curveId d) = 0
  · rw [if_pos zero] at fee next
    have route := code.zero t
    rw [if_neg (by omega)] at route
    have u : Preserved t (put (put t 10 199) 12 1) :=
      Preserved.trans (.put_reg _ _ _ rfl) (.put_reg _ _ _ rfl)
    exact ⟨false, _, _, live.keep u (fun _ _ _ => rfl), fee, key, sig,
      next.then_tail image (by decide) route⟩
  rw [if_neg zero] at fee next
  have route := code.other t
  have held : Active domain v (put t 12 1) pc m := live.keep (.put_reg _ _ _ rfl) (fun _ _ _ => rfl)
  by_cases one : rv.signed 32 (curveId d) = 1
  · rw [if_pos one] at fee
    rw [if_neg (by omega)] at route
    have step := (next.then_tail image (by decide) route).then_tail image (by decide)
      (code.one rv (put t 12 1))
    have same : Preserved (put t 12 1)
        (put (put (put t 12 1) 10 4096) 10 (rv.plus 4096 (2^64-1097))) :=
      Preserved.trans (.put_reg _ _ _ rfl) (.put_reg _ _ _ rfl)
    have cost : rv.plus 4096 (2^64-1097) = 2999 := by
      change (4096 + (2^64-1097))%2^64 = 2999
      omega
    exact ⟨true, _, _, held.keep same (fun _ _ _ => rfl), cost.trans fee, key, sig, step⟩
  rw [if_neg one] at fee
  rw [if_pos (by omega)] at route
  exact ⟨false, _, _, held, value.trans fee, key, sig, next.then_tail image (by decide) route⟩

theorem Code.run (code : Code (loadLinked text 0) policy)
    (layout : Layout (loadLinked text 0) policy) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (policy+562) w m) (active : Active domain v w pc m)
    (machine : VerifyMachine domain v m work) (id : readLE m 4 (v 10+328) = curveId d)
    (width : w 13 = (schnorrParams d).1) (twice : w 11 = 2*(schnorrParams d).1)
    (bound : (schnorrParams d).1 ≤ 66) :
    if work.remaining.toNat < (schnorrParams d).2 then Answer text domain s v pc m false
    else
      ∃ n u, Active domain v u pc m ∧ u 10 = (schnorrParams d).2 ∧
        u 11 = work.remaining.toNat ∧ u 13 = w 13 ∧ u 15 = w 15 ∧
        Link.AtPC text domain s n (policy+1109) u m := by
  obtain ⟨one, n, t, live, price, key, sig, next⟩ :=
    code.priced image hit active machine id width twice bound
  let u := put t 11 work.remaining.toNat
  have held : Active domain v u pc m := live.keep (.put_reg _ _ _ rfl) (fun _ _ _ => rfl)
  have := machine.room
  have step : Link.AtPC text domain s (n+2)
      (if work.remaining.toNat < (schnorrParams d).2 then policy+987
       else policy + if one then 586 else 1109) u m := by
    apply next.then_segment image (by decide)
    rw [code.balance, live.machine,
      show rv.plus (v 10) 20 = v 10+20 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i lo hi => machine.mapped i (by omega) (by omega)) machine.left ?_
    rw [price]
    split <;> exact Link.Reaches.tail _ _ _ _
  split
  · rw [if_pos (by assumption)] at step
    exact held.toFrame.abort layout image step
  rw [if_neg (by assumption)] at step
  cases one
  · exact ⟨_, u, held, price, rfl, key, sig, step⟩
  exact ⟨_, u, held, price, rfl, key, sig,
    step.then_tail image (by decide) (code.funded u)⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.SchnorrPrice
