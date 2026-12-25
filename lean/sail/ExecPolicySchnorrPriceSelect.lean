import ExecPolicySchnorrPriceMath

/-! The two sides of the maximum use opposite branches after the
  signed id load. Both preserve the public key and signature lengths. -/
namespace RegScript.RV64.SailProof.PolicyOp.SchnorrPrice

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier CSource.Charge
open VM (schnorrParams)

variable {domain : Nat → Prop} {v w : Registers} {s : Cpu} {m : RAM}
  {text : List Nat} {pc policy fuel width : Nat} {work : Work} {d : VM.Domain}

private theorem Code.readId (code : Code (loadLinked text 0) policy) (image : Link.Image text)
    (first : Bool)
    (hit : Link.AtPC text domain s fuel (policy + if first then 1102 else 578) w m)
    (active : Active domain v w pc m) (machine : VerifyMachine domain v m work)
    (id : readLE m 4 (v 10+328) = curveId d) :
    let tag := rv.signed 32 (curveId d)
    Link.AtPC text domain s (fuel+2) (if tag = 0 then policy+1104 else policy+580)
      (put w 11 tag) m := by
  have trace : runSegment (loadLinked text 0) rv 2 (policy + if first then 1102 else 578) w =
      .read 4 (rv.plus (w 8) 328) fun n =>
        let tag := rv.signed 32 n
        if tag = 0 then .tail (address (policy+1104)) (put w 11 tag)
        else .tail (address (policy+580)) (put w 11 tag) := by
    cases first
    · exact code.second rv w
    simpa only [ne_eq, ite_not, ↓reduceIte] using code.first rv w
  have := machine.room
  apply hit.then_segment image (by decide)
  rw [trace, active.machine, show rv.plus (v 10) 328 = v 10+328 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (fun i lo hi => machine.mapped i (by omega) (by omega)) id ?_
  dsimp only
  split <;> exact Link.Reaches.tail _ _ _ _

private theorem computed.active (op : Alu) (active : Active domain v w pc m) :
    Active domain v (computed op w) pc m := by
  apply active.keep _ fun _ _ _ => rfl
  unfold computed
  iterate 13 refine Preserved.trans ?_ (.put_reg _ _ _ rfl)
  exact .put_reg _ _ _ rfl

theorem Code.choose (code : Code (loadLinked text 0) policy) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (policy+562) w m) (active : Active domain v w pc m)
    (machine : VerifyMachine domain v m work) (id : readLE m 4 (v 10+328) = curveId d)
    (opWidth : w 13 = width) (twice : w 11 = 2*width) (bound : width ≤ 66) :
    let tag := rv.signed 32 (curveId d)
    ∃ n u, Active domain v u pc m ∧ u 10 = max (scaled width) (measured width) ∧
      u 11 = tag ∧ u 13 = w 13 ∧ u 15 = w 15 ∧
      Link.AtPC text domain s n (if tag = 0 then policy+1104 else policy+580) u m := by
  let t := computed rv w
  have step := hit.then_tail image (by decide) (code.compute rv w)
  have live : Active domain v t pc m := computed.active rv active
  have branch := code.maximum t
  obtain ⟨x,y,pub,sig⟩ := values opWidth twice bound
  let tag := rv.signed 32 (curveId d)
  by_cases first : t 11 < t 10
  · rw [if_pos first] at branch
    have next := code.readId image true (step.then_tail image (by decide) branch) live machine id
    refine ⟨_, put t 11 tag, live.keep (.put_reg _ _ _ rfl) (fun _ _ _ => rfl),
      ?_, rfl, pub, sig, next⟩
    exact x.trans (Nat.max_eq_left (by unfold t at first; omega)).symm
  rw [if_neg first] at branch
  have moved := (step.then_tail image (by decide) branch).then_tail image (by decide)
    (code.select rv t)
  let u := put t 10 (rv.plus (t 11) 0)
  have held : Active domain v u pc m := live.keep (.put_reg _ _ _ rfl) (fun _ _ _ => rfl)
  have next := code.readId image false moved held machine id
  refine ⟨_, put u 11 tag, held.keep (.put_reg _ _ _ rfl) (fun _ _ _ => rfl),
    ?_, rfl, pub, sig, next⟩
  change rv.plus (t 11) 0 = _
  have small := (limits bound).2
  have fits : t 11 < 2^64 := by unfold t; omega
  exact (Nat.mod_eq_of_lt fits).trans
    (y.trans (Nat.max_eq_right (by unfold t at first; omega)).symm)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.SchnorrPrice
