import WalkExecDirectReturn
import WalkExecAllOrdinaryFields

/-! Route a paid packed effect past the IF and call guards.
  Preserve the walk and driver frames for the policy return. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

open CSource.Charge

variable {domain : Nat → Prop} {v caller : Registers} {s : Cpu} {m : RAM}
  {text bytes : List Nat} {site pc addr start owner count first len : Nat}
  {program : List UInt8} {work : Work} {calls : UInt32} {b : UInt8}
  {cur : Suspended} {fs : List Suspended} {l : Site} {live peak : RoutineDepth.Frames}
variable {w t r u : Registers} {a : RAM} {kind : UInt8} {bs : List UInt8}
  {policy take fuel : Nat}

theorem effectPending (ok : Effect.handles b) : Pending b :=
  by unfold Pending; rw [effectRoute ok]; decide

structure EffectAt (w t : Registers) (b : UInt8) : Prop where
  dst : t 13 = lo b
  machine : t 19 = w 10
  reader : t 12 = w 12
  mode : t 8 = 0

theorem Instruction.effect
    (step : Instruction text domain s v w caller pc m site start owner program count addr bytes
      work calls cur fs b bs)
    (code : Layout text start l) (ok : Effect.handles b) :
    ∃ t fuel, WalkCaller domain v w t caller pc m site owner ∧ EffectAt w t b ∧
      Link.AtPC text domain s fuel (start+289) t m := by
  obtain ⟨_, t, stable, frame, hit⟩ := step.hit
  rw [effectRoute ok] at hit
  obtain ⟨mode, reader, _, dst, machine, hdr⟩ := stable.fields step.abi ok.2.1 ok.2.2.2.1
  have skip : t 14 ≠ rv.plus 0 83 := by
    rw [hdr]
    exact fun eq => ok.2.2.1 (UInt8.toNat_inj.mp eq)
  have group := code.dispatch.group rv t
  dsimp only at group
  rw [if_pos skip] at group
  have first := hit.then_tail code.image (by decide) group
  let u := put t 10 (rv.plus 0 83)
  have test := code.branch.guard rv u
  dsimp only at test
  have above : range rv u 10 < range rv u 11 :=
    Classical.byContradiction fun no => ok.2.2.2.2 ((in_range u b hdr).mp no)
  rw [if_pos above] at test
  have inner : Frame domain w (site+216) (range rv u) m := by
    unfold range u
    iterate 4 refine Frame.write ?_ _ _ (by decide)
    exact frame
  exact ⟨_, _, ⟨step.args, step.call, step.frame, inner⟩,
    ⟨dst, machine, reader, mode.trans step.call.execute⟩,
    first.then_tail code.image (by decide) test⟩

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
