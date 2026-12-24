import WalkExecDirectReturn
import WalkEffectScan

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

theorem effectRoute (ok : Effect.handles b) : handler b = 226 := by
  have ff : b ≠ 0xcf := fun eq =>
    (show (0xcf : UInt8).toNat / 16 ≠ 5 by decide) (eq ▸ ok.1)
  rw [handler, if_neg ok.2.1, if_neg ff, ok.1]
  rfl

theorem effectPending (ok : Effect.handles b) : Pending (poolBase v) b :=
  ⟨by intro h; unfold poolBase at h; omega, fun _ => by rw [effectRoute ok]; decide⟩

structure EffectAt (w t : Registers) (b : UInt8) : Prop where
  dst : t 8 = lo b
  machine : t 18 = w 10
  reader : t 12 = w 12
  mode : t 11 = 0

theorem Instruction.effect
    (step : Instruction text domain s v w caller pc m site start owner program count addr bytes
      work calls cur fs b bs)
    (code : Layout text start l) (ok : Effect.handles b) :
    ∃ t fuel, WalkCaller domain v w t caller pc m site owner ∧ EffectAt w t b ∧
      Link.AtPC text domain s fuel (start+392) t m := by
  obtain ⟨_, t, stable, frame, hit⟩ := step.hit
  rw [offset, if_neg (not_or.mpr ⟨by unfold poolBase; omega, ok.2.1⟩), effectRoute ok] at hit
  have hdr : t 15 = b.toNat := stable 15 (by decide) (by decide) (by decide) (by decide)
  have skip : t 15 ≠ rv.plus 0 83 := by
    rw [hdr]
    exact fun eq => ok.2.2.1 (UInt8.toNat_inj.mp eq)
  have group := code.dispatch.group rv t
  dsimp only at group
  rw [if_pos skip] at group
  have first := hit.then_tail code.image (by decide) group
  let u := put t 10 (rv.plus 0 83)
  have test := code.branch.guard rv u
  dsimp only at test
  have above : range rv u 10 < range rv u 14 :=
    Classical.byContradiction fun no => ok.2.2.2 ((in_range u b hdr).mp no)
  rw [if_pos above] at test
  have inner : Frame domain w (site+214) (range rv u) m := by
    unfold range u
    iterate 3 refine Frame.write ?_ _ _ (by decide)
    exact frame
  have mode : t 11 = w 11 := stable 11 (by decide) (by decide) (by decide) (by decide)
  exact ⟨_, _, ⟨step.args, step.call, step.frame, inner⟩,
    ⟨stable 8 (by decide) (by decide) (by decide) (by decide),
      stable 18 (by decide) (by decide) (by decide) (by decide),
      stable 12 (by decide) (by decide) (by decide) (by decide), mode.trans step.call.execute⟩,
    first.then_tail code.image (by decide) test⟩

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
