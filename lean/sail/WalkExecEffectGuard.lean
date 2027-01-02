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
  header : t 15 = b.toNat
  dst : t 13 = lo b
  machine : t 19 = w 10
  reader : t 12 = w 12
  mode : t 8 = 0

theorem Instruction.effectHeader
    (step : Instruction text domain s v w caller pc m site start owner program count addr bytes
      work calls cur fs b bs)
    (code : Layout text start l) (ok : Effect.handles b) :
    ∃ t fuel, WalkCaller domain v w t caller pc m site owner ∧ EffectAt w t b ∧
      Link.AtPC text domain s fuel (start+(if b = 0x54 then 183 else 322)) t m := by
  obtain ⟨baseFuel, t, stable, frame, hit⟩ := step.hit
  rw [effectRoute ok] at hit
  obtain ⟨mode, reader, _, dst, machine, hdr⟩ := stable.fields step.abi ok.2.1 ok.2.2.2.1
  have skip : t 15 ≠ rv.plus 0 83 := by
    rw [hdr]
    exact fun eq => ok.2.2.1 (UInt8.toNat_inj.mp eq)
  have group := code.dispatch.group rv t
  dsimp only at group
  rw [if_neg skip] at group
  have first := hit.then_tail code.image (by decide) group
  let x := put t 10 (rv.plus 0 83)
  have packed := code.dispatch.schnorr rv x
  dsimp only at packed
  let u := put x 10 (rv.plus 0 84)
  have inner : Frame domain w (site+216) u m :=
    (frame.write 10 _ (by decide)).write 10 _ (by decide)
  refine ⟨u, baseFuel+2+2, ⟨step.args, step.call, step.frame, inner⟩,
    ⟨hdr, dst, machine, reader, mode.trans step.call.execute⟩, ?_⟩
  by_cases short : b = 0x54
  · have key : x 15 = rv.plus 0 84 := hdr.trans (by rw [short]; rfl)
    rw [if_neg (fun ne => ne key)] at packed
    rw [if_pos short]
    have next := first.then_tail code.image (by decide) packed
    exact next
  have ordinary : x 15 ≠ rv.plus 0 84 := by
    change t 15 ≠ _
    rw [hdr]
    exact fun eq => short (UInt8.toNat_inj.mp eq)
  rw [if_pos ordinary] at packed
  rw [if_neg short]
  have next := first.then_tail code.image (by decide) packed
  exact next

theorem Instruction.effect
    (step : Instruction text domain s v w caller pc m site start owner program count addr bytes
      work calls cur fs b bs)
    (code : Layout text start l) (ok : Effect.handles b) (normal : b ≠ 0x54) :
    ∃ t fuel, WalkCaller domain v w t caller pc m site owner ∧ EffectAt w t b ∧
      Link.AtPC text domain s fuel (start+397) t m := by
  obtain ⟨u, _, saved, regs, second⟩ := step.effectHeader code ok
  rw [if_neg normal] at second
  have test := code.branch.guard rv u
  dsimp only at test
  have above : range rv u 10 < range rv u 11 :=
    Classical.byContradiction fun no => ok.2.2.2.2 ((in_range u b regs.header).mp no)
  rw [if_pos above] at test
  have inner : Frame domain w (site+216) (range rv u) m := by
    unfold range
    iterate 3 refine Frame.write ?_ _ _ (by decide)
    exact saved.inner
  exact ⟨_, _, ⟨step.args, step.call, step.frame, inner⟩,
    ⟨regs.header, regs.dst, regs.machine, regs.reader, regs.mode⟩,
    second.then_tail code.image (by decide) test⟩

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
