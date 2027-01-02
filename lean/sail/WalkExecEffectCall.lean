import WalkExecEffectSelect

/-! Pass the machine, reader, kind and zero destination to
  rs_policy_op. On return rejoin the shared status check and
  recover the driver registers at the end of rs_walk_step. -/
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

structure EffectCall (v t : Registers) (start : Nat) (kind : UInt8) : Prop where
  fits : ∀ i, t i < 2^64
  link : t 1 = address (start+602)
  sp : t 2+112 = v 2
  machine : t 10 = v 10
  reader : t 11 = v 2+10088
  op : t 12 = kind.toNat
  dst : t 13 = 0

private def transfer (op : Alu) (t : Registers) (start : Nat) :=
  let u := put (put t 10 (op.plus (t 19) 0)) 11 (op.plus (t 12) 0)
  let u := put (put u 12 (op.plus (t 13) 0)) 13 (op.plus 0 0)
  put u 1 (address (start+602))

private theorem values (op : Alu) (t : Registers) (start : Nat) :
    let u := transfer op t start
    u 10 = op.plus (t 19) 0 ∧ u 11 = op.plus (t 12) 0 ∧ u 12 = op.plus (t 13) 0 := ⟨rfl,rfl,rfl⟩

theorem Instruction.policyCall
    (step : Instruction text domain s v w caller pc m site start owner program count addr bytes
      work calls cur fs b bs)
    (layout : Layout text start l) (code : EffectCode text bytes addr start policy)
    (ok : Effect.handles b) (assigned : ReleaseEffectFields.kind b = some kind) :
    ∃ t fuel, WalkCaller domain v w t caller pc m site owner ∧ EffectCall v t start kind ∧
      Link.AtPC text domain s fuel policy t m := by
  have normal : b ≠ 0x54 := by rintro rfl; contradiction
  obtain ⟨_, _, saved, regs, hit⟩ := step.effect layout ok normal
  obtain ⟨t, frame, machine, rd, arg, selected⟩ :=
    code.select hit saved regs step.state.rom.toRodata ok.1 assigned
  have setup := code.setup rv t
  rw [Replay.direct_call code.call] at setup
  have enter := selected.then_tail layout.image (by decide) setup
  have inner (op : Alu) : Frame domain w (site+216) (transfer op t start) m := by
    unfold transfer
    iterate 5 refine Frame.write ?_ _ _ (by decide)
    exact frame.inner
  obtain ⟨a0, a1, a2⟩ := values rv t start
  refine ⟨transfer rv t start, _, ⟨frame.args, frame.call, frame.outer, inner rv⟩,
    ⟨?_, rfl, (inner rv).top.trans frame.args.sp, ?_, ?_, ?_, rfl⟩, enter⟩
  · obtain ⟨_, _, ready, _⟩ := enter
    exact (inner rv).nested_fits frame.args.fits (.refl _) ready
  · exact a0.trans (by rw [machine, show rv.plus (w 10) 0 = w 10 from
      Nat.mod_eq_of_lt (frame.args.fits 10)]; exact frame.call.machine)
  · exact a1.trans (by rw [rd, show rv.plus (w 12) 0 = w 12 from
      Nat.mod_eq_of_lt (frame.args.fits 12)]; exact frame.call.reader)
  exact a2.trans (by rw [arg]; exact Nat.mod_eq_of_lt (by have := kind.toNat_lt; omega))

theorem WalkCaller.policyReturn {ret : Nat} (saved : WalkCaller domain v w t caller pc m site owner)
    (code : EffectCode text bytes addr start policy)
    (back : ∀ op t, runSegment (loadLinked text 0) op 1 ret t =
      .tail (address (start+154)) t)
    (kept : Preserved t u) (hit : Link.AtPC text domain s fuel ret u m) :
    AtStatus text domain s v caller pc m site owner (stepStatus (u 10)) := by
  have jump := hit.then_tail code.exit.image (by decide) (back rv u)
  have frame := saved.inner.keep (t := u) (a := m) (fun i _ q => kept i q) (fun _ _ _ => rfl)
  obtain ⟨_, _, same, value, out⟩ := code.exit.packed jump frame
  have held : Restores w _ := fun i _ quiet => same i quiet
  exact ⟨_, _, out, saved.args.restored held out, saved.outer.steady (.ofRestores held),
    saved.call.toExecRegs.after held, value⟩

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
