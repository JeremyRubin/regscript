import WalkExecDirectReturn
import WalkScanExit

/-! Dispatch the whole packed base family through the execution branch
  of rs_walk_step. The linked call forwards both header nibbles, the
  machine and the advanced reader. Its return rejoins the status test. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

open CSource.Charge

variable {domain : Nat → Prop} {v w t u caller : Registers} {s : Cpu} {m : RAM}
  {text bytes : List Nat} {site pc addr start owner count base fuel : Nat}
  {program : List UInt8} {work : Work} {calls : UInt32} {b : UInt8}
  {cur : Suspended} {fs : List Suspended} {bs : List UInt8}

theorem baseRoute (b : UInt8) :
    handler b = 145 ↔ b.toNat / 16 ∈ [0,1,3,4,6,7,9,10,12,13,14] ∧ b ≠ 0xcf := by
  exact (by decide +kernel : ∀ i : Fin 256, let h := UInt8.ofFin i
    handler h = 145 ↔ h.toNat / 16 ∈ [0,1,3,4,6,7,9,10,12,13,14] ∧ h ≠ 0xcf) b.toFin

theorem basePending (route : handler b = 145) : Pending b :=
  by unfold Pending; rw [route]; decide

structure BaseCode (text : List Nat) (start base : Nat) : Prop where
  exit : ScanExit text start
  mode : ∀ w, runSegment (loadLinked text 0) rv 1 (start+145) w =
    if w 11 = 0 then .tail (address (start+242)) w else .tail (address (start+146)) w
  setup : ∀ op t, runSegment (loadLinked text 0) op 4 (start+242) t =
    let u := put (put t 10 (op.plus (t 13) 0)) 11 (op.plus (t 12) 0)
    let u := put (put u 12 (op.plus (t 15) 0)) 13 (op.plus (t 8) 0)
    .tail (address (start+246)) u
  call : Replay.callTarget (loadLinked text 0) (start+246) = some (address base)
  back : ∀ op t, runSegment (loadLinked text 0) op 1 (start+248) t =
    .tail (address (start+437)) t

structure BaseArgs (v t : Registers) (start : Nat) (b : UInt8) : Prop where
  fits : ∀ i, t i < 2^64
  link : t 1 = address (start+248)
  sp : t 2+112 = v 2
  machine : t 10 = v 10
  reader : t 11 = v 2+10088
  op : t 12 = b.toNat / 16
  dst : t 13 = b.toNat % 16

private def transfer (op : Alu) (t : Registers) (start : Nat) :=
  let u := put (put t 10 (op.plus (t 13) 0)) 11 (op.plus (t 12) 0)
  let u := put (put u 12 (op.plus (t 15) 0)) 13 (op.plus (t 8) 0)
  put u 1 (address (start+248))

private theorem values (op : Alu) (t : Registers) (start : Nat) :
    let u := transfer op t start
    u 10 = op.plus (t 13) 0 ∧ u 11 = op.plus (t 12) 0 ∧
    u 12 = op.plus (t 15) 0 ∧ u 13 = op.plus (t 8) 0 := ⟨rfl,rfl,rfl,rfl⟩

theorem Instruction.baseCall
    (step : Instruction text domain s v w caller pc m site start owner program count addr bytes
      work calls cur fs b bs)
    (code : BaseCode text start base) (route : handler b = 145) :
    ∃ t fuel, WalkCaller domain v w t caller pc m site owner ∧ BaseArgs v t start b ∧
      Link.AtPC text domain s fuel base t m := by
  obtain ⟨_, t, stable, frame, hit⟩ := step.hit
  have ne : b ≠ 0x50 := by rintro rfl; exact (by decide : handler 0x50 ≠ 145) route
  rw [route] at hit
  obtain ⟨mode, rd, upper, lower, machine, _⟩ :=
    stable.fields step.abi ne ((baseRoute b).mp route).2
  have branch := code.mode t
  rw [mode, if_pos step.call.execute] at branch
  have next := hit.then_tail code.exit.image (by decide) branch
  have setup := next.then_tail code.exit.image (by decide) (code.setup rv t)
  have enter := setup.then_tail code.exit.image (by decide) (Replay.direct_call code.call _)
  have inner (op : Alu) : Frame domain w (site+216) (transfer op t start) m := by
    unfold transfer
    iterate 5 refine Frame.write ?_ _ _ (by decide)
    exact frame
  obtain ⟨a0, a1, a2, a3⟩ := values rv t start
  refine ⟨transfer rv t start, _, ⟨step.args, step.call, step.frame, inner rv⟩,
    ⟨?_, rfl, (inner rv).top.trans step.args.sp, ?_, ?_, ?_, ?_⟩, enter⟩
  · obtain ⟨_, _, ready, _⟩ := enter
    exact (inner rv).nested_fits step.args.fits (.refl _) ready
  · exact a0.trans (by rw [machine, show rv.plus (w 10) 0 = w 10 from
      Nat.mod_eq_of_lt (step.args.fits 10)]; exact step.call.machine)
  · exact a1.trans (by rw [rd, show rv.plus (w 12) 0 = w 12 from
      Nat.mod_eq_of_lt (step.args.fits 12)]; exact step.call.reader)
  · rw [a2, upper]
    exact Nat.mod_eq_of_lt (by have := b.toNat_lt; omega)
  rw [a3, lower, show lo b = b.toNat % 16 from Nat.and_two_pow_sub_one_eq_mod _ 4]
  exact Nat.mod_eq_of_lt (by omega)

theorem WalkCaller.baseReturn (saved : WalkCaller domain v w t caller pc m site owner)
    (code : BaseCode text start base)
    (kept : Preserved t u) (hit : Link.AtPC text domain s fuel (start+248) u m) :
    AtStatus text domain s v caller pc m site owner (stepStatus (u 10)) := by
  have jump := hit.then_tail code.exit.image (by decide) (code.back rv u)
  have frame := saved.inner.keep (t := u) (a := m) (fun i _ q => kept i q) (fun _ _ _ => rfl)
  obtain ⟨_, _, same, value, out⟩ := code.exit.packed jump frame
  have held : Restores w _ := fun i _ quiet => same i quiet
  exact ⟨_, _, out, saved.args.restored held out, saved.outer.steady (.ofRestores held),
    saved.call.toExecRegs.after held, value⟩

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
