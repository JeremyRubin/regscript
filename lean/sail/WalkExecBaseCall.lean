import WalkUnaryRoute
import WalkExecDirectReturn
import WalkExecAllOrdinaryFields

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

theorem basePending (route : handler b = 215) : Pending b :=
  by unfold Pending; rw [route]; decide

structure BaseCode (text : List Nat) (start base : Nat) : Prop where
  exit : ScanExit text start
  mode : ∀ w, runSegment (loadLinked text 0) rv 1 (start+215) w =
    if w 8 = 0 then .tail (address (start+268)) w else .tail (address (start+216)) w
  setup : ∀ op t, runSegment (loadLinked text 0) op 3 (start+268) t =
    let u := put (put t 10 (op.plus (t 19) 0)) 11 (op.plus (t 12) 0)
    let u := put u 12 (op.plus (t 16) 0)
    .tail (address (start+271)) u
  call : Replay.callTarget (loadLinked text 0) (start+271) = some (address base)
  back : ∀ op t, runSegment (loadLinked text 0) op 1 (start+273) t =
    .tail (address (start+154)) t

  unary : Unary.Code (loadLinked text 0) start
  flags : ∀ w, runSegment (loadLinked text 0) rv 1 (start+265) w =
    if w 8 = 0 then .tail (address (start+418)) w else .tail (address (start+266)) w
  flagSetup : ∀ op t, runSegment (loadLinked text 0) op 3 (start+418) t =
    let u := put (put t 11 (op.plus (t 12) 0)) 12 (op.plus 0 13)
    .tail (address (start+421)) (put u 10 (op.plus (t 19) 0))
  flagCall : Replay.callTarget (loadLinked text 0) (start+421) = some (address base)
  flagBack : ∀ op t, runSegment (loadLinked text 0) op 1 (start+423) t =
    .tail (address (start+154)) t

structure BaseArgs (v t : Registers) (start : Nat) (b : UInt8) (ret : Nat := 273) : Prop where
  fits : ∀ i, t i < 2^64
  link : t 1 = address (start+ret)
  sp : t 2+112 = v 2
  machine : t 10 = v 10
  reader : t 11 = v 2+10088
  op : t 12 = b.toNat / 16
  dst : t 13 = b.toNat % 16

private def transfer (op : Alu) (t : Registers) (start : Nat) :=
  let u := put (put t 10 (op.plus (t 19) 0)) 11 (op.plus (t 12) 0)
  let u := put u 12 (op.plus (t 16) 0)
  put u 1 (address (start+273))

private theorem values (op : Alu) (t : Registers) (start : Nat) :
    let u := transfer op t start
    u 10 = op.plus (t 19) 0 ∧ u 11 = op.plus (t 12) 0 ∧
    u 12 = op.plus (t 16) 0 ∧ u 13 = t 13 := ⟨rfl,rfl,rfl,rfl⟩

theorem Instruction.baseCall
    (step : Instruction text domain s v w caller pc m site start owner program count addr bytes
      work calls cur fs b bs)
    (code : BaseCode text start base) (route : handler b = 215) :
    ∃ t fuel, WalkCaller domain v w t caller pc m site owner ∧ BaseArgs v t start b ∧
      Link.AtPC text domain s fuel base t m := by
  obtain ⟨_, t, stable, frame, hit⟩ := step.hit
  have ne : b ≠ 0x50 := by rintro rfl; exact (by decide : handler 0x50 ≠ 215) route
  rw [route] at hit
  obtain ⟨mode, rd, upper, lower, machine, _⟩ :=
    stable.fields step.abi ne (by
      intro ext
      rw [handler, if_neg ne, if_pos ext] at route
      contradiction)
  have branch := code.mode t
  rw [mode, if_pos step.call.execute] at branch
  have next := hit.then_tail code.exit.image (by decide) branch
  have setup := next.then_tail code.exit.image (by decide) (code.setup rv t)
  have enter := setup.then_tail code.exit.image (by decide) (Replay.direct_call code.call _)
  have inner (op : Alu) : Frame domain w (site+216) (transfer op t start) m := by
    unfold transfer
    iterate 4 refine Frame.write ?_ _ _ (by decide)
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

theorem WalkCaller.statusJump {ret : Nat} (saved : WalkCaller domain v w t caller pc m site owner)
    (exit : ScanExit text start)
    (jump : runSegment (loadLinked text 0) rv 1 ret u = .tail (address (start+154)) u)
    (kept : Preserved t u) (hit : Link.AtPC text domain s fuel ret u m) :
    AtStatus text domain s v caller pc m site owner (stepStatus (u 10)) := by
  have jump := hit.then_tail exit.image (by decide) jump
  have frame := saved.inner.keep (t := u) (a := m) (fun i _ q => kept i q) (fun _ _ _ => rfl)
  obtain ⟨_, _, same, value, out⟩ := exit.packed jump frame
  have held : Restores w _ := fun i _ quiet => same i quiet
  exact ⟨_, _, out, saved.args.restored held out, saved.outer.steady (.ofRestores held),
    saved.call.toExecRegs.after held, value⟩

theorem WalkCaller.baseReturn (saved : WalkCaller domain v w t caller pc m site owner)
    (code : BaseCode text start base)
    (kept : Preserved t u) (hit : Link.AtPC text domain s fuel (start+273) u m) :
    AtStatus text domain s v caller pc m site owner (stepStatus (u 10)) :=
  saved.statusJump code.exit (code.back rv u) kept hit

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
