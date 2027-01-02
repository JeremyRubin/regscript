import WalkExecPackedDispatch
import WalkExecMoveEntry
import WalkExecRepeatRead

/-! Lift the kind switch to the execution cursor. The handler receives
  the reader just past the kind. All four return addresses rejoin the
  same outcome test. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

variable {domain : Nat → Prop} {s : Cpu} {v w t : Registers} {m : RAM} {text : List Nat}
  {pc start byte policy slice product bank fuel : Nat} {b kind : UInt8} {bs : List UInt8}

open CSource.Charge

variable {caller u : Registers} {bytes : List Nat} {site owner count workspace width : Nat}
  {program : List UInt8} {work : Work} {calls : UInt32} {cur : Suspended} {fs : List Suspended}

theorem Instruction.packedCall
    (step : Instruction text domain s v w caller pc m site start owner program count 0x1bca0 bytes
      work calls cur fs b (kind::bs))
    (code : PackedCode text start byte policy slice product bank)
    (entry : DequeCaller domain v caller pc)
    (space : MoveSpace domain v (caller 11) program.length bytes.length workspace width)
    (head : cur.rest program = kind::bs) (family : b.toNat / 16 = 11)
    (normal : PackedPolicy.target kind ≠ 154) (canonical : overlong kind bs = false) :
    let route := PackedPolicy.target kind
    ∃ a, VisitWrites v a m ∧
      if route = 565 ∧ b.toNat % 16 = 15 then AtStatus text domain s v caller pc a site owner 0
      else ∃ k t, WalkCaller domain v w t caller pc a site owner ∧
        PackedCall domain w t (site+216) (packedResume start route) b kind a ∧
        ExecutionState domain v a (caller 11) program count 0x1bca0 bytes work calls
          (cur.afterId program) fs ∧
        PolicyInputs domain t a (caller 11+cur.first) cur.len bytes.length bs ∧
        Link.AtPC text domain s k (packedHandler policy slice product bank route) t a := by
  obtain ⟨abi, input⟩ := step.call.active step.args entry step.state.driver
  rw [head] at input
  obtain ⟨a, same, data, result⟩ := code.dispatch step.hit abi step.call.execute input family normal canonical
  have := step.args.sp
  have := step.call.reader
  have writes : VisitWrites v a m := fun i sp pos => same i (by omega) (by omega)
  refine ⟨a, writes, ?_⟩
  unfold PackedDispatch at result
  split
  · rename_i reject
    rw [if_pos reject] at result
    exact step.status (fun i lo _ => writes i (by omega) (by omega)) result
  rename_i ok
  rw [if_neg ok] at result
  obtain ⟨k, t, call, hit⟩ := result
  obtain ⟨frame, _, state, args⟩ := step.afterKind entry space head abi same data
    call.toFrame call.machine call.reader
  exact ⟨k, t, frame, call, state, args, hit⟩

theorem Instruction.overlongReject
    (step : Instruction text domain s v w caller pc m site start owner program count 0x1bca0 bytes
      work calls cur fs b (36::bs))
    (code : PackedCode text start byte policy slice product bank)
    (entry : DequeCaller domain v caller pc)
    (head : cur.rest program = 36::bs) (family : b.toNat/16 = 11)
    (bad : overlong 36 bs = true) :
    ∃ a, VisitWrites v a m ∧ AtStatus text domain s v caller pc a site owner 0 := by
  obtain ⟨abi, input⟩ := step.call.active step.args entry step.state.driver
  rw [head] at input
  obtain ⟨a, same, data, selected⟩ := code.shared.readKind step.hit abi input family
    (by decide +kernel)
  rw [show PackedPolicy.target 36 = 621 by decide +kernel] at selected
  have result := code.shared.transfer selected abi step.call.execute data
  rw [if_pos bad] at result
  have := step.args.sp
  have := step.call.reader
  have writes : VisitWrites v a m := fun i sp pos => same i (by omega) (by omega)
  exact ⟨a, writes, step.status (fun i lo _ => writes i (by omega) (by omega)) result⟩

theorem WalkCaller.packedReturn {route : Nat}
    (saved : WalkCaller domain v w t caller pc m site owner)
    (code : PackedCode text start byte policy slice product bank)
    (kept : Preserved t u) (hit : Link.AtPC text domain s fuel (packedResume start route) u m) :
    AtStatus text domain s v caller pc m site owner (stepStatus (u 10)) := by
  have exit := code.shared.exit
  have jump := hit.then_tail exit.image (by decide) (code.back route rv u)
  have frame := saved.inner.keep (t := u) (a := m) (fun i _ q => kept i q) (fun _ _ _ => rfl)
  obtain ⟨_, _, same, value, out⟩ := exit.packed jump frame
  have held : Restores w _ := fun i _ quiet => same i quiet
  exact ⟨_, _, out, saved.args.restored held out, saved.outer.steady (.ofRestores held),
    saved.call.toExecRegs.after held, value⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight
