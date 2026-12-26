import ExecPolicyCurveRead
import WalkExecAllCurveReadFrame
import WalkExecAllEffect
import WalkExecAllBaseSource
import WalkExecAllPolicyWrite

/-! The effect dispatcher passes the whole framed descriptor to LOADCURVE.
  The width read advances the reader by one. Both continuations retain
  the descriptor and the original caller's stack. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 300000

open ReleaseBatch ReleaseControl Verifier CSource.Charge

variable {e : Main} {k : Scope} {st : State} {s : Cpu} {w : Registers}
  {a z : RAM} {lengths storage slots pos cursor : Nat} {b : UInt8}
  {work : Work} {calls : UInt32} {args rest : Bytes} {site : BatchId.Site} {sites : BaseSites}
  {policy take reader writer cell : Nat}

theorem BaseHandler.curveRead
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (code : PolicyOp.Curve.ReadCode e.text e.bytes e.addr policy sites.byte)
    (nonnull : e.caller 11 ≠ 0)
    (framed : ReleaseEffectFields.frame 35 (args ++ rest) = some (.op args rest))
    (paid : Paid e (invariant e (Cells e lengths storage)) k pos b
      (args ++ rest) st s a z work calls cursor w)
    (initial : EffectEntry e policy k pos b 35 (args ++ rest) s w z
      (Batch.unitCost work) (calls+1)) :
    ∃ width fields, args = width::fields ∧ CurveFields width fields ∧
      if 66 < width.toNat then e.result none s
      else
        let p := e.caller 11+(e.activation.origin e.dir)
        let len := pos+1+(args++rest).length
        ∃ t m u fuel,
          WalkCaller e.domain e.v w t e.caller e.pc m e.site e.owner ∧
          EffectCall e.v t e.start 35 ∧ PolicyRead e.v m z ∧
          PolicyOp.Curve.Live e.domain t u (e.start+430) m ∧
          PolicyOp.VerifyMachine e.domain t m (Batch.unitCost work) ∧
          PolicyInputs e.domain t m p len e.bytes.length (fields++rest) ∧
          p ≠ 0 ∧ p+len < 2^64 ∧ (p+len ≤ t 10 ∨ t 10+352 ≤ p) ∧
          u 9 = len-(width::(fields++rest)).length ∧ u 10 = width.toNat ∧
          readLE m 1 (PolicyOp.base t+560) = width.toNat ∧
          SourceOp.Borrow e.domain m (p+(len-(width::(fields++rest)).length)) (width::fields) ∧
          Link.AtPC e.text e.domain s fuel (if width = 0 then policy+701 else policy+372) u m := by
  obtain ⟨width, fields, rfl, shape⟩ := curveFields framed
  refine ⟨width, fields, rfl, shape, ?_⟩
  obtain ⟨_, _, fuel, t, caller, call, stack, state, inputs, hit⟩ := initial
  have entry := handler.ctrl.entry
  have machine := call.verifyMachine entry state.budget
  have := state.driver.data.bytes.range
  have := state.outside.2
  have bound := state.driver.bounds.2
  simp only [Scope.reader] at bound inputs
  have := inputs.rom
  have := machine.above
  have := call.machine
  have := stack.top
  have run := code.run (width := width) (fields := fields) (rest := rest)
    handler.move.move.entry handler.links.leaf hit stack call.op
    inputs.header inputs.above inputs.wire inputs.input (by omega) inputs.apart state.rom.toRodata
    (by rw [handler.origin]; omega)
  let len := pos+1+((width::fields)++rest).length
  let m := PolicyOp.Curve.widthRAM t z len width (fields++rest)
  have held : PolicyRead e.v m z := pairScratch call.sp call.reader (PolicyOp.Curve.widthRAM.keep stack)
  dsimp only at run
  split
  · rename_i large
    rw [if_pos large] at run
    exact paid.policyReject handler.control
      (fun i area current _ => held i (by omega) current)
      (caller.verifyStatus handler.control.effect held.spills run)
  rename_i small
  rw [if_neg small] at run
  obtain ⟨n, u, live, start, reg, stored, tail, span, next⟩ := run
  exact ⟨t, m, u, n, caller.keep held.spills, call, held, live,
    machine.keep (fun i lo _ => held.field entry i (by omega)),
    ⟨inputs.header, inputs.above, inputs.below, inputs.wire, tail, inputs.apart, inputs.rom⟩,
    by omega, by omega, by omega, start, reg, stored, span, next⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
