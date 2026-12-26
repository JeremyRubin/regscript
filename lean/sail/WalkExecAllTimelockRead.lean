import ExecPolicyTimelockRead
import WalkExecAllBaseSource
import WalkExecAllEffect
import WalkExecAllPairRead
import WalkExecAllPolicyWrite

/-! Timelocks read one selector from the effect frame. Rejection
  returns through the verifier's frame. A valid source leaves the
  reader at the next opcode before inspecting the amount. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 300000

open ReleaseBatch ReleaseControl Verifier CSource.Charge

variable {e : Main} {k : Scope} {st : State} {s : Cpu} {w : Registers}
  {a z : RAM} {lengths storage slots pos cursor : Nat} {b kind sel : UInt8}
  {work : Work} {calls : UInt32} {rest : Bytes} {site : BatchId.Site} {sites : BaseSites}
  {policy take reader writer cell : Nat}

theorem BaseHandler.timelockRead
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (code : PolicyOp.Timelock.ReadCode e.text e.bytes e.addr policy sites.operand)
    (which : kind = 17 ∨ kind = 18 ∨ kind = 28 ∨ kind = 29)
    (paid : Paid e (invariant e (Cells e lengths storage)) k pos b
      ([sel] ++ rest) st s a z work calls cursor w)
    (initial : EffectEntry e policy k pos b kind ([sel] ++ rest) s w z
      (Batch.unitCost work) (calls+1)) :
    match SourceOp.value st.registers st.banks k.ids.head? sel with
    | none => e.result none s
    | some xs => ∃ t m u fuel p,
      WalkCaller e.domain e.v w t e.caller e.pc z e.site e.owner ∧
      EffectCall e.v t e.start kind ∧ WalkSpills e.v m z ∧ ReadStep e.v m a ∧
      WriteState e lengths storage k (pos+1+1) rest (dispatchState st) m
        (Batch.unitCost work) (calls+1) cursor ∧
      PolicyOp.Active e.domain t u (e.start+430) m ∧
      PolicyOp.VerifyMachine e.domain t m (Batch.unitCost work) ∧
      PolicyOp.Pair.Span e.domain t m 16 p xs ∧ PolicyOp.Pair.Retained t p xs ∧
      Link.AtPC e.text e.domain s fuel (policy+91) u m := by
  obtain ⟨_, _, _, t, caller, call, stack, state, input, hit⟩ := initial
  have entry := handler.ctrl.entry
  have machine := call.verifyMachine entry state.budget
  have ordinal := (paid.writes.ordinal entry).trans (paid.before.walk.2.ordinal paid.before.idle)
  have op : t 12 = 17 ∨ t 12 = 18 ∨ t 12 = 28 ∨ t 12 = 29 := by
    rw [call.op]
    rcases which with rfl | rfl | rfl | rfl <;> decide
  have := input.rom
  have := machine.above
  have original := state
  rw [handler.origin] at state code
  obtain ⟨m, scratch, result⟩ := code.run handler.move.move.reader handler.move.move.entry
    handler.move.image hit stack op machine input.header input.above input.below input.wire
    (sel := sel) (bs := rest) input.input input.apart state.rom.toRodata (by omega)
    (x := SourceOp.value st.registers st.banks k.ids.head? sel)
    (paid.data.2.resolveSpan handler.ctrl handler.move handler.access handler.space handler.arena
      handler.gap handler.endPtr handler.rom paid.writes.control.range ordinal call.sp call.reader
      call.machine state (by decide))
  have held := pairScratch call.sp call.reader scratch
  have step : ReadStep e.v m z := fun i area pos _ => held i (by omega) pos
  have read : ReadStep e.v m a := fun i area pos fee =>
    (step i area pos fee).trans (paid.writes i (by omega) pos fee)
  cases value : SourceOp.value st.registers st.banks k.ids.head? sel <;> rw [value] at result
  · exact paid.policyReject handler.control step
      (caller.verifyStatus handler.control.effect held.spills result)
  obtain ⟨fuel, u, p, active, budget, tail, span, kept, next⟩ := result
  refine ⟨t, m, u, fuel, p, caller, call, held.spills, read, ?_, active, budget, span, kept, next⟩
  have free : bodyCost (Batch.unitCost work) 0 = Batch.unitCost work := by simp [bodyCost]
  have position := tail.pos
  rw [call.reader, show e.v 2+10088+16 = e.v 2+10104 by omega] at position
  have ready := paid.writeState (args := [sel]) (rest := rest) entry handler.space handler.arena
    (Nat.zero_le _) read (by
      rw [free]
      apply readArgs (args := [sel]) (rest := rest) original entry handler.origin handler.space step
        (state.budget.keep (fun i lo _ => held.field entry i lo))
      rw [position]
      simp only [Scope.reader, List.length_append, List.length_cons, List.length_nil]
      omega)
  rw [free] at ready
  exact ready

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
