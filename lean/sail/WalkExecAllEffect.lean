import WalkExecAllFlags
import WalkExecAllOrdinarySteps

/-! The effect mask selects a kind in read-only memory. The policy call
  starts with all operand bytes still in the paid reader, including for
  effects with variable-length frames. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl Verifier CSource.Charge

variable {e : Main} {k : Scope} {pos cursor : Nat} {b kind : UInt8} {bs args rest : Bytes}
  {s : Cpu} {a z : RAM} {w : Registers} {work : Work} {calls : UInt32}
  {st : State} {inv : DataInvariant} {policy take reader : Nat} {l : BatchId.Site}
  {effects : ReleaseControl.Effects State} {defs : List Routine} {data : Payload}

def EffectEntry (e : Main) (policy : Nat) (k : Scope) (pos : Nat)
    (b kind : UInt8) (bs : Bytes) (s : Cpu) (w : Registers) (m : RAM)
    (work : Work) (calls : UInt32) :=
  let cur := k.reader e.dir (pos+1) bs
  handler b = 226 ∧ ReleaseEffectFields.kind b = some kind ∧
  ∃ fuel t, WalkCaller e.domain e.v w t e.caller e.pc m e.site e.owner ∧
    EffectCall e.v t e.start kind ∧ PolicyOp.Stack e.domain t (e.start+538) ∧
    ExecutionState e.domain e.v m (e.caller 11) e.program e.dir.routines.length
      e.addr e.bytes work calls cur [] ∧
    PolicyInputs e.domain t m (e.caller 11+cur.first) cur.len e.bytes.length bs ∧
    Link.AtPC e.text e.domain s fuel policy t m

theorem Paid.enterEffect
    (paid : Paid e inv k pos b bs st s a z work calls cursor w)
    (code : ControlCode e.text e.bytes e.addr e.site e.start l policy take reader)
    (entry : DequeCaller e.domain e.v e.caller e.pc)
    (space : MoveSpace e.domain e.v (e.caller 11) e.program.length e.bytes.length e.workspace e.width)
    (family : Effect.handles b) (assigned : ReleaseEffectFields.kind b = some kind) :
    EffectEntry e policy k pos b kind bs s w z (Batch.unitCost work) (calls+1) := by
  obtain ⟨t, fuel, saved, call, hit⟩ := paid.op.policyCall code.layout code.effect family assigned
  have state := paid.op.state
  have head := Suspended.rest_after paid.before.head
  rw [Scope.afterByte paid.before.head] at state head
  obtain ⟨abi, input⟩ := paid.op.call.active paid.op.args entry state.driver
  have rd : t 11 = w 12 := call.reader.trans paid.op.call.reader.symm
  rw [head, ← rd] at input
  have := call.sp
  have := call.machine
  have := call.reader
  have := entry.top
  have := entry.high
  have := entry.machine
  have := state.driver.bounds.2
  have := space.wire
  have := space.rom
  exact ⟨effectRoute family, assigned, fuel, t, saved, call, call.stack entry space.toPolicySpace,
    state, ⟨by rw [rd]; exact abi.header, by omega, by omega, abi.program, input,
      by unfold PolicyOp.base; omega, by unfold PolicyOp.base; omega⟩, hit⟩

def EffectBody (e : Main) (data : Payload) (effects : ReleaseControl.Effects State)
    (defs : List Routine) (policy : Nat) (k : Scope) (pos : Nat) (b kind : UInt8)
    (args rest : Bytes) :=
  ∀ {st s a z work calls cursor w},
    Paid e (invariant e data) k pos b (args ++ rest) st s a z work calls cursor w →
    EffectEntry e policy k pos b kind (args ++ rest) s w z (Batch.unitCost work) (calls+1) →
    Run (e.model (invariant e data) effects defs) s
      (effects.ordinary k.ids pos b args (dispatchState st))
      (e.live (invariant e data) k (pos+1+args.length) rest)

theorem EffectBody.step (body : EffectBody e data effects defs policy k pos b kind args rest)
    (code : ControlCode e.text e.bytes e.addr e.site e.start l policy take reader)
    (entry : DequeCaller e.domain e.v e.caller e.pc)
    (space : MoveSpace e.domain e.v (e.caller 11) e.program.length e.bytes.length e.workspace e.width)
    (family : Effect.handles b) (assigned : ReleaseEffectFields.kind b = some kind) :
    OrdinaryStep e data effects defs k pos b args rest := by
  intro st s a z work calls cursor w paid
  exact body paid (paid.enterEffect code entry space family assigned)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
