import WalkExecAllFlags
import WalkExecAllOrdinarySteps
import WalkExecConstantID

/-! The literal path leaves its CompactSize length unread for policy.
  An assigned string ID reaches the four-unit debit with both bytes
  consumed and the next instruction still unread. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl Verifier CSource.Charge

variable {e : Main} {k : Scope} {pos cursor policy : Nat} {b : UInt8} {args rest : Bytes}
  {s : Cpu} {a z m : RAM} {w : Registers} {work : Work} {calls : UInt32}
  {st : State} {inv : DataInvariant} {effects : ReleaseControl.Effects State}
  {defs : List Routine} {data : Payload}

inductive ConstantEntry (e : Main) (policy : Nat) (k : Scope) (pos : Nat) (b : UInt8)
    (rest : Bytes) (s : Cpu) (w : Registers) (z : RAM) (work : Work) (calls : UInt32) :
    Bytes → Prop where
  | literal {tag tail fuel t} (plain : tag ≠ (255 : UInt8))
      (saved : WalkCaller e.domain e.v w t e.caller e.pc z e.site e.owner)
      (call : PackedCall e.domain w t (e.site+214) (e.start+538) b 0 z)
      (state : ExecutionState e.domain e.v z (e.caller 11) e.program e.dir.routines.length
        e.addr e.bytes work calls (k.reader e.activation e.dir (pos+1) (tag::(tail ++ rest))) e.activation.stack)
      (inputs : PolicyInputs e.domain t z (e.caller 11+(e.activation.origin e.dir))
        (pos+1+(tag::(tail ++ rest)).length) e.bytes.length (tag::(tail ++ rest)))
      (hit : Link.AtPC e.text e.domain s fuel policy t z) :
      ConstantEntry e policy k pos b rest s w z work calls (tag::tail)
  | special {id : UInt8} {m fuel t} (valid : id.toNat ≤ ReleaseConstantFields.lastID)
      (writes : VisitWrites e.v m z)
      (saved : WalkCaller e.domain e.v w t e.caller e.pc m e.site e.owner)
      (dst : t 8 = lo b) (machine : t 18 = e.v 10) (index : t 12 = id.toNat)
      (state : ExecutionState e.domain e.v m (e.caller 11) e.program e.dir.routines.length
        e.addr e.bytes work calls (k.reader e.activation e.dir (pos+3) rest) e.activation.stack)
      (hit : Link.AtPC e.text e.domain s fuel (e.start+422) t m) :
      ConstantEntry e policy k pos b rest s w z work calls [255,id]

private theorem Paid.constantState {id : UInt8}
    (paid : Paid e inv k pos b (255::id::rest) st s a z work calls cursor w)
    (entry : DequeCaller e.domain e.v e.caller e.pc) (writes : VisitWrites e.v m z)
    (input : OperandReader (w 12) (e.caller 11+(e.activation.origin e.dir))
      (pos+1+(255::id::rest).length) m rest) :
    ExecutionState e.domain e.v m (e.caller 11) e.program e.dir.routines.length
      e.addr e.bytes (Batch.unitCost work) (calls+1) (k.reader e.activation e.dir (pos+3) rest) e.activation.stack := by
  have state := paid.op.state
  rw [Scope.afterByte paid.before.head] at state
  have size : pos+1+(255::id::rest).length = pos+3+rest.length := by simp; omega
  rw [paid.op.call.reader, size] at input
  have endPC := state.driver.bounds.2
  simp only [Scope.reader, size] at endPC
  apply state.driven entry writes.driver
  exact ⟨state.driver.data.keep entry writes.driver, writes.stack state.driver.stack,
    ⟨input.data, input.size, by simpa [Scope.reader] using input.pos⟩,
    (read_same _ _ (fun k lo hi => writes k (by omega) (by omega))).trans state.driver.depth,
    ⟨Nat.le_add_right _ _, endPC⟩, state.driver.valid⟩

theorem Paid.enterConstant
    (paid : Paid e inv k pos b (args ++ rest) st s a z work calls cursor w)
    (code : ConstantCode e.text e.start policy)
    (entry : DequeCaller e.domain e.v e.caller e.pc)
    (space : MoveSpace e.domain e.v (e.caller 11) e.program.length e.bytes.length e.workspace e.width)
    (route : handler b = 78) (family : b.toNat / 16 = 2)
    (shape : ReleaseConstantFields.Shape args) :
    ConstantEntry e policy k pos b rest s w z (Batch.unitCost work) (calls+1) args := by
  have state := paid.op.state
  have head := Suspended.rest_after paid.before.head
  have first := paid.op.hit
  rw [Scope.afterByte paid.before.head] at state head first
  obtain ⟨caller, input⟩ := paid.op.call.active paid.op.args entry state.driver
  rw [head] at input
  have pool : poolBase e.v ≠ 0 := by unfold poolBase; omega
  cases shape with
  | constant tag tail plain =>
    obtain ⟨_, _, live, hit⟩ := code.peek (pos := pos) first caller input pool
      paid.op.call.execute route family rfl
    rw [if_neg plain] at hit
    obtain ⟨_, t, call, entered⟩ := code.plain caller live hit
    have saved : WalkCaller e.domain e.v w t e.caller e.pc z e.site e.owner :=
      ⟨paid.op.args, paid.op.call, paid.op.frame, call.toFrame⟩
    refine .literal plain saved call state ?_ entered
    have := paid.op.args.sp
    have := call.top
    have := call.machine.trans paid.op.call.machine
    have := call.reader.trans paid.op.call.reader
    have := entry.top
    have := entry.high
    have := entry.machine
    have bound := state.driver.bounds.2
    simp only [Scope.reader, List.cons_append] at bound
    have := space.wire
    have := space.rom
    rw [← call.reader] at input
    exact ⟨by rw [call.reader]; exact caller.header, by omega, by omega, caller.program, input,
      by unfold PolicyOp.base; omega, by unfold PolicyOp.base; omega⟩
  | special id valid =>
    obtain ⟨_, _, live, hit⟩ := code.peek (pos := pos) first caller input pool
      paid.op.call.execute route family rfl
    rw [if_pos rfl] at hit
    obtain ⟨m, same, data, _, _, frame, dst, machine, index, guard⟩ := code.escaped caller
      live hit input (by simp [Scope.reader]; omega) valid
    have := paid.op.args.sp
    have := paid.op.call.reader
    have writes : VisitWrites e.v m z := fun k sp pos => same k (by omega) (by omega)
    exact .special valid writes ⟨paid.op.args, paid.op.call, paid.op.frame.keepSpills
      (fun k lo hi => writes k (by omega) (by omega)), frame⟩ dst
      (machine.trans paid.op.call.machine) index (paid.constantState entry writes data) guard

def ConstantBody (e : Main) (data : Payload) (effects : ReleaseControl.Effects State)
    (defs : List Routine) (policy : Nat) (k : Scope) (pos : Nat) (b : UInt8)
    (args rest : Bytes) :=
  ∀ {st s a z work calls cursor w},
    Paid e (invariant e data) k pos b (args ++ rest) st s a z work calls cursor w →
    ConstantEntry e policy k pos b rest s w z (Batch.unitCost work) (calls+1) args →
    Run (e.model (invariant e data) effects defs) s
      (effects.ordinary k.ids pos b args (dispatchState st))
      (e.live (invariant e data) k (pos+1+args.length) rest)

theorem ConstantBody.step (body : ConstantBody e data effects defs policy k pos b args rest)
    (code : ConstantCode e.text e.start policy)
    (entry : DequeCaller e.domain e.v e.caller e.pc)
    (space : MoveSpace e.domain e.v (e.caller 11) e.program.length e.bytes.length e.workspace e.width)
    (route : handler b = 78) (family : b.toNat / 16 = 2)
    (shape : ReleaseConstantFields.Shape args) :
    OrdinaryStep e data effects defs k pos b args rest := by
  intro st s a z work calls cursor w paid
  exact body paid (paid.enterConstant code entry space route family shape)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
