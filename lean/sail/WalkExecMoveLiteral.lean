import WalkExecMoveSpace

/-! From a funded packed header to either MOVE policy return.
  The execution state at policy entry records the consumed kind,
  with the literal selector still at the reader's current position. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

variable {domain : Nat → Prop} {s : Cpu} {v w t : Registers} {m a : RAM}
  {text : List Nat} {pc p len start byte policy fuel d : Nat} {b : UInt8} {bs : List UInt8}

open CSource.Charge
variable {caller : Registers} {bytes : List Nat} {site owner count workspace slots width : Nat}
  {origin size romSize operand source writer cell : Nat} {program : List UInt8} {work : Work}
  {calls : UInt32} {cur : Suspended} {fs : List Suspended} {sel : UInt8}

def MoveResult (text : List Nat) (domain : Nat → Prop) (s : Cpu) (t : Registers)
    (start : Nat) (a : RAM) (len workspace width : Nat) (work : Work)
    (sel : UInt8) (bs : List UInt8) :=
  let i := sel.toNat-16
  if work.remaining.toNat = 0 then
    PolicyOp.Answer text domain s t (start+538)
      (PolicyOp.Move.spanRAM t (PolicyOp.verifyRAM t len (sel::bs) a) (0x1b2bc + i) 1) false
  else ∃ u : Registers, u 2 = PolicyOp.base t ∧
    let z := PolicyOp.Move.charged t a len (sel::bs) work (0x1b2bc + i) 1
    let final := CellWrite.residentRAM (CellWrite.saved u z) workspace width (t 13) (0x1b2bc + i) 1
    Link.ThroughMoves text domain (PolicyOp.Move.Copied text domain t (start+538) final
      (workspace+2016+2*t 13) (CellWrite.residentPtr workspace width (t 13)) [i.toUInt8]) s

theorem Instruction.moveLiteral
    (step : Instruction text domain s v w caller pc m site start owner program count 0x1b078 bytes
      work calls cur fs b (0x15::sel::bs))
    (code : MoveCode text start byte policy)
    (linked : PolicyOp.Move.Linked text bytes policy operand source writer cell)
    (entry : DequeCaller domain v caller pc)
    (space : MoveSpace domain v (caller 11) program.length bytes.length workspace width)
    (arena : ArenaSpace domain v workspace slots width)
    (fields : RegisterFields v m workspace width)
    (head : cur.rest program = 0x15::sel::bs)
    (family : b.toNat / 16 = 11) (small : b.toNat % 16 < 15)
    (ordinary : ordinarySlot v m (b.toNat % 16))
    (lo : 16 ≤ sel.toNat) (hi : sel.toNat < 32) :
    ∃ t a, WalkCaller domain v w t caller pc a site owner ∧
      MoveCall domain w t (site+214) start b a ∧ VisitWrites v a m ∧
      ExecutionState domain v a (caller 11) program count 0x1b078 bytes work calls
        (cur.afterId program) fs ∧
      OperandReader (t 11) (caller 11+cur.first) cur.len a (sel::bs) ∧
      PolicyOp.Stack domain t (start+538) ∧
      MoveResult text domain s t start a cur.len workspace width work sel bs := by
  obtain ⟨abi, input⟩ := step.call.active step.args entry step.state.driver
  rw [head] at input
  obtain ⟨_, t, a, same, data, call, hit⟩ := code.readKind step.hit abi step.call.execute
    input family (by unfold poolBase; omega)
  have := step.args.sp
  have := step.call.reader
  have writes : VisitWrites v a m := fun k sp pos => same k (by omega) (by omega)
  have frame : WalkCaller domain v w t caller pc a site owner :=
    ⟨step.args, step.call,
      step.frame.keepSpills (fun k lo hi => writes k (by omega) (by omega)), call.toFrame⟩
  have driver := step.state.driver
  have pos : readLE a 8 (v 2+10104) = (cur.afterId program).pos := by
    have length : (cur.rest program).length = cur.len-cur.pos :=
      CSource.Reader.unread_length (driver.data.source driver.bounds).live
    have := driver.bounds.1
    have read := data.pos
    rw [step.call.reader, show v 2+10088+16 = v 2+10104 by omega] at read
    rw [read]
    simp only [Suspended.afterId, head, List.length_cons] at length ⊢
    omega
  have state := step.state.driven entry writes.driver
    (driver.afterId entry writes (writes.stack driver.stack) pos)
  have stack := space.stack entry frame call
  have machine := call.verifyMachine entry frame state.budget
  have resident := space.resident entry frame call arena fields writes
  rw [← call.reader] at data
  have := call.reader
  have := call.machine.trans step.call.machine
  have := entry.top
  have := entry.high
  have := entry.machine
  have := driver.bounds.2
  have := stack.top
  have := call.top
  have := space.room
  have := space.wire
  have := space.rom
  exact ⟨t, a, frame, call, writes, state, data, stack,
    linked.literal hit stack call.kind machine (by rw [call.reader]; exact abi.header)
      (by omega) (by omega) abi.program data (by omega) state.rom.toRodata (by omega)
      lo hi resident (by rw [call.dst]; exact small) (by rw [call.dst]; exact ordinary)⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight
