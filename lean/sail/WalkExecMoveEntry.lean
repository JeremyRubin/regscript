import WalkExecMoveSpace

/-! Recover the policy reader and live execution state after reading
  a packed kind byte. The next operand is still unread. -/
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

structure PolicyInputs (domain : Nat → Prop) (t : Registers) (m : RAM)
    (p len romSize : Nat) (bs : List UInt8) : Prop where
  header : Mapped domain 24 (t 11)
  above : t 2 ≤ t 11
  below : t 11+24 ≤ t 10
  wire : Mapped domain len p
  input : OperandReader (t 11) p len m bs
  apart : p+len ≤ PolicyOp.base t ∨ t 2 ≤ p
  rom : 0x1b078+romSize ≤ PolicyOp.base t-64 ∨ t 10+360 ≤ 0x1b078

theorem Instruction.afterKind {kind : UInt8}
    (step : Instruction text domain s v w caller pc m site start owner program count 0x1b078 bytes
      work calls cur fs b (kind::bs))
    (entry : DequeCaller domain v caller pc)
    (space : MoveSpace domain v (caller 11) program.length bytes.length workspace width)
    (head : cur.rest program = kind::bs)
    (abi : Caller domain w (site+214) (caller 11+cur.first) cur.len)
    (same : Outside w a m)
    (data : OperandReader (w 12) (caller 11+cur.first) cur.len a bs)
    (inner : Frame domain w (site+214) t a) (machine : t 10 = w 10) (reader : t 11 = w 12) :
    WalkCaller domain v w t caller pc a site owner ∧ VisitWrites v a m ∧
    ExecutionState domain v a (caller 11) program count 0x1b078 bytes work calls
      (cur.afterId program) fs ∧
    PolicyInputs domain t a (caller 11+cur.first) cur.len bytes.length bs := by
  have := step.args.sp
  have := step.call.reader
  have writes : VisitWrites v a m := fun k sp pos => same k (by omega) (by omega)
  have frame : WalkCaller domain v w t caller pc a site owner :=
    ⟨step.args, step.call,
      step.frame.keepSpills (fun k lo hi => writes k (by omega) (by omega)), inner⟩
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
  have := machine.trans step.call.machine
  have := entry.top
  have := entry.high
  have := entry.machine
  have := driver.bounds.2
  have := inner.top
  have := space.room
  have := space.wire
  have := space.rom
  rw [← reader] at data
  exact ⟨frame, writes, state, by rw [reader]; exact abi.header, by omega, by omega,
    abi.program, data, by unfold PolicyOp.base; omega, by unfold PolicyOp.base; omega⟩

theorem Instruction.moveCall
    (step : Instruction text domain s v w caller pc m site start owner program count 0x1b078 bytes
      work calls cur fs b (0x15::sel::bs))
    (code : MoveCode text start byte policy)
    (entry : DequeCaller domain v caller pc)
    (space : MoveSpace domain v (caller 11) program.length bytes.length workspace width)
    (head : cur.rest program = 0x15::sel::bs) (family : b.toNat / 16 = 11) :
    ∃ k t a, WalkCaller domain v w t caller pc a site owner ∧
      PackedCall domain w t (site+214) (start+538) b 0x15 a ∧ VisitWrites v a m ∧
      ExecutionState domain v a (caller 11) program count 0x1b078 bytes work calls
        (cur.afterId program) fs ∧
      PolicyInputs domain t a (caller 11+cur.first) cur.len bytes.length (sel::bs) ∧
      Link.AtPC text domain s k policy t a := by
  obtain ⟨abi, input⟩ := step.call.active step.args entry step.state.driver
  rw [head] at input
  obtain ⟨a, same, data, selected⟩ := code.readKind step.hit abi input family
    (by unfold poolBase; omega)
  rw [show PackedPolicy.target 0x15 = 564 by decide +kernel] at selected
  obtain ⟨_, t, call, hit⟩ := code.transfer selected abi step.call.execute
  obtain ⟨frame, writes, state, args⟩ := step.afterKind entry space head abi same data
    call.toFrame call.machine call.reader
  exact ⟨_, t, a, frame, call, writes, state, args, hit⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight
