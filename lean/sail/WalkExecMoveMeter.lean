import WalkExecMoveSpace
import WalkExecVerifyMemory
import WalkExecCallHeader

/-! The source selector advances the policy reader before the fee
  test. Both returns preserve the walker's spills. -/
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

theorem PackedCall.meter (call : PackedCall domain w t (site+214) (start+357) b 0x15 a)
    (frame : WalkCaller domain v w t caller pc a site owner)
    (entry : DequeCaller domain v caller pc)
    (space : MoveSpace domain v (caller 11) program.length bytes.length workspace width)
    (state : ExecutionState domain v a (caller 11) program count 0x19188 bytes work calls
      (cur.afterId program) fs)
    (head : cur.rest program = 0x15::sel::bs) (p n : Nat) :
    let span := PolicyOp.Move.spanRAM t (PolicyOp.verifyRAM t cur.len (sel::bs) a) p n
    let z := PolicyOp.Move.charged t a cur.len (sel::bs) work p n
    let after := (cur.afterId program).afterId program
    PolicyRead v span a ∧
      ExecutionState domain v span (caller 11) program count 0x19188 bytes work calls after fs ∧
      ReadStep v z a ∧ WalkSpills v z a ∧
      ExecutionState domain v z (caller 11) program count 0x19188 bytes
        (bodyCost work (VM.units n)) calls after fs := by
  intro span z after
  have := space.room
  have := space.wire
  have := space.rom
  have scratch : PolicySpace domain v (caller 11) program.length 0x19188 bytes.length :=
    ⟨by omega, fun k lo hi => space.mapped k (by omega) (by omega), by omega, by omega⟩
  have saved : ∀ i, (i < PolicyOp.base t+16 ∨ PolicyOp.base t+32 ≤ i) →
      span i = PolicyOp.verifyRAM t cur.len (sel::bs) a i := by
    intro i away
    unfold span PolicyOp.Move.spanRAM
    rw [store_outside _ _ _ _ _ (by omega), store_outside _ _ _ _ _ (by omega)]
  obtain ⟨writes, read⟩ := state.verifyRead entry scratch (space.stack entry frame call)
    (call.top.trans frame.args.sp) (call.reader.trans frame.call.reader)
    (Suspended.rest_after head) saved
  exact ⟨writes, read, read.verifyMeter (next := bodyCost work (VM.units n)) entry
    (call.machine.trans frame.call.machine) writes⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight
