import WalkExecMoveLiteral
import WalkExecVerifyMemory
import WalkExecCallHeader

/-! The literal selector advances the policy reader before the fee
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

theorem MoveCall.literalMeter (call : MoveCall domain w t (site+214) start b a)
    (frame : WalkCaller domain v w t caller pc a site owner)
    (entry : DequeCaller domain v caller pc)
    (space : MoveSpace domain v (caller 11) program.length bytes.length workspace width)
    (state : ExecutionState domain v a (caller 11) program count 0x1b078 bytes work calls
      (cur.afterId program) fs)
    (head : cur.rest program = 0x15::sel::bs) :
    let p := 0x1b2bc + (sel.toNat-16)
    let span := PolicyOp.Move.spanRAM t (PolicyOp.verifyRAM t cur.len (sel::bs) a) p 1
    let z := PolicyOp.Move.charged t a cur.len (sel::bs) work p 1
    let after := (cur.afterId program).afterId program
    PolicyRead v span a ∧
      ExecutionState domain v span (caller 11) program count 0x1b078 bytes work calls after fs ∧
      ReadStep v z a ∧ WalkSpills v z a ∧
      ExecutionState domain v z (caller 11) program count 0x1b078 bytes
        (bodyCost work 1) calls after fs := by
  intro p span z after
  have := space.room
  have := space.wire
  have := space.rom
  have scratch : PolicySpace domain v (caller 11) program.length 0x1b078 bytes.length :=
    ⟨by omega, fun k lo hi => space.mapped k (by omega) (by omega), by omega, by omega⟩
  -- The policy spills, reader advance and receipt are independent of
  -- the opcode and destination. Reuse the VERIFY memory lemmas by
  -- specializing just those two registers in their input.
  let u := put (put t 12 19) 13 0
  have common : EffectCall v u start 19 := by
    refine ⟨?_, call.resume, call.top.trans frame.args.sp, call.machine.trans frame.call.machine,
      call.reader.trans frame.call.reader, rfl, rfl⟩
    intro i
    unfold u put
    split
    · decide
    split
    · decide
    exact call.fits i
  have saved : ∀ i, (i < PolicyOp.base u+16 ∨ PolicyOp.base u+32 ≤ i) →
      span i = PolicyOp.verifyRAM u cur.len (sel::bs) a i := by
    intro i away
    change i < PolicyOp.base t+16 ∨ PolicyOp.base t+32 ≤ i at away
    unfold span PolicyOp.Move.spanRAM
    rw [store_outside _ _ _ _ _ (by omega), store_outside _ _ _ _ _ (by omega)]
    rfl
  obtain ⟨writes, read⟩ := common.verifyRead entry scratch state (Suspended.rest_after head) saved
  exact ⟨writes, read, common.verifyMeter (next := bodyCost work 1) entry writes read⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight
