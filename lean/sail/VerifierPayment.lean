import VerifierCellWrite
import VerifierPaymentRoute
import VerifierInvoke
import BatchWriteFrame
import WalkExecArgStart

/-! Inlined argument pricing and transfer to rs_write_value. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem batch_payment : Batch.Payment code batchId 3006 := by
  constructor
  · intro op w; rfl
  · intro op w; rfl
  · intro op w; rfl
  · decide +kernel
  · intro w; rfl
  · intro w; rfl

open WalkBatch.Preflight in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem batch_writers : WriteCode text batchId 3006 3018 :=
  ⟨batch_payment, batch_register, cell_layout, cell_select, cell_shadow, cell_resident⟩

open WalkBatch.Preflight ReleaseBatch in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem batch_literals {domain : Nat → Prop} {v w caller : Registers} {s : Cpu} {m : RAM}
    {pc backPC fuel workspace width p len : Nat} {id arity : UInt8}
    {work : CSource.Charge.Work} {calls : UInt32} {bs rest banks : Bytes}
    {values : List Bytes} {st : ReleaseMachine.State} {effects : ReleaseBatch.Effects ReleaseMachine.State}
    (visit : Writer v w) (entry : DequeCaller domain v caller pc)
    (space : ArgSpace domain v workspace width p len)
    (state : ArgState domain v w m workspace width p len id arity work calls bs st)
    (args : Batch.Arguments text domain s batchId w backPC (poolBase v) fuel m (row v id.toNat) arity)
    (read : readArgs banks.length arity.toNat bs = some (values.map Arg.literal, rest))
    (model : LiteralEffects effects) (positive : arity.toNat ≠ 0) (limit : arity.toNat ≤ 15)
    (capacity : width = 520 ∨ ∀ value ∈ values, value.length ≤ width) :
    Link.ThroughMoves text domain
      (ArgPost text domain batchId v w backPC m workspace width p len id arity work calls 0 rest
        (loadArgs effects banks (values.map Arg.literal) 0 st)) s :=
  visit.startLiterals entry space state batch_writers batch_arguments args read model positive
    limit capacity

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
