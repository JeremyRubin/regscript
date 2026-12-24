import VerifierInvoke
import BatchWriteFrame
import WalkExecArgStart

/-! Inlined argument pricing and transfer to rs_write_value. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem batch_payment : Batch.Payment code batchId 4027 := by
  constructor
  · intro op w; rfl
  · intro op w; rfl
  · intro op w; rfl
  · decide +kernel
  · intro w; rfl
  · intro w; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem batch_register : Batch.RegisterPath code 4027 4435 := by
  constructor
  · intro op w; rfl
  · intro op w; rfl
  · intro op w; rfl
  · decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem cell_layout : CellWrite.Layout code 4435 := by
  constructor
  · intro op w; rfl
  · intro op w; rfl
  · intro op w; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem cell_select : CellWrite.Select code 4435 := by
  constructor <;> intro op w <;> rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem cell_shadow : CellWrite.ShadowCode code 4435 := by
  constructor
  · intro op w; rfl
  · intro op w; rfl
  · intro op w; rfl
  · decide +kernel
  · intro op w; rfl
  · intro op w; rfl
  · intro op w; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem write_shadow {domain : Nat → Prop} {v : Registers} {s : Cpu} {m : RAM}
    {pc fuel machine d index p n mask shadow dirty : Nat}
    (hit : Link.AtPC text domain s fuel 4435 v m)
    (args : CellWrite.Request domain v pc m machine d index p n mask)
    (data : CellWrite.Shadow domain v m machine d shadow dirty)
    (source : n ≠ 0 → CellWrite.Region domain v p n) (preserve : 2 ^ index &&& mask ≠ 0) :
    Link.ThroughMoves text domain
      (CellWrite.Wrote text domain v pc
        (CellWrite.shadowRAM (CellWrite.saved v m) d shadow index p n dirty)) s :=
  cell_shadow.run cell_layout cell_select verifier_image hit args data source preserve

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem cell_resident : CellWrite.ResidentCode code 4435 := by
  constructor
  · intro op w; rfl
  · intro op w; rfl
  · intro op w; rfl
  · intro op w; rfl
  · intro op w; rfl
  · intro op w; rfl
  · intro op w; rfl
  · decide +kernel
  · intro op w; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem write_resident {domain : Nat → Prop} {v : Registers} {s : Cpu} {m : RAM}
    {pc fuel machine d index p n mask workspace width : Nat}
    (hit : Link.AtPC text domain s fuel 4435 v m)
    (args : CellWrite.Request domain v pc m machine d index p n mask)
    (data : CellWrite.Resident domain v m machine workspace width)
    (source : n ≠ 0 → CellWrite.Region domain v p n) (ordinary : 2 ^ index &&& mask = 0)
    (fits : n ≤ width) :
    Link.ThroughMoves text domain
      (CellWrite.Wrote text domain v pc
        (CellWrite.residentRAM (CellWrite.saved v m) workspace width index p n)) s :=
  cell_resident.run cell_layout cell_select verifier_image hit args data source ordinary fits

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem write_wide {domain : Nat → Prop} {v : Registers} {s : Cpu} {m : RAM}
    {pc fuel machine d index p n mask workspace width table target : Nat}
    (hit : Link.AtPC text domain s fuel 4435 v m)
    (args : CellWrite.Request domain v pc m machine d index p n mask)
    (data : CellWrite.Resident domain v m machine workspace width)
    (backend : CellWrite.External domain v m workspace table target)
    (ordinary : 2 ^ index &&& mask = 0) (wide : width < n) :
    ∃ t, CellWrite.StoreCall domain v t pc (CellWrite.saved v m) 4435 machine workspace width index p n ∧
      Link.AtPC text domain s (fuel+17+14+4) target t (CellWrite.saved v m) :=
  cell_resident.wide cell_layout cell_select verifier_image hit args data backend ordinary wide

open WalkBatch.Preflight in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem batch_writers : WriteCode text batchId 4027 4435 :=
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
