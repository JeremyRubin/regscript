import WalkExecAllArgKept
import WalkExecAllArgBudget

/-! Reestablish the live call state after the first record's optional
  debit, preservation mask, and complete list of arguments. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

open ReleaseBatch Verifier BatchId CSource.Charge Native.Execute

variable {e : Main} {a z m out callerRAM : RAM} {s : Cpu} {w t : Registers}
  {bs rest : Bytes} {b id : UInt8} {st final : State} {args : List Arg}
  {effects : ReleaseBatch.Effects State} {k : Scope} {cur dest : Suspended}
  {frames : List Saved} {ids : List Nat} {work next : Work} {calls : UInt32}
  {lengths storage slots p len index pos cursor : Nat}

theorem Paid.readyRecord
    (paid : Paid e (invariant e (Cells e lengths storage)) k pos b (id::bs) st s a z
      work calls cursor w)
    (entry : DequeCaller e.domain e.v e.caller e.pc)
    (space : ArgSpace e.domain e.v e.workspace e.width p len)
    (model : BankArgEffects effects)
    (result : recordArgs effects e.dir.cursorBanks b args (dispatchState st) = some final)
    (before : BeforeArgs e.v m a)
    (visit : Writer e.v t)
    (writes : ArgWrites e.v t e.workspace e.width out
      (recordRAM e b id m (Batch.unitCost work) (calls+1)))
    (total : next.spent + next.remaining =
      (if b = 0x5d then Batch.unitCost (Batch.unitCost work) else Batch.unitCost work).spent +
      (if b = 0x5d then Batch.unitCost (Batch.unitCost work) else Batch.unitCost work).remaining)
    (balance : final.remaining = next.remaining.toNat)
    (budget : ExecBudget e.v out next (if b = 0x5d then calls+1+1 else calls+1))
    (regs : CallRegisters e.v out e.workspace e.width final.registers)
    (banks : ArgBanks e lengths storage final out)
    (saved : ArgSaved e out (recordRAM e b id m (Batch.unitCost work) (calls+1))) :
    CallReady e lengths storage cursor (recordRAM e b id m (Batch.unitCost work) (calls+1))
      ((k.reader e.activation e.dir (pos+2) bs).afterArgs rest) (k.saved e.activation) k.ids final out := by
  unfold recordArgs at result
  split at result
  · contradiction
  have progress := model.progress result
  have header := ArgKept.header entry before b id (Batch.unitCost work) (calls+1)
  have kept := (ArgKept.written entry space visit writes).trans header
  have old := paid.before
  have words := progress.firstBudget old.words old.bound old.balance.symm old.walk.1.2.budget
    total balance budget kept.hashes
  unfold recordState at progress
  split at progress <;>
    exact kept.ready (st := st) old.walk.2 old.idle old.remaining old.stream old.kept old.metadata
      old.bound paid.data.2.clean rfl (Nat.le_trans progress.remaining (by simp [dispatchState] <;> omega))
      progress.stream progress.curve progress.cache progress.code words regs banks saved

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
