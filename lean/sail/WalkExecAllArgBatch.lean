import WalkExecAllArgKept
import WalkExecAllArgBudget

/-! Every later BATCH record charges once before reading its arguments.
  Both stages preserve the original caller's hidden resident slots. -/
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

theorem CallReady.batchDebit
    (ready : CallReady e lengths storage cursor callerRAM cur frames ids st m)
    (entry : DequeCaller e.domain e.v e.caller e.pc)
    (space : ArgSpace e.domain e.v e.workspace e.width p len)
    (arena : ArenaSpace e.domain e.v e.workspace slots e.width)
    (budget : ExecBudget e.v m work calls) (funded : work.remaining.toNat ≠ 0) :
    CallReady e lengths storage cursor callerRAM cur frames ids (dispatchState st)
      (Batch.update e.v m (Batch.unitCost work) (calls+1)) := by
  let a := Batch.update e.v m (Batch.unitCost work) (calls+1)
  have old : BeforeArgs e.v m m := fun _ _ _ _ => rfl
  have header : ArgKept e a m := ArgKept.header entry old 0x5d 0 work calls
  have banks : ArgBanks e lengths storage (dispatchState st) a :=
    recordRAM.banks ready.banks entry space arena old 0x5d 0 work calls
  have changed : BeforeArgs e.v a m := .charge rfl
  have := entry.top
  have := entry.high
  have := entry.machine
  have := space.machine
  have saved : ArgSaved e a m := .keep fun i area => Batch.update_outside _ _ _ _ _ (by omega)
  have balance := ready.words.remaining.symm.trans budget.balance
  obtain ⟨spent,left,number⟩ := Batch.update_values e.v m (Batch.unitCost work) (calls+1)
  have after : ExecBudget e.v a (Batch.unitCost work) (calls+1) :=
    ⟨spent,left,number,(read_same _ _ (fun i lo hi => header.machine i (by omega) (by omega)
      (by omega))).trans budget.pool⟩
  have words := ready.words.charged (cost := 1) (ticks := 1) ready.bound balance (by omega)
    budget after header.hashes
  exact header.ready (st := st) ready.live ready.idle ready.remaining ready.stream ready.kept
    ready.metadata ready.bound ready.clean rfl (Nat.sub_le _ _) rfl rfl rfl rfl words
    (ready.regs.keep changed entry space) banks (saved.trans ready.saved)

theorem CallReady.arguments
    (ready : CallReady e lengths storage cursor callerRAM cur frames ids st m)
    (entry : DequeCaller e.domain e.v e.caller e.pc)
    (space : ArgSpace e.domain e.v e.workspace e.width p len)
    (model : BankArgEffects effects)
    (result : loadArgs effects e.dir.cursorBanks args index st = some final)
    (budget : ExecBudget e.v m work calls)
    (visit : Writer e.v w) (writes : ArgWrites e.v w e.workspace e.width a m)
    (total : next.spent + next.remaining = work.spent + work.remaining)
    (balance : final.remaining = next.remaining.toNat)
    (after : ExecBudget e.v a next calls)
    (regs : CallRegisters e.v a e.workspace e.width final.registers)
    (banks : ArgBanks e lengths storage final a) (saved : ArgSaved e a m) :
    CallReady e lengths storage cursor callerRAM (cur.afterArgs rest) frames ids final a := by
  have kept := ArgKept.written entry space visit writes
  have progress := model.progress result
  have before := ready.words.remaining.symm.trans budget.balance
  have words := argumentsBudget (ticks := 0) ready.words ready.bound before budget total balance
    progress.remaining progress.dispatched progress.hashCalls progress.hashBlocks
    (by simpa using after) kept.hashes
  exact kept.ready (st := st) ready.live ready.idle ready.remaining ready.stream ready.kept
    ready.metadata ready.bound ready.clean rfl progress.remaining progress.stream progress.curve
    progress.cache progress.code words regs banks (saved.trans ready.saved)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
