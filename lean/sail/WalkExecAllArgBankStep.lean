import WalkExecAllArgBankAdvance
import WalkExecAllArgBankRead

/-! One execution step for an arbitrary decoded argument. Failures
    return immediately. Successful writes advance the visitor once. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

open ReleaseBatch Verifier BatchId CSource.Charge

variable {e : Main} {m : RAM} {w t : Registers} {s : Cpu}
  {lengths storage slots p len pc fuel remaining : Nat}
  {id arity : UInt8} {work : Work} {calls : UInt32} {st : State}
  {bs rest : Bytes} {l : Site} {reader take writePC cell cursorPC helper : Nat}
  {effects : ReleaseBatch.Effects State} {argument : Arg}

theorem ArgBankState.step
    (state : ArgBankState e lengths storage w m p len id arity work calls bs st)
    (visit : Writer e.v w) (entry : DequeCaller e.domain e.v e.caller e.pc)
    (space : ArgSpace e.domain e.v e.workspace e.width p len)
    (arena : ArenaSpace e.domain e.v e.workspace slots e.width)
    (code : WriteCode e.text l writePC cell) (ops : Batch.ArgumentCode e.text l reader take)
    (cursor : Batch.Cursor (loadLinked e.text 0) l cursorPC)
    (linked : BankOp.Cursor.Code (loadLinked e.text 0) cursorPC)
    (peek : Batch.Peek.Code (loadLinked e.text 0) l helper)
    (iter : Batch.Iteration e.text e.domain s l w pc (poolBase e.v) (row e.v id.toNat)
      fuel (remaining+1) arity t m)
    (read : readArg e.dir.cursorBanks.length bs = some (argument, rest))
    (model : BankArgEffects effects) (limit : arity.toNat ≤ 15) (width : e.width = 520) :
    Link.ThroughMemory e.text e.domain
      (ArgBankPost e lengths storage l w pc m p len id arity work calls remaining rest
        (ReleaseBatch.load effects e.dir.cursorBanks (t 22) st argument)) s := by
  have ready : Link.ThroughMemory e.text e.domain
      (ArgPaid e lengths storage l w pc m p len id arity work calls rest writePC (t 22)
        (ReleaseBatch.load effects e.dir.cursorBanks (t 22) st argument)) s := by
    cases argument with
    | literal xs =>
      exact .done (state.readLiteral visit entry space arena code ops iter read model limit)
    | fromBank selector n =>
      exact state.readBank visit entry space arena code ops cursor linked peek iter read model limit
  exact ready.bind fun _ paid => paid.finish visit entry space arena code ops iter.index limit width

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
