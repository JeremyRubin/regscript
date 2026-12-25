import WalkExecAllArgBankStep

/-! Run the visitor over the entire argument list. Each successful
  operand supplies the cursor and memory seen by the following one. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch Verifier BatchId CSource.Charge

variable {e : Main} {m : RAM} {w t : Registers} {s : Cpu}
  {lengths storage slots p len pc fuel remaining : Nat}
  {id arity : UInt8} {work : Work} {calls : UInt32} {st : State}
  {bs rest : Bytes} {l : Site} {reader take writePC cell cursorPC helper : Nat}
  {effects : ReleaseBatch.Effects State} {args : List Arg}

theorem ArgBankState.loadAll
    (state : ArgBankState e lengths storage w m p len id arity work calls bs st)
    (visit : Writer e.v w) (entry : DequeCaller e.domain e.v e.caller e.pc)
    (space : ArgSpace e.domain e.v e.workspace e.width p len)
    (arena : ArenaSpace e.domain e.v e.workspace slots e.width)
    (code : WriteCode e.text l writePC cell) (ops : Batch.ArgumentCode e.text l reader take)
    (cursor : Batch.Cursor (loadLinked e.text 0) l cursorPC)
    (linked : BankOp.Cursor.Code (loadLinked e.text 0) cursorPC)
    (peek : Batch.Peek.Code (loadLinked e.text 0) l helper)
    (iter : Batch.Iteration e.text e.domain s l w pc (poolBase e.v) (row e.v id.toNat)
      fuel remaining arity t m)
    (read : readArgs e.dir.cursorBanks.length remaining bs = some (args, rest))
    (model : BankArgEffects effects) (limit : arity.toNat ≤ 15) (width : e.width = 520) :
    Link.ThroughMemory e.text e.domain
      (ArgBankPost e lengths storage l w pc m p len id arity work calls 0 rest
        (loadArgs effects e.dir.cursorBanks args (t 22) st)) s := by
  induction remaining generalizing s m bs args st work fuel t with
  | zero =>
    simp [readArgs] at read
    obtain ⟨rfl, rfl⟩ := read
    exact .done ⟨m, .refl, work, fuel, t, rfl, state, .refl, iter⟩
  | succ remaining ih =>
    simp only [readArgs, bind, Option.bind_eq_some_iff] at read
    obtain ⟨⟨arg, after⟩, one, ⟨tail, last⟩, more, same⟩ := read
    change some (arg :: tail, last) = some (args, rest) at same
    injection same with eq
    cases eq
    have single := state.step visit entry space arena code ops cursor linked peek iter one model limit width
    simp only [loadArgs, bind]
    apply single.bind
    rintro back ⟨a, writes, out⟩
    cases result : ReleaseBatch.load effects e.dir.cursorBanks (t 22) st arg with
    | none =>
      rw [result] at out
      exact .done ⟨a, writes, out⟩
    | some loaded =>
      rw [result] at out
      obtain ⟨next, k, u, total, mem, saved, step⟩ := out
      have idx := iter.index
      have nxt := step.index
      have eq : u 22 = t 22+1 := by omega
      have run := ih mem step more
      rw [eq] at run
      exact run.map fun _ post => post.prefix writes saved total

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
