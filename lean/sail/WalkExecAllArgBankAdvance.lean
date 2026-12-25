import WalkExecAllArgBankPaid
import WalkExecAllArgBankWrite

/-! Both kinds of argument debit the resolved value and enter the same
    writer. The next iteration sees its updated register and cursor rows. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

open ReleaseBatch Verifier BatchId CSource.Charge

variable {e : Main} {m a : RAM} {w t : Registers} {s : Cpu}
  {lengths storage slots p len pc fuel remaining index : Nat}
  {id arity : UInt8} {work : Work} {calls : UInt32} {st : State}
  {bs rest xs : Bytes} {l : Site} {reader take writePC cell : Nat}
  {effects : ReleaseBatch.Effects State} {out : Option State}

theorem ArgPaid.finish
    (paid : ArgPaid e lengths storage l w pc m p len id arity work calls rest writePC index out s)
    (visit : Writer e.v w) (entry : DequeCaller e.domain e.v e.caller e.pc)
    (space : ArgSpace e.domain e.v e.workspace e.width p len)
    (arena : ArenaSpace e.domain e.v e.workspace slots e.width)
    (code : WriteCode e.text l writePC cell) (ops : Batch.ArgumentCode e.text l reader take)
    (idx : index + (remaining+1) = arity.toNat) (limit : arity.toNat ≤ 15) (capacity : e.width = 520) :
    Link.ThroughMemory e.text e.domain
      (ArgBankPost e lengths storage l w pc m p len id arity work calls remaining rest out) s := by
  obtain ⟨a, writes, result⟩ := paid
  cases out with
  | none => exact .done ⟨a, writes, result⟩
  | some final =>
    obtain ⟨pre, ys, ptr, _, state, saved, bound, rfl, enough, source, input, arg⟩ := result
    have small : index < 15 := by omega
    have room : ys.length ≤ e.width := by omega
    let fee := Batch.valueCost work ys.length
    have charged := state.charged visit entry space arena fee
    have before := (ArgWrites.charge (work := fee) visit).trans writes
    apply (visit.advance arg entry space.toRegisterSpace code ops.uleb.toImage ops charged.fields
      source small bound (fun _ => room) charged.selection idx).memory.map
    rintro back ⟨u, k, z, sp, step⟩
    have after := charged.written visit entry space arena sp input source small bound (fun _ => room)
    refine ⟨_, (ArgWrites.write (p := ptr) visit space.toWriteSpace sp small bound
      (fun _ => room)).trans before, fee, k, z, valueCost.total, ?_, ?_, step⟩
    · have balance : pre.remaining - (VM.units ys.length+1) = fee.remaining.toNat :=
        loadedLiteral.balance (index := index) state.balance enough
      unfold loadedLiteral
      rw [balance]
      exact after
    exact (ArgSaved.write (visit.cellArea space.toRegisterSpace sp)
      small bound (fun _ => room)).trans
      ((ArgSaved.charge visit entry space).trans saved)

theorem ArgBankState.readLiteral
    (state : ArgBankState e lengths storage w m p len id arity work calls bs st)
    (visit : Writer e.v w) (entry : DequeCaller e.domain e.v e.caller e.pc)
    (space : ArgSpace e.domain e.v e.workspace e.width p len)
    (arena : ArenaSpace e.domain e.v e.workspace slots e.width)
    (code : WriteCode e.text l writePC cell) (ops : Batch.ArgumentCode e.text l reader take)
    (iter : Batch.Iteration e.text e.domain s l w pc (poolBase e.v) (row e.v id.toNat)
      fuel (remaining+1) arity t m)
    (read : readArg e.dir.cursorBanks.length bs = some (.literal xs, rest))
    (model : BankArgEffects effects) (limit : arity.toNat ≤ 15) :
    ArgPaid e lengths storage l w pc m p len id arity work calls rest writePC (t 22)
      (ReleaseBatch.load effects e.dir.cursorBanks (t 22) st (.literal xs)) s := by
  obtain ⟨a, src, writes, parsed, mem, bound, source, literal, result⟩ :=
    visit.readLiteral entry space state.toArgMemory code ops iter read
  have away := space.away
  unfold OutsideWrite at away
  have := state.cursors.small
  have := state.cursors.length
  have view := state.view.keep (a := a) (fun i region => parsed i (by omega) (by omega))
  have cursors := state.cursors.keep (a := a) (fun i lo hi => parsed i (by omega) (by omega))
    (fun i lo hi => parsed i (by omega) (by omega))
  have now : ArgBankState e lengths storage w a p len id arity work calls rest st :=
    ⟨⟨mem, state.balance, view⟩, state.toArgBanks.keep visit entry space arena writes rfl cursors⟩
  exact now.pay writes (ArgSaved.keep (fun i region => parsed i (by omega) (by omega)))
    model (by have := iter.index; omega) bound source (literal _) result

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
