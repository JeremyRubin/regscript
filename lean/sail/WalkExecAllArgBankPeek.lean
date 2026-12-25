import WalkExecAllArgBankUpdate
import WalkExecAllArgBankPaid
import BatchPeek

/-! The resolved cursor selects an existing deque slot. Its borrowed
  payload stays outside the visitor stack and across the budget update. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch Verifier BatchId CSource.Charge

variable {e : Main} {m a z : RAM} {w t u : Registers} {s : Cpu}
  {lengths storage slots p len pc fuel remaining selector n src index first j : Nat}
  {id arity b : UInt8} {work : Work} {calls : UInt32} {st next : State}
  {bs tail rest xs : Bytes} {bank : ReleaseMachine.Bank} {shape : ReleaseDirectory.Bank}
  {l : Site} {reader take writePC cell helper cursor : Nat}
variable {effects : ReleaseBatch.Effects State} {out : Option State} {arg : Arg}

theorem ArgBankState.peekPaid {age : Nat}
    (state : ArgBankState e lengths storage w m p len id arity work calls bs st)
    (visit : Writer e.v w) (entry : DequeCaller e.domain e.v e.caller e.pc)
    (space : ArgSpace e.domain e.v e.workspace e.width p len)
    (arena : ArenaSpace e.domain e.v e.workspace slots e.width)
    (code : WriteCode e.text l writePC cell)
    (ops : Batch.ArgumentCode e.text l reader take)
    (peek : Batch.Peek.Code (loadLinked e.text 0) l helper)
    (model : BankArgEffects effects)
    (found : st.banks[b.toNat]? = some bank)
    (live : age < bank.values.length) (item : bank.values[bank.values.length-1-age]? = some xs)
    (hit : Link.AtPC e.text e.domain s fuel (l.start+62) t m)
    (active : Batch.Active e.domain w pc (poolBase e.v) t m)
    (slot : Batch.Field e.domain w 8 (w 10+352))
    (selected : readLE m 4 (Batch.base w+44) = b.toNat)
    (distance : readLE m 8 (Batch.base w+32) = age)
    (dest : t 22 = index) (loc : t 26 = row e.v id.toNat) (small : index < 15) :
    ArgPaid e lengths storage l w pc m p len id arity work calls bs writePC index
      (ReleaseBatch.load effects e.dir.cursorBanks index st (.literal xs)) s := by
  have memory := state.toArgBanks.memory visit entry
  obtain ⟨shape,first,info,decl⟩ := state.rows.row b.toNat bank found
  obtain ⟨_,_,raw⟩ := memory.cells _ _ found
  have data : SourceOp.Cells e.domain m (w 10) (Batch.base w+48) (poolBase e.v+24 * b.toNat)
      storage lengths bank shape first := ⟨info.row, fun _ _ here => info.values raw here⟩
  have bound := state.toArgBanks.bound found item
  have valid := (List.getElem?_eq_some_iff.mp found).choose
  obtain ⟨value,clear,payment⟩ := peek.run ops code.payment hit active (visit.visitorStack entry)
    slot selected distance memory data valid live item bound (visit.receipt entry state.budget)
    (by omega)
  rw [dest,loc] at payment
  let ptr := SourceOp.payloadPtr shape lengths
    (SourceOp.slotPtr storage shape (Deque.index first (bank.values.length-1-age) shape.capacity))
  let a := Batch.Peek.output w m ptr xs.length
  have := visit.low
  have := entry.low
  obtain ⟨writes,regs,after⟩ := state.scratch (a := a) visit entry space arena
    (fun i area => Batch.Peek.output.keep (by unfold Batch.base at *; omega))
  have source : WriteSource e.domain e.v ptr xs.length := fun _ =>
    ⟨Nat.le_of_lt value.room, value.mapped,state.toArgBanks.span found item info decl⟩
  have literal : LiteralAt (receipt w a (Batch.valueCost work xs.length)) ptr xs :=
    LiteralAt.keep (show LiteralAt a ptr xs from value.bytes)
      (fun i lo hi => receipt_outside _ _ _ _ (by unfold SourceOp.MeterClear at clear; omega))
  exact after.pay writes (.keep regs) model small bound source literal payment

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
