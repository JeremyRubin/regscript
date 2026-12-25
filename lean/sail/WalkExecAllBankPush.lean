import WalkExecAllBankPushRun
import WalkExecAllBankSource
import WalkExecAllBankDebit
import WalkExecAllBankBranches

/-! WRITE and PUSH enter the same linked arm, differing only in the
  overwrite flag passed to the nested writer. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl Verifier CSource.Charge

variable {e : Main} {v : Registers} {m : RAM} {k : Scope} {b : UInt8}
  {lengths storage slots pos cursor cost pc : Nat} {site : BatchId.Site} {sites : BaseSites}
  {policy take reader writer cell : Nat} {work : Work} {calls : UInt32}
  {st : State} {rest : Bytes}
open SourceOp

variable {a z : RAM} {id start push first p i : Nat} {s back : Cpu} {u w : Registers}
  {bank : ReleaseMachine.Bank} {d : ReleaseDirectory.Bank} {xs : Bytes}
  {replace : Bool} {effects : ReleaseControl.Effects State} {defs : List Routine}

private theorem pushBody {op : Nat} (mode : op = 1 ∨ op = 2) (ord : Option Nat) (b : UInt8)
    (dst : b.toNat%16 < 15) (id : Nat) (st : State) (bank : ReleaseMachine.Bank) :
    BankSemantics.body ord b op id none st dst bank =
      let xs := st.registers ⟨b.toNat%16,dst⟩
      BankSemantics.store st id bank xs
        (BankStorage.push bank.shape (decide (op = 1)) xs bank.values) := by
  rcases mode with rfl | rfl <;> rfl

theorem BaseHandler.bankPush {op : Nat}
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (apart : WorkspaceSeparation e.workspace slots e.width (e.caller 11) e.program.length
      e.addr e.bytes.length)
    (layout : BankOp.Layout (loadLinked e.text 0) start)
    (read : BankOp.ResidentCode (loadLinked e.text 0) start)
    (code : BankOp.PushCode (loadLinked e.text 0) start push)
    (body : PushOp.Code (loadLinked e.text 0) push)
    (mode : op = 1 ∨ op = 2) :
    BankPlain e lengths storage start op effects defs := by
  intro k pos rest st m work calls cursor b v pc id bank u s fuel ready caller dst found live hit
  have image := handler.move.image
  have entry := handler.ctrl.entry
  have inside := (List.getElem?_eq_some_iff.mp found).choose
  have small := Nat.lt_of_lt_of_le inside ready.cells.rows.limit
  let r : Register := ⟨b.toNat%16,dst⟩
  let xs := st.registers r
  let p := BankOp.selected m (poolBase e.v) e.workspace e.width r.val
  let a := BankOp.span v m p xs.length
  have src := ready.cells.editSource handler caller dst
  have fits : xs.length ≤ 520 := src.bounds.2
  have span : readLE a 8 (BankOp.base v+16) = p :=
    (BankOp.span.fields (p := p) (len := xs.length) (v := v) (m := m) src.bounds.1 (by omega)).1
  rw [show BankOp.arm op = 111 by rcases mode with rfl | rfl <;> rfl] at hit
  obtain ⟨_, _, frame, machine, pool, bankEq, kind, size, atFee⟩ := code.operand read image hit live src
  have := caller.sp
  have := live.stack.top
  have current : WriteState e lengths storage k pos rest st a work calls cursor :=
    ready.scratch entry handler.space handler.arena handler.origin fun _ outside =>
      BankOp.span.keep (by omega)
  have staged : SliceCaller e v pc b a := caller.keep fun _ saved => BankOp.span.keep (by omega)
  have result := code.pay layout image atFee frame machine pool bankEq kind size fits
    (current.bankMachine handler staged) span
  have budget := current.state.budget.balance.symm.trans current.words.remaining
  rw [budget] at result
  rw [pushBody mode]
  dsimp only [BankSemantics.store]
  by_cases enough : VM.units xs.length ≤ st.remaining
  · rw [if_pos enough] at result ⊢
    obtain ⟨_, active, deques, selected, source, length, choice, atArgs⟩ := result
    have paid := current.bankDebit handler staged enough
    have meter : MeterWrites e.v (receipt v a (bodyCost work (VM.units xs.length))) a :=
      fun _ away => receipt_outside _ _ _ _ (by rw [caller.machine]; omega)
    have final := staged.keep (meter.spills entry)
    obtain ⟨memory, _, _⟩ := paid.cells.pushPool handler.space (RangeWrites.refl e.v _)
    obtain ⟨_, call⟩ := code.invoke image atArgs active deques selected source length choice
      mode memory.room small fits
    have := entry.machine
    have := entry.top
    have := entry.high
    have flags : readLE (receipt v a (bodyCost work (VM.units xs.length))) 2 (e.v 2+10058) =
        readLE m 2 (e.v 2+10058) := read_same _ _ fun i lo hi =>
      (meter i (by omega)).trans (BankOp.span.keep (by omega))
    obtain ⟨borrowed,region⟩ := paid.cells.editBorrow handler r flags
    exact paid.runPush handler apart layout code body final found borrowed region call
  rw [if_neg enough] at result ⊢
  exact Link.ThroughMemory.done (current.bankFailure handler staged result)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
