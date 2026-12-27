import WalkExecAllBankEntry
import WalkExecAllBankBranches
import WalkExecAllBodies

/-! The shared bank switch discharges the special bank step for all
  headers, including rejection when the physical bank is absent. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

open ReleaseBatch ReleaseControl Verifier CSource.Charge BankSemantics

variable {e : Main} {k : Scope} {st : State} {s : Cpu} {w : Registers}
  {m z a : RAM} {lengths storage slots pos cursor start id : Nat}
  {b kind : UInt8} {work : Work} {calls : UInt32} {bs rest : Bytes} {age : Option BankAge}
  {policy take reader writer cell byte slice product : Nat} {sites : BaseSites} {site : BatchId.Site}
  {effects : ReleaseControl.Effects State} {defs : List Routine}

theorem BaseHandler.bankStep
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (packed : PackedCode e.text e.start byte policy slice product start)
    (layout : BankOp.Layout (loadLinked e.text 0) start)
    (decode : BankOp.DecodeCode (loadLinked e.text 0) start)
    (dispatch : BankOp.Dispatch (loadLinked e.text 0) e.bytes e.addr start)
    (model : BankEffects effects)
    (branches : BankBranches e lengths storage start effects defs)
    (dst : b.toNat%16 < 15) (range : 64 ≤ kind.toNat ∧ kind.toNat ≤ 166)
    (read : bankFrame e.dir.cursorBanks (b.toNat%16) kind.toNat bs =
      some (.special (.bank (b.toNat%16) kind.toNat id age) rest))
    (paid : Paid e (invariant e (Cells e lengths storage)) k pos b (kind::bs)
      st s a z work calls cursor w)
    (before : BeforeArgs e.v m a)
    (initial : PackedEntry e 417 start k pos b kind bs s w m (Batch.unitCost work) (calls+1)) :
    CellStep e lengths storage effects defs k pos (kind::bs) rest
      (.bank (b.toNat%16) kind.toNat id age) st s := by
  obtain ⟨tail, header, args⟩ := fields dst read
  obtain ⟨v, pc, h, caller, ready, decoded⟩ :=
    handler.bankEnter packed layout decode range header paid before initial
  have gate := handler.bankDispatch layout dispatch range ready caller decoded
  simp only [CellStep, runAtom, model.run _ b kind id age _ dst, result, List.length_cons]
  dsimp only at gate
  split at gate
  · rename_i inside
    obtain ⟨_, u, live, hit⟩ := gate
    have found := List.getElem?_eq_getElem inside
    rw [found, Option.bind_some]
    have len : tail.length ≤ bs.length := by cases header <;> simp
    rw [show pos+1+(bs.length+1)-rest.length =
      pos+2+bs.length-tail.length+tail.length-rest.length by omega]
    exact branches.run ready caller dst range args rfl found live hit
  rename_i bad
  rw [List.getElem?_eq_none (Nat.le_of_not_lt bad)]
  exact Link.ThroughMemory.done gate

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
