import WalkExecAllTrimEntry
import WalkExecAllTrimModel
import WalkExecAllBankState
import WalkExecAllExtensionExit

/-! Separate the reader cursor from the bank metadata write. The
  resulting row reuses precisely the retained slots, with the same
  payload and lengths and no change to any age cursor. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

open ReleaseBatch ReleaseControl Verifier CSource.Charge

set_option maxRecDepth 32768
set_option maxHeartbeats 1200000

variable {e : Main} {lengths storage slots start policy take reader writer cell ext word : Nat}
  {site : BatchId.Site} {sites : BaseSites} {defs : List Routine}
  {ctx : Extensions.TxGet.Context} {host : ReleaseMachine.Host}
  {k : Scope} {pos cursor fuel : Nat} {b : UInt8} {args rest : Bytes} {work : Work}
  {calls : UInt32} {w t u : Registers} {a m z : RAM} {s : Cpu} {st : State}

theorem WriteState.trimmed {id first cap count next : Nat} {v : Registers}
    {bank : ReleaseMachine.Bank} {values : List Bytes}
    (ready : WriteState e lengths storage k pos (args++rest) st m work calls cursor)
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (found : st.banks[id]? = some bank)
    (row : ExtensionOp.Trim.Bank e.domain v (poolBase e.v+24 * id) first cap count m)
    (plan : next < cap ∧ values.length ≤ cap ∧ BankIndices bank.values values first next cap .none)
    (head : readLE z 4 (poolBase e.v+24 * id+8) = next)
    (len : readLE z 4 (poolBase e.v+24 * id+12) = values.length)
    (position : readLE z 8 (e.v 2+10104) = pos+args.length)
    (same : ∀ i, (i < e.v 2-writerDepth ∨ e.v 2 ≤ i) →
      (i < e.v 2+10104 ∨ e.v 2+10112 ≤ i) →
      (i < poolBase e.v+24 * id+8 ∨ poolBase e.v+24 * id+16 ≤ i) → z i = m i) :
    WriteState e lengths storage k (pos+args.length) rest
      {st with banks := st.banks.set id {bank with values}} z work calls cursor := by
  let r : RAM := fun i => if i < e.v 2+10104 ∨ e.v 2+10112 ≤ i then m i else z i
  have prior (i : Nat) (outside : i < e.v 2+10104 ∨ e.v 2+10112 ≤ i) : r i = m i :=
    if_pos outside
  have read := ready.extensionAdvance handler (a := r) (fun i _ away => prior i away)
    ((read_same _ _ fun i lo hi => if_neg (by omega)).trans position)
  have small := Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp found).choose
    ready.cells.rows.limit
  obtain ⟨d, f, live, decl⟩ := read.cells.rows.row id bank found
  have eq : f = first := live.row.start.symm.trans
    ((read_same _ _ fun i lo hi => prior i (by unfold poolBase at *; omega)).trans row.start)
  have size : d.capacity = cap := live.row.capacity.symm.trans
    ((read_same _ _ fun i lo hi => prior i (by unfold poolBase at *; omega)).trans row.size)
  rw [← eq, ← size] at plan
  have touch : BankTouch e.v id z r := by
    intro j area field
    unfold r
    split
    · exact same j area (by assumption) field
    rfl
  exact read.bankEdit handler found decl live plan head len (BankMemory.pop handler small touch)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
