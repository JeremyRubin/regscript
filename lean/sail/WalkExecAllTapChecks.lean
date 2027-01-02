import WalkExecAllTapSiblings
import WalkExecAllTapResult
import ExecTapBudget

/-! Index, width, depth and funding checks precede the first bank
  mutation. The fixed-width row already guarantees that every selected
  sibling has the size required by the evaluator. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

open ReleaseBatch ReleaseControl Verifier CSource.Charge

set_option maxRecDepth 32768
set_option maxHeartbeats 1200000

variable {e : Main} {lengths storage slots start policy take reader writer cell ext word : Nat}
  {site : BatchId.Site} {sites : BaseSites} {defs : List Routine}
  {ctx : Extensions.TxGet.Context} {host : ReleaseMachine.Host}
  {k : Scope} {pos cursor fuel : Nat} {b id src sel : UInt8} {args rest xs : Bytes} {work : Work}
  {calls : UInt32} {v w t u : Registers} {a m z : RAM} {s : Cpu} {st : State}
  {bank : ReleaseMachine.Bank} {d : ReleaseDirectory.Bank} {depth first p : Nat}

open ExtensionOp
variable {tap sha : Nat} {node : Bytes}

theorem BaseHandler.tapChecks
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (code : ExtensionOp.Tap.Code (loadLinked e.text 0) tap sites.byte sites.operand word sha writer)
    (ready : WriteState e lengths storage k pos rest st m work calls cursor)
    (caller : TapCaller e w t v b m)
    (hit : Link.AtPC e.text e.domain s fuel (tap+37) u m)
    (input : ExtensionOp.Tap.Input e.domain v u (ext+408) m p node id.toNat depth)
    : (tapResult st id depth node = none ∧ ExtensionOp.Tap.Rejected e.text e.domain s tap v (ext+408) m) ∨
      (∃ f q bank d first,
      st.banks[id.toNat]? = some bank ∧
      PushOp.Bank e.domain m (poolBase e.v+24 * id.toNat) lengths storage bank d first ∧
      d.width = 32 ∧ d.stride = 32 ∧ depth ≤ 128 ∧ depth ≤ bank.values.length ∧
      Compute.path 128 depth 0 ≤ st.remaining ∧
      tapResult st id depth node = some (bank, (bank.values.take depth).foldl Extensions.TapPath.parent node) ∧
      ExtensionOp.Tap.Meter e.domain v m work ∧ Compute.path 128 depth 0 ≤ work.remaining.toNat ∧
      Link.AtPC e.text e.domain s f (tap+67) q m ∧
      ExtensionOp.Tap.Active e.domain v q (ext+408) m
        ⟨poolBase e.v+24 * id.toNat, poolBase e.v, storage, d.offset,d.capacity⟩ depth ∧
      q 11 = Compute.path 128 depth 0 ∧ q 12 = work.remaining.toNat ∧ q 10 = bank.values.length) := by
  have image := handler.move.image
  have pool := handler.extensionPool ready.cells caller.machine
  rcases code.checkIndex image hit input pool with ⟨bad, rejected⟩ |
    ⟨inside, _, _, checked, live, index, table⟩
  · exact .inl ⟨by rw [tapResult, List.getElem?_eq_none bad]; rfl, rejected⟩
  let bank := st.banks[id.toNat]
  have found : st.banks[id.toNat]? = some bank := List.getElem?_eq_getElem inside
  obtain ⟨d, first, row, _⟩ := ready.cells.rows.row _ _ found
  have shape := ready.tapShape found row
  rcases code.shape image checked live index table pool inside
    (by unfold poolBase; omega) row.row with ⟨bad, rejected⟩ |
    ⟨fixed, _, _, shaped, current, array, ptr, zero⟩
  · exact .inl ⟨by simp [tapResult, found, guard, shape, bad], rejected⟩
  have valid := shape.mpr fixed
  rcases code.checkDepth image shaped current array ptr zero row.row with ⟨bad, rejected⟩ |
    ⟨enough, _, _, measured, active, base, loc, levels, count⟩
  · exact .inl ⟨by simp [tapResult, found, guard, valid, bad], rejected⟩
  have meter : Tap.Meter e.domain v m work := by
    have entry := handler.ctrl.entry
    have := entry.top
    have := entry.high
    have := entry.machine
    have := caller.caller.inner.top.trans caller.caller.args.sp
    have := caller.frame.stack.top
    have := caller.frame.sp
    have := caller.machine
    have := entry.room
    refine ⟨by omega, by omega, fun i lo hi => entry.mapped i (by omega) (by omega), ?_, ?_⟩
    · rw [caller.machine]; exact ready.state.budget.spent
    rw [caller.machine]; exact ready.state.budget.balance
  have balance := ready.state.budget.balance.symm.trans ready.words.remaining
  rcases code.checkFee (d := ⟨poolBase e.v+24 * id.toNat, poolBase e.v, storage, d.offset,d.capacity⟩)
    image measured active meter base loc levels count enough.1 with
    ⟨short, rejected⟩ | ⟨paid, f, q, next, fields⟩
  · have bad := Nat.not_le.mpr (show st.remaining < Compute.path 128 depth 0 by rwa [← balance])
    exact .inl ⟨by simp [tapResult, found, guard, valid, enough, bad], rejected⟩
  have funded := Nat.le_trans paid (Nat.le_of_eq balance)
  have siblings := handler.tapSiblings ready caller found row fixed.1 fixed.2 enough.2
  have sizes : ∀ xs ∈ bank.values.take depth, xs.length = 32 := by
    intro xs member
    obtain ⟨i, item⟩ := List.mem_iff_getElem?.mp member
    exact (siblings.levels i xs item).size
  refine .inr ⟨f, q, bank, d, first, found, row, fixed.1, fixed.2, enough.1, enough.2,
    funded, ?_, meter, paid, next, fields⟩
  simp [tapResult, found, guard, valid, enough, funded]
  rw [if_pos sizes]
  rfl

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
