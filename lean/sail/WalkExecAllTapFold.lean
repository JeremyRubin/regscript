import WalkExecAllBankMemory
import WalkExecAllTapChecks
import ExecTapAccept
import VerifierExecTapConstants

/-! Lift the verified tapbranch helper to the walker. This discharges both failure and publication before the ordinary register writer. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 2200000

open ReleaseBatch ReleaseControl Verifier CSource.Charge

variable {e : Main} {lengths storage slots policy take reader writer cell ext word : Nat}
  {site : BatchId.Site} {sites : BaseSites}
  {k : Scope} {pos cursor fuel : Nat} {b id : UInt8} {rest node : Bytes} {work : Work}
  {calls : UInt32} {v w t u : Registers} {m : RAM} {s : Cpu} {st : State}
  {depth p tap sha update : Nat} {post : Cpu → Prop}

open ExtensionOp

theorem BaseHandler.tapFold
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (code : ExtensionOp.Tap.Code (loadLinked e.text 0) tap sites.byte sites.operand word sha writer)
    (stream : ExtensionOp.Sha.Resume.Code (loadLinked e.text 0) sha update)
    (compress : ExtensionOp.Sha.Update.Code (loadLinked e.text 0) update)
    (bytes : e.bytes = rodata) (below : 0x1c550 ≤ e.v 2-execStackDepth)
    (ready : WriteState e lengths storage k pos rest st m work calls cursor)
    (caller : TapCaller e w t v b m)
    (hit : Link.AtPC e.text e.domain s fuel (tap+37) u m)
    (input : ExtensionOp.Tap.Input e.domain v u (ext+408) m p node id.toNat depth)
    (valid : SegmentValid e p node.length)
    (safe : p+node.length ≤ e.v 10+28 ∨ e.v 10+36 ≤ p)
    (onReject : ∀ back f q, tapResult st id depth node = none →
      Link.AtPC e.text e.domain back f (tap+203) q m →
      ExtensionOp.Tap.Frame e.domain v q (ext+408) m → q 10 = 0 →
      Link.ThroughMemory e.text e.domain post back)
    (onWrite : ∀ back f q z dst bank root first d,
      tapResult st id depth node = some (bank,root) →
      st.banks[id.toNat]? = some bank →
      PushOp.Bank e.domain m (poolBase e.v+24 * id.toNat) lengths storage bank d first →
      depth ≤ bank.values.length → Compute.path 128 depth 0 ≤ st.remaining →
      BankTouch e.v id.toNat z (hashReceipt e.v (receipt e.v m
        (bodyCost work (Compute.path 128 depth 0))) depth (3*depth)) →
      readLE z 4 (poolBase e.v+24 * id.toNat+8) =
        (if depth = bank.values.length then 0 else Deque.index first depth d.capacity) →
      readLE z 4 (poolBase e.v+24 * id.toNat+12) = bank.values.length-depth →
      Link.AtPC e.text e.domain back f (tap+197) q z →
      ExtensionOp.Tap.Output e.domain v q (ext+408) z dst root →
      ((dst = p ∧ root = node) ∨ dst = ExtensionOp.Tap.base v+33) →
      (∀ i, v 2 ≤ i → i < e.v 2 → z i = m i) →
      Link.ThroughMemory e.text e.domain post back) :
    Link.ThroughMemory e.text e.domain post s := by
  rcases handler.tapChecks code ready caller hit input with
    ⟨bad,f,q,stop,frame,zero⟩ |
    ⟨f,q,bank,d,first,found,row,width,stride,short,enough,funded,result,meter,pay,
      next,live,fee,balance,available⟩
  · exact onReject _ _ _ bad stop frame zero
  have entry := handler.ctrl.entry
  have := entry.top
  have := entry.machine
  have := entry.high
  have := caller.caller.inner.top.trans caller.caller.args.sp
  have := caller.frame.sp
  have := caller.frame.stack.top
  have := caller.machine
  have := input.stack.top
  have := input.node.size
  have := valid.1
  have small := Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp found).choose ready.cells.rows.limit
  have rom := ready.state.rom.toRodata
  rw [handler.origin,bytes] at rom
  have clear : SourceOp.MeterClear (v 10) p node.length := by
    rw [caller.machine]
    exact valid.2
  have siblings := handler.tapSiblings ready caller found row width stride enough
  have length : (bank.values.take depth).length = depth := by
    rw [List.length_take,Nat.min_eq_left enough]
  have above : v 2 ≤ poolBase e.v+24 * id.toNat := by unfold poolBase; omega
  have under : poolBase e.v+24 * id.toNat+16 ≤ v 10 := by unfold poolBase; omega
  have ring : p+32 ≤ poolBase e.v+24 * id.toNat+8 ∨ poolBase e.v+24 * id.toNat+16 ≤ p := by
    unfold poolBase
    omega
  refine code.accept handler.move.image stream compress next live meter fee balance available pay
    row.row input.node clear siblings (Tap.constants rom) short enough length above under ring
    (by omega) ?_
  intro back g r z dst transfer output location agree head count
  have equal : Tap.paid v m work depth = receipt e.v m (bodyCost work (Compute.path 128 depth 0)) :=
    by simp only [Tap.paid,receipt,caller.machine]
  rw [hashReceipt.machine caller.machine,equal] at agree
  refine onWrite _ _ _ _ _ _ _ _ _ result found row enough funded ?_ head count
    transfer output location ?_
  · intro i stack away
    exact agree i (by omega) away
  intro i low high
  have away : i < poolBase e.v+24 * id.toNat+8 := by unfold poolBase; omega
  exact (agree i (by omega) (.inl away)).trans
    ((hashReceipt.outside _ _ _ _ _ (by omega)).trans (receipt_outside _ _ _ _ (by omega)))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
