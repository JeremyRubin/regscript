import WalkExecAllBankCursor
import WalkExecAllBankAgeFields
import ExecBankAgeOrdinal
import ExecBankAgeWord

/-! Resume the shared indexed continuation, retaining all caller-visible bytes. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl Verifier CSource.Charge BankSemantics

variable {e : Main} {k : Scope} {st : State} {s : Cpu} {v w u : Registers}
  {m a z : RAM} {lengths storage slots pos cursor pc start id op fuel : Nat}
  {b tag : UInt8} {work : Work} {calls : UInt32} {bs tail rest : Bytes}
  {age : Option BankAge} {bank : ReleaseMachine.Bank}
  {policy take reader writer cell : Nat} {sites : BaseSites} {site : BatchId.Site}
  {effects : ReleaseControl.Effects State} {defs : List Routine}
variable {value : Option Nat} {word n : Nat}

theorem WriteState.ageScratch
    (ready : WriteState e lengths storage k pos rest st m work calls cursor)
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (caller : SliceCaller e v pc b m)
    (same : ∀ i, i < BankOp.base v ∨ v 2 ≤ i → a i = m i) :
    SliceCaller e v pc b a ∧ WriteState e lengths storage k pos rest st a work calls cursor := by
  have := caller.sp
  have := handler.space.room
  unfold BankOp.base at same
  exact ⟨caller.keep (fun i live => same i (by omega)),
    ready.scratch handler.ctrl.entry handler.space handler.arena handler.origin
      (fun i away => same i (by omega))⟩

theorem BaseHandler.ageResult
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (done : BankAged e lengths storage start op effects defs)
    (ready : WriteState e lengths storage k pos rest st m work calls cursor)
    (caller : SliceCaller e v pc b m) (dst : b.toNat%16 < 15)
    (found : st.banks[id]? = some bank)
    (result : BankOp.Age.Result e.text e.domain s v pc start id op (poolBase e.v) m value) :
    Run (e.model (invariant e (Cells e lengths storage)) effects defs) s
      (value.bind (fun x => indexed b id (decide (op = 6)) dst x st))
      (e.live (invariant e (Cells e lengths storage)) k pos rest) := by
  cases value with
  | none => exact Link.ThroughMemory.done (handler.ageReject ready caller result)
  | some value =>
    obtain ⟨t, _, a, same, data, hit⟩ := result
    obtain ⟨spills, current⟩ := ready.ageScratch handler caller same
    exact done current spills dst found data hit

theorem BaseHandler.relativeAge
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (layout : BankOp.Layout (loadLinked e.text 0) start)
    (code : BankOp.Age.OrdinalCode (loadLinked e.text 0) start)
    (store : BankOp.Age.StoreCode (loadLinked e.text 0) start)
    (done : BankAged e lengths storage start op effects defs)
    (ready : WriteState e lengths storage k pos rest st m work calls cursor)
    (caller : SliceCaller e v pc b m) (dst : b.toNat%16 < 15)
    (found : st.banks[id]? = some bank)
    (data : BankOp.Age.Live e.domain v w pc m id op (poolBase e.v))
    (hit : Link.AtPC e.text e.domain s fuel (start+428) w m)
    (operand : w 12 = tag.toNat) (wide : 64 ≤ tag.toNat) :
    Run (e.model (invariant e (Cells e lengths storage)) effects defs) s
      ((BankOp.Age.relative tag.toNat k.ids.head?).bind (fun x => indexed b id (decide (op = 6)) dst x st))
      (e.live (invariant e (Cells e lengths storage)) k pos rest) := by
  have entry := handler.ctrl.entry
  have := entry.machine
  have := entry.room
  have := caller.machine
  have ordinal : (if readLE m 1 (v 10+73) = 0 then none else some (readLE m 1 (v 10+72))) =
      k.ids.head? := by rw [caller.machine]; exact ready.frames.ordinal ready.idle
  exact handler.ageResult done ready caller dst found
    (code.run layout store handler.move.image hit data operand wide (by omega)
      (fun i lo hi => entry.mapped i (by omega) (by omega)) ordinal)

theorem BaseHandler.wordAge
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (code : BankOp.Age.WordCode (loadLinked e.text 0) start word)
    (branch : BankOp.AgeBranch (loadLinked e.text 0) start)
    (leaf : Link.Leaf e.text word ulebBytes)
    (done : BankAged e lengths storage start op effects defs)
    (ready : WriteState e lengths storage k pos bs st m work calls cursor)
    (caller : SliceCaller e v pc b m) (dst : b.toNat%16 < 15)
    (found : st.banks[id]? = some bank)
    (active : BankOp.Active e.domain v w pc m id op (poolBase e.v))
    (hit : Link.AtPC e.text e.domain s fuel (start+317) w m)
    (read : ReleaseBatch.u32 bs = some (n, rest)) :
    Run (e.model (invariant e (Cells e lengths storage)) effects defs) s
      (indexed b id (decide (op = 6)) dst n st)
      (e.live (invariant e (Cells e lengths storage)) k (pos+bs.length-rest.length) rest) := by
  have := caller.sp
  have := caller.reader
  obtain ⟨mapped, wire, input, safe⟩ := ready.ageRead handler caller
  obtain ⟨a, after, same, result⟩ := code.run branch leaf handler.move.image hit active
    mapped wire input (by omega) safe read
  obtain ⟨spills, current⟩ := ready.ageAdvance handler caller (u32_suffix read) after.pos same
  exact handler.ageResult (value := some n) done current spills dst found result

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
