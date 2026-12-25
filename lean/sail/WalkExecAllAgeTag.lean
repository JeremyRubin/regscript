import WalkExecAllAgeResult
import ExecBankAgeExtended

/-! Preserve the replay state over one- and two-byte inline age reads. -/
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
variable {upper : UInt8}

private theorem WriteState.ageByte
    (ready : WriteState e lengths storage k pos (tag::bs) st m work calls cursor)
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (caller : SliceCaller e v pc b m) :
    let a := OperandReader.advance (v 11) (pos+(tag::bs).length) (tag::bs) 1 m
    SliceCaller e v pc b a ∧ WriteState e lengths storage k (pos+1) bs st a work calls cursor := by
  have := caller.reader
  have current := ready.segmentAdvance handler caller.reader
  exact ⟨caller.keep (fun i live => store_outside _ _ _ _ i (by omega)), current⟩

theorem BaseHandler.ageTag
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (code : BankOp.Age.Code (loadLinked e.text 0) start)
    (ready : WriteState e lengths storage k pos (tag::bs) st m work calls cursor)
    (caller : SliceCaller e v pc b m)
    (active : BankOp.Active e.domain v w pc m id op (poolBase e.v))
    (hit : Link.AtPC e.text e.domain s fuel (start+24) w m) :
    ∃ t a, SliceCaller e v pc b a ∧
      WriteState e lengths storage k (pos+1) bs st a work calls cursor ∧
      BankOp.Age.Tag e.domain v t pc a id op (poolBase e.v) (e.caller 11+(e.activation.origin e.dir))
        (pos+1+bs.length) (pos+1+bs.length-bs.length) tag ∧
      Link.AtPC e.text e.domain s (fuel+3+7) (start+(if tag.toNat < 64 then 34 else 182)) t a := by
  have := caller.sp
  have := caller.reader
  obtain ⟨mapped, wire, input, _⟩ := ready.ageRead handler caller
  obtain ⟨t, data, step⟩ := code.read handler.move.image hit active (by omega) mapped wire input
  obtain ⟨held, current⟩ := ready.ageByte handler caller
  rw [show pos+1+bs.length = pos+(tag::bs).length by simp; omega]
  exact ⟨t, _, held, current, data, step⟩

theorem BaseHandler.ageUpper
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (code : BankOp.Age.Code (loadLinked e.text 0) start)
    (write : BankOp.Age.StoreCode (loadLinked e.text 0) start)
    (done : BankAged e lengths storage start op effects defs)
    (ready : WriteState e lengths storage k pos (upper::rest) st m work calls cursor)
    (caller : SliceCaller e v pc b m) (dst : b.toNat%16 < 15)
    (found : st.banks[id]? = some bank)
    (data : BankOp.Age.Tag e.domain v w pc m id op (poolBase e.v) (e.caller 11+(e.activation.origin e.dir))
        (pos+(upper::rest).length) (pos+(upper::rest).length-(upper::rest).length) tag)
    (hit : Link.AtPC e.text e.domain s fuel (start+185) w m)
    (range : 240 ≤ tag.toNat ∧ tag.toNat ≤ 247) :
    Run (e.model (invariant e (Cells e lengths storage)) effects defs) s
      (indexed b id (decide (op = 6)) dst (64+(tag.toNat-240)+8*upper.toNat) st)
      (e.live (invariant e (Cells e lengths storage)) k (pos+1) rest) := by
  have := caller.sp
  have := caller.reader
  obtain ⟨_, wire, input, _⟩ := ready.ageRead handler caller
  have result := code.extended write handler.move.image hit data range (by omega) wire input
  obtain ⟨spills, current⟩ := ready.ageByte handler caller
  exact handler.ageResult (value := some (64+(tag.toNat-240)+8*upper.toNat)) done current spills
    dst found result

theorem BaseHandler.ageSpecial
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (code : BankOp.Age.Code (loadLinked e.text 0) start)
    (ready : WriteState e lengths storage k pos (tag::bs) st m work calls cursor)
    (caller : SliceCaller e v pc b m)
    (active : BankOp.Active e.domain v w pc m id op (poolBase e.v))
    (hit : Link.AtPC e.text e.domain s fuel (start+24) w m)
    (wide : 64 ≤ tag.toNat) (single : ¬ (240 ≤ tag.toNat ∧ tag.toNat ≤ 247)) :
    ∃ t a n, SliceCaller e v pc b a ∧
      WriteState e lengths storage k (pos+1) bs st a work calls cursor ∧
      BankOp.Active e.domain v t pc a id op (poolBase e.v) ∧ t 12 = tag.toNat ∧
      Link.AtPC e.text e.domain s n
        (start+(if tag.toNat = 255 then 317 else if tag.toNat = 248 then 235 else 361)) t a := by
  obtain ⟨_, a, held, current, data, step⟩ := handler.ageTag code ready caller active hit
  rw [if_neg (Nat.not_lt.mpr wide)] at step
  obtain ⟨_, next, branch⟩ := code.more handler.move.image step data
  rw [if_neg single] at branch
  obtain ⟨t, n, args, value, target⟩ := code.special handler.move.image branch next.toActive next.value
  exact ⟨t, a, n, held, current, args, value, target⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
