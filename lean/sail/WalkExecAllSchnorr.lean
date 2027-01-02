import WalkExecAllSchnorrShort
import WalkExecAllSchnorrCheck
import WalkExecAllServiceView

/-! Replay all three selectors and check the service verdict against
  the selected expectation under the physical access invariant. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl Verifier CSource.Charge

variable {e : Main} {k : Scope} {st : State} {s : Cpu} {w t u q : Registers}
  {a z m h : RAM} {lengths storage slots pos cursor ptr fuel pc cost : Nat}
  {b hi lo off sel : UInt8} {work : Work} {calls : UInt32} {args rest xs : Bytes}
  {policy writer cell take reader : Nat} {sites : BaseSites}
  {site : BatchId.Site} {effects : ReleaseControl.Effects State} {defs : List Routine}

variable {svc : Link.Services} {byte slice product bank : Nat} {l r msg : UInt8}

private theorem BaseHandler.schnorrRun {header : UInt8}
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (code : PolicyOp.Schnorr.Code (loadLinked e.text 0) policy)
    (claim : PolicyOp.Schnorr.ClaimCode (loadLinked e.text 0) policy sites.source)
    (read : SchnorrRead e lengths storage policy k (pos+1+args.length) b l r msg rest st s a
      work calls cursor)
    (paid : Paid e (invariant e (Cells e lengths storage)) k pos header
      (args ++ rest) st s a z work calls cursor w)
    (view : ServiceView e svc st a) :
    ServiceRun svc (e.model (invariant e (Cells e lengths storage)) effects defs) s
      (schnorrResult svc.schnorr k.ids.head? b l r msg (dispatchState st))
      (e.live (invariant e (Cells e lengths storage)) k (pos+1+args.length) rest) := by
  unfold SchnorrRead at read
  rw [schnorrResult]
  change ServiceRun _ _ _ ((SourceOp.value st.registers st.banks k.ids.head? l).bind fun pk =>
    (SourceOp.value st.registers st.banks k.ids.head? r).bind fun sig =>
    (SourceOp.value st.registers st.banks k.ids.head? msg).bind fun data =>
      schnorrFinish svc.schnorr b (dispatchState st) pk sig data) _
  cases key : SourceOp.value st.registers st.banks k.ids.head? l <;> rw [key] at read
  · exact ServiceRun.reject read
  rename_i pk
  cases sig : SourceOp.value st.registers st.banks k.ids.head? r <;> rw [sig] at read
  · exact ServiceRun.reject read
  rename_i signature
  cases body : SourceOp.value st.registers st.banks k.ids.head? msg <;> rw [body] at read
  · exact ServiceRun.reject read
  rename_i data
  obtain ⟨_,t,m,_,_,_,_,_,ret,call,spills,same,ready,active,state,
    keySpan,keySafe,sigSpan,sigSafe,msgSpan,msgSafe,hit⟩ := read
  obtain ⟨_,physical⟩ := view.access handler.ctrl.entry same call.machine call.top
  have reject (failed : PolicyOp.Answer e.text e.domain s t ret m false) :
      e.result none s := by
    have ctrl := handler.control
    have status := call.resume spills failed
    exact paid.before.reject ⟨_, same.range,
      (status.failed ctrl.finish.status ctrl.finish.image (by decide) (by decide)).free
        ctrl.finish.status ctrl.finish.exit ctrl.finish.image⟩
  have run := code.run handler.move.move.entry.toLayout handler.move.image hit active state
    keySpan keySafe sigSpan sigSafe msgSpan msgSafe physical
  let width := (VM.schnorrParams st.curve).1
  let cost := (VM.schnorrParams st.curve).2
  change ServiceRun _ _ _ (if pk.length ≠ width ∨ signature.length ≠ 2*width ∨ data.length ≠ 32
    then none else if (dispatchState st).remaining < cost then none
    else signatureCheck (dispatchState st) b cost (svc.schnorr st.curve pk signature data)) _
  dsimp only at run
  split <;> rename_i bad
  · rw [if_pos bad] at run
    exact ServiceRun.reject (reject run)
  rw [if_neg bad] at run
  have := dispatchState.balance paid.before.balance.symm paid.funded
  split <;> rename_i short
  · rw [if_pos (show (Batch.unitCost work).remaining.toNat < cost by omega)] at run
    exact ServiceRun.reject (reject run)
  rw [if_neg (show ¬(Batch.unitCost work).remaining.toNat < cost by omega)] at run
  apply Link.ThroughServices.bind run
  intro back result
  exact (handler.schnorrCheck (args := args) (rest := rest) claim paid call spills same ready
    active.stack.top (Nat.le_of_not_gt short) result).services

theorem BaseHandler.schnorr
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (packed : PackedCode e.text e.start byte policy slice product bank)
    (input : PolicyOp.Schnorr.ReadCode e.text e.bytes e.addr policy sites.operand)
    (code : PolicyOp.Schnorr.Code (loadLinked e.text 0) policy)
    (claim : PolicyOp.Schnorr.ClaimCode (loadLinked e.text 0) policy sites.source)
    (model : SchnorrEffects svc.schnorr effects) (family : b.toNat/16 = 11)
    (paid : Paid e (invariant e (Cells e lengths storage)) k pos b
      ([36,l,r,msg] ++ rest) st s a z work calls cursor w)
    (view : ServiceView e svc st a) :
    ServiceRun svc (e.model (invariant e (Cells e lengths storage)) effects defs) s
      (effects.ordinary k.ids pos b [36,l,r,msg] (dispatchState st))
      (e.live (invariant e (Cells e lengths storage)) k (pos+1+4) rest) := by
  rw [model.run _ _ _ _ _ _ (dispatchState st) family paid.data.2.clean]
  have iff : overlong 36 (l::r::msg::rest) = true ↔ l < 15 ∧ r < 15 ∧ msg < 15 := by
    simp only [overlong, beq_self_eq_true, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq,
      and_assoc]
    rfl
  split
  · rename_i bad
    have step := paid.op
    rw [handler.origin] at step
    obtain ⟨m, change, status⟩ := step.overlongReject packed handler.ctrl.entry
      (Suspended.rest_after paid.before.head) family (iff.mpr bad)
    have ctrl := handler.control
    exact ServiceRun.reject (paid.before.reject ⟨m,
      (change.before.trans paid.writes).control.range,
      (status.failed ctrl.finish.status ctrl.finish.image (by decide) (by decide)).free
        ctrl.finish.status ctrl.finish.exit ctrl.finish.image⟩)
  rename_i ok
  have canonical := Bool.eq_false_iff.mpr (mt iff.mp ok)
  exact handler.schnorrRun (args := [36,l,r,msg]) (rest := rest) code claim
    (handler.schnorrRead packed input family canonical paid) paid view

theorem BaseHandler.shortSchnorr {x y : UInt8}
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (short : ShortCode e.text e.start byte policy)
    (input : PolicyOp.Schnorr.ReadCode e.text e.bytes e.addr policy sites.operand)
    (code : PolicyOp.Schnorr.Code (loadLinked e.text 0) policy)
    (claim : PolicyOp.Schnorr.ClaimCode (loadLinked e.text 0) policy sites.source)
    (model : SchnorrEffects svc.schnorr effects)
    (paid : Paid e (invariant e (Cells e lengths storage)) k pos 0x54 (x::y::rest)
      st s a z work calls cursor w)
    (view : ServiceView e svc st a) :
    ServiceRun svc (e.model (invariant e (Cells e lengths storage)) effects defs) s
      (effects.ordinary k.ids pos 0x54 [x,y] (dispatchState st))
      (e.live (invariant e (Cells e lengths storage)) k (pos+3) rest) := by
  rw [model.short _ _ _ _ (dispatchState st) paid.data.2.clean]
  exact handler.schnorrRun (args := [x,y]) (rest := rest) code claim
    (handler.shortRead short input paid) paid view

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
