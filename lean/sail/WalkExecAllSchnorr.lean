import WalkExecAllSchnorrWrite
import WalkExecAllSchnorrModel
import WalkExecAllServiceView

/-! Replay all three selectors and every service result through the
  final register or bank write under the physical access invariant. -/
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

variable {svc : Link.Services} {byte slice product bank putBool : Nat} {l r msg : UInt8}

theorem BaseHandler.schnorr
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (packed : PackedCode e.text e.start byte policy slice product bank)
    (input : PolicyOp.Schnorr.ReadCode e.text e.bytes e.addr policy sites.operand)
    (code : PolicyOp.Schnorr.Code (loadLinked e.text 0) policy putBool)
    (put : PolicyOp.PutBool.Code (loadLinked e.text 0) putBool writer)
    (write : ValueWriter e lengths storage effects defs writer)
    (model : SchnorrEffects svc.schnorr effects) (family : b.toNat/16 = 11)
    (paid : Paid e (invariant e (Cells e lengths storage)) k pos b
      ([36,l,r,msg] ++ rest) st s a z work calls cursor w)
    (view : ServiceView e svc st a) :
    ServiceRun svc (e.model (invariant e (Cells e lengths storage)) effects defs) s
      (effects.ordinary k.ids pos b [36,l,r,msg] (dispatchState st))
      (e.live (invariant e (Cells e lengths storage)) k (pos+1+4) rest) := by
  have read := handler.schnorrRead packed input family paid
  rw [model.run _ _ _ _ _ _ (dispatchState st) family paid.data.2.clean, schnorrResult]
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
  obtain ⟨_,t,m,_,_,_,_,_,saved,call,spills,same,ready,active,state,
    keySpan,keySafe,sigSpan,sigSafe,msgSpan,msgSafe,hit⟩ := read
  obtain ⟨_,physical⟩ := view.access handler.ctrl.entry same (call.machine.trans saved.call.machine)
    (call.top.trans saved.args.sp)
  have reject (failed : PolicyOp.Answer e.text e.domain s t (e.start+357) m false) :
      e.result none s := by
    have ctrl := handler.control
    have status := saved.packedPolicyStatus ctrl.effect spills failed
    exact paid.before.reject ⟨_, same.range,
      (status.failed ctrl.finish.status ctrl.finish.image (by decide) (by decide)).free
        ctrl.finish.status ctrl.finish.exit ctrl.finish.image⟩
  have run := code.run handler.move.move.entry.toLayout handler.move.image hit active state
    keySpan keySafe sigSpan sigSafe msgSpan msgSafe physical
  let width := (VM.schnorrParams st.curve).1
  let cost := (VM.schnorrParams st.curve).2
  change ServiceRun _ _ _ (if pk.length ≠ width ∨ signature.length ≠ 2*width ∨ data.length ≠ 32
    then none else if (dispatchState st).remaining < cost then none
    else signatureWrite (dispatchState st) b cost (svc.schnorr st.curve pk signature data)) _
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
  exact (handler.schnorrWrite code.unary put write paid saved call spills same ready
    active.stack.top (Nat.le_of_not_gt short) result).services

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
