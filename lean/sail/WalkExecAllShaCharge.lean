import WalkExecAllShaDebit

/-! The receipt is debited once before either hash route. The implicit
  finalize byte selects the digest callback and every other mode
  continues through the linked SHA-256 implementation. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

open Verifier

set_option maxRecDepth 32768
set_option maxHeartbeats 260000

open ReleaseBatch ReleaseControl Verifier CSource.Charge

variable {e : Main} {lengths storage slots start policy take reader writer cell ext word txget : Nat}
  {site : BatchId.Site} {sites : BaseSites} {defs : List Routine}
  {svc : Link.Services} {host : ReleaseMachine.Host}
  {k : Scope} {pos cursor fuel : Nat} {b field sel : UInt8} {args rest xs : Bytes} {work : Work}
  {calls : UInt32} {w t u v : Registers} {a m z : RAM} {s : Cpu} {st : State}
open ExtensionOp ExtensionOp.Stream Extensions.StreamingSha

variable {f : Fields} {raw : Bytes} {parts : List Bytes} {ptr sha : Nat}

theorem BaseHandler.streamMode
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (code : Stream.ChargeCode (loadLinked e.text 0) ext)
    (h : StreamBudget e t u m f ptr raw parts work)
    (hit : Link.AtPC e.text e.domain s fuel (ext+436)
      (debitRegs rv u work.spent.toNat e.workspace (fieldWord f) 0 ptr) m)
    (encoding : Encoding args f) :
    ∃ v n, StreamCharged e t v m f ptr raw parts ∧
      Link.AtPC e.text e.domain s n (if flag f = 160 then ext+439 else ext+483) v m := by
  let r := debitRegs rv u work.spent.toNat e.workspace (fieldWord f) 0 ptr
  let v := modeRegs rv r
  have frame : ExtensionOp.Frame e.domain t v (e.start+144) m := by
    unfold v modeRegs r debitRegs
    iterate 11 refine ExtensionOp.Frame.put ?_ _ _ (by decide)
    exact h.frame
  obtain ⟨mode,final,framed⟩ := fieldWord.unpack encoding
  have bit : rv.mask (v 15) 1 = f.framed.toNat := by
    change rv.mask (rv.right (fieldWord f) 24) 1 = _
    rw [framed]
    cases f.framed <;> rfl
  have current : StreamCharged e t v m f ptr raw parts :=
    ⟨frame,h.machine,h.dst,h.count,h.size,h.headers,rfl,mode,final,bit,h.signed,h.update,
      h.blocks,h.fields,h.span⟩
  have test := code.mode rv r
  dsimp only at test
  rw [show r 12 = fieldWord f from rfl,mode,show rv.plus 0 160 = 160 from rfl] at test
  by_cases direct : flag f = 160
  · rw [if_pos direct]
    rw [if_neg (not_not_intro direct)] at test
    exact ⟨_,_,current,hit.then_tail handler.move.image (by decide) test⟩
  rw [if_neg direct]
  rw [if_pos direct] at test
  exact ⟨_,_,current,hit.then_tail handler.move.image (by decide) test⟩

theorem BaseHandler.streamCharge
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (code : Stream.ChargeCode (loadLinked e.text 0) ext)
    (finish : Stream.FinishCode (loadLinked e.text 0) ext sha writer)
    (layout : ExtensionOp.Layout (loadLinked e.text 0) ext)
    (external : readLE e.initial 8 e.workspace = 0)
    (ready : WriteState e lengths storage k pos rest st m work calls cursor)
    (caller : WalkCaller e.domain e.v w t e.caller e.pc m e.site e.owner)
    (machine : t 10 = e.v 10)
    (current : StreamReady e t u m f ptr raw parts)
    (hit : Link.AtPC e.text e.domain s fuel (ext+275) u m)
    (encoding : Encoding args f)
    (count : parts.length ≤ 64) (bound : parts.flatten.length ≤ 520 * parts.length) :
    if streamCost f raw parts ≤ st.remaining then
      ∃ v n, StreamCharged e t v (receipt t m (bodyCost work (streamCost f raw parts))) f ptr raw parts ∧
        Link.AtPC e.text e.domain s n (if flag f = 160 then ext+439 else ext+483) v
          (receipt t m (bodyCost work (streamCost f raw parts)))
    else e.result none s := by
  have checked := handler.streamBudget code finish layout ready caller machine current hit
    encoding count bound
  split
  · rename_i paid
    rw [if_pos paid] at checked
    obtain ⟨v,n,live,next⟩ := checked
    have entry := handler.ctrl.entry
    have := entry.machine
    have := entry.top
    have := entry.high
    have := caller.inner.top.trans caller.args.sp
    have above : t 2 ≤ t 10 := by omega
    have enough : streamCost f raw parts ≤ work.remaining.toNat := by
      rw [ready.state.budget.balance.symm.trans ready.words.remaining]
      exact paid
    have debit := handler.streamDebit code external ready machine above live next enough
    exact handler.streamMode code (live.charged above machine) debit encoding
  rw [if_neg (by assumption)] at checked
  exact checked

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
