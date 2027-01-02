import WalkExecAllShaCost

namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

open Verifier

set_option maxRecDepth 32768
set_option maxHeartbeats 900000

open ReleaseBatch ReleaseControl Verifier CSource.Charge

variable {e : Main} {lengths storage slots start policy take reader writer cell ext word txget : Nat}
  {site : BatchId.Site} {sites : BaseSites} {defs : List Routine}
  {svc : Link.Services} {host : ReleaseMachine.Host}
  {k : Scope} {pos cursor fuel : Nat} {b field sel : UInt8} {args rest xs : Bytes} {work : Work}
  {calls : UInt32} {w t u v : Registers} {a m z : RAM} {s : Cpu} {st : State}
open ExtensionOp ExtensionOp.Stream Extensions.StreamingSha

variable {f : Fields} {raw : Bytes} {parts : List Bytes} {ptr sha : Nat}

structure StreamCharged (e : Main) (t v : Registers) (m : RAM) (f : Fields) (ptr : Nat)
    (raw : Bytes) (parts : List Bytes) : Prop where
  frame : ExtensionOp.Frame e.domain t v (e.start+144) m
  machine : v 8 = t 10
  dst : v 9 = t 13
  count : v 18 = parts.length
  size : v 19 = raw.length
  headers : v 11 = 8 * parts.length
  arg : v 10 = ptr
  mode : v 12 = flag f
  final : v 14 = 128 * (streamFinal f).toNat
  framing : rv.mask (v 15) 1 = f.framed.toNat
  signed : v 22 = rv.signed 8 (flag f)
  update : rv.signedKey (v 22) ≥ rv.signedKey 0 ↔ streamFinal f = false
  blocks : v 23 = streamBlocks f raw parts
  fields : Stream.Metadata t m (flag f) f.width f.count f.framed
  span : StreamSpan e t m ptr raw

structure StreamBudget (e : Main) (t v : Registers) (m : RAM) (f : Fields) (ptr : Nat)
    (raw : Bytes) (parts : List Bytes) (work : Work) : Prop where
  frame : ExtensionOp.Frame e.domain t v (e.start+144) m
  machine : v 8 = t 10
  dst : v 9 = t 13
  count : v 18 = parts.length
  size : v 19 = raw.length
  headers : v 11 = 8 * parts.length
  remaining : v 10 = work.remaining.toNat
  cost : v 12 = streamCost f raw parts
  signed : v 22 = rv.signed 8 (flag f)
  update : rv.signedKey (v 22) ≥ rv.signedKey 0 ↔ streamFinal f = false
  blocks : v 23 = streamBlocks f raw parts
  fields : Stream.Metadata t m (flag f) f.width f.count f.framed
  span : StreamSpan e t m ptr raw

theorem BaseHandler.streamBudget
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (code : Stream.ChargeCode (loadLinked e.text 0) ext)
    (finish : Stream.FinishCode (loadLinked e.text 0) ext sha writer)
    (layout : ExtensionOp.Layout (loadLinked e.text 0) ext)
    (ready : WriteState e lengths storage k pos rest st m work calls cursor)
    (caller : WalkCaller e.domain e.v w t e.caller e.pc m e.site e.owner)
    (machine : t 10 = e.v 10)
    (current : StreamReady e t u m f ptr raw parts)
    (hit : Link.AtPC e.text e.domain s fuel (ext+275) u m)
    (encoding : Encoding args f)
    (count : parts.length ≤ 64) (bound : parts.flatten.length ≤ 520 * parts.length) :
    if streamCost f raw parts ≤ st.remaining then
      ∃ v n, StreamBudget e t v m f ptr raw parts work ∧ Link.AtPC e.text e.domain s n (ext+285) v m
    else e.result none s := by
  have entry := handler.ctrl.entry
  have := entry.room
  have := entry.machine
  have := current.frame.stack.top
  have := current.frame.stack.fits 2
  obtain ⟨blocks,cost,update⟩ := streamFee encoding current count bound
  let v := feeRegs rv u (flag f) work.remaining.toNat
  have image := handler.move.image
  have next : Link.AtPC e.text e.domain s (fuel+10)
      (if work.remaining.toNat < streamCost f raw parts then ext+517 else ext+285) v m := by
    apply hit.then_segment image (by decide)
    rw [code.fee,current.frame.sp,current.machine,
      show rv.plus (ExtensionOp.base t) 1236 = ExtensionOp.base t+1236 from Nat.mod_eq_of_lt (by omega),
      show rv.plus (t 10) 20 = t 10+20 from Nat.mod_eq_of_lt (by omega)]
    have remaining : readLE m 4 (t 10+20) = work.remaining.toNat := by
      rw [machine]
      exact ready.state.budget.balance
    refine Link.Reaches.load (fun i lo hi => current.frame.stack.mapped i (by omega) (by omega))
      current.fields.modeByte <| Link.Reaches.load
      (fun i lo hi => entry.mapped i (by omega) (by omega)) remaining ?_
    dsimp only
    rw [cost]
    split <;> exact Link.Reaches.tail _ _ _ _
  have frame : ExtensionOp.Frame e.domain t v (e.start+144) m := by
    unfold v feeRegs
    iterate 9 refine ExtensionOp.Frame.put ?_ _ _ (by decide)
    exact current.frame
  have left := ready.state.budget.balance.symm.trans ready.words.remaining
  split
  · rename_i funded
    rw [if_neg (by omega)] at next
    exact ⟨v,_,⟨frame,current.machine,current.dst,current.count,current.size,current.headers,rfl,
      cost,rfl,update,blocks,current.fields,current.span⟩,next⟩
  rw [if_pos (by omega)] at next
  have last := next.then_tail image (by decide) (finish.failure rv _)
  exact handler.extensionReject layout caller (frame.put 10 _ (by decide)) rfl last ready.kept

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
