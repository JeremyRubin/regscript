import WalkExecAllBaseCharge
import WalkExecAllBaseMemory
import WalkExecAllDigitsFinish
import ExecSighashFlag

/-! Charge and resolve the SIGHASH type, carrying the advanced
  reader and the full machine state into the cache lookup. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl Verifier CSource.Charge

variable {e : Main} {k : Scope} {st : State} {s : Cpu} {w t u q : Registers}
  {a z m h : RAM} {lengths storage slots pos cursor fuel : Nat}
  {b operand : UInt8} {work : Work} {calls : UInt32} {rest : Bytes}
  {policy writer cell take reader : Nat} {sites : BaseSites} {site : BatchId.Site}

theorem sighashFields {args : Bytes} (initial : BaseOperands b args rest)
    (family : b.toNat/16 = 13) : ∃ operand, args = [operand] := by
  have scanned : Wire.fixed 1 (args++rest) = some (.op args rest) := by
    cases initial with
    | shared _ read => simpa [Wire.frame, family] using read
    | _ => omega
  exact List.length_eq_one_iff.mp (fixedWidth scanned)

variable (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)

include handler

private theorem BaseHandler.sighashReject
    (ready : WriteState e lengths storage k pos rest st m work calls cursor)
    (caller : WalkCaller e.domain e.v w t e.caller e.pc m e.site e.owner)
    (answer : PolicyOp.Answer e.text e.domain s t (e.start+356) m false) :
    e.result none s := by
  have finish := handler.control.finish
  have status := baseStatus handler.links caller answer
  have failed := status.failed finish.status finish.image (by decide) (by decide)
  exact ⟨m,failed.free finish.status finish.exit finish.image,ready.kept,by simp⟩

private theorem BaseHandler.sighashLookup {r : Register}
    (ready : WriteState e lengths storage k pos rest st m work calls cursor)
    (abi : BaseArgs e.v t e.start b)
    (active : BaseOp.ByteCaller e.domain t u (e.start+356) m)
    (target : u 10 = t 10) (out : u 12 = BaseOp.base t+536)
    (input : SourceOp.Args u (sites.base+120) r.val.toUInt8)
    (hit : Link.AtPC e.text e.domain s fuel sites.source u m) :
    ∃ ptr, SourceOp.Back e.text e.domain s u (sites.base+120) 1
        (SourceOp.output u ptr (st.registers r).length m) ∧
      SourceOp.Borrow e.domain (SourceOp.output u ptr (st.registers r).length m) ptr
        (st.registers r) := by
  have := active.stack.top
  have src := handler.source ready.cells ready.state (ready.frames.ordinal ready.idle)
    abi target (by omega) input hit
  have index : r.val.toUInt8.toNat = r.val := Nat.mod_eq_of_lt (by have := r.isLt; omega)
  have reg : SourceOp.value st.registers st.banks k.ids.head? r.val.toUInt8 =
      some (st.registers r) := by
    unfold SourceOp.value
    rw [dif_pos (show r.val.toUInt8.toNat < 15 by rw [index]; exact r.isLt)]
    exact congrArg (fun i => some (st.registers i)) (Fin.ext index)
  rw [reg] at src
  obtain ⟨ptr,_,back,borrow,_⟩ := src
  exact ⟨ptr,back,borrow⟩

theorem BaseHandler.sighashFlag
    (code : BaseOp.Sighash.FlagCode (loadLinked e.text 0) sites.base sites.source)
    (paid : Paid e (invariant e (Cells e lengths storage)) k pos b ([operand]++rest)
      st s a z work calls cursor w)
    (before : BeforeArgs e.v m a)
    (initial : BaseEntry e sites.base k pos b [operand] rest s w t q m (Batch.unitCost work) (calls+1))
    (ready : BaseReady e sites 13 pos [operand] rest s t m) :
    if 25 ≤ (dispatchState st).remaining then
      match VM.hashType {registers := (dispatchState st).registers} operand with
      | none => e.result none s
      | some flag =>
        if (VM.CCrypto.sighashSlot flag).toNat < 7 then
          ∃ u n h, WriteState e lengths storage k (pos+2) rest
              {dispatchState st with remaining := (dispatchState st).remaining-25}
              h (bodyCost (Batch.unitCost work) 25) (calls+1) cursor ∧
            WalkCaller e.domain e.v w t e.caller e.pc h e.site e.owner ∧
            BaseOp.ByteCaller e.domain t u (e.start+356) h ∧
            u 14 = flag.toNat ∧ u 19 = (VM.CCrypto.sighashSlot flag).toNat ∧
            (if operand &&& 0x40 == 0 then
              u 12 = 2^64-1 ∧ Link.AtPC e.text e.domain s n (sites.base+498) u h
            else Link.AtPC e.text e.domain s n (sites.base+492) u h)
        else e.result none s
    else e.result none s := by
  obtain ⟨x,xs,u,fuel,args,_,active,_,_,field,hit⟩ := ready
  cases args
  have entry := handler.ctrl.entry
  obtain ⟨mapped,above,_,apart⟩ := initial.readerSpace entry handler.space
  have := initial.active.stack.top
  have input := BaseOp.readRAM.tail (pos := 16) initial.input (by omega) (by omega)
  obtain ⟨read,spills,current⟩ := initial.readState entry handler.space handler.arena
    handler.origin before paid (fun i outside rd =>
      BaseOp.readRAM.keep (pos := 16) i (by omega) rd) input
  have caller := initial.caller.keep spills
  have balance := dispatchState.balance paid.before.balance.symm paid.funded
  let h := BaseOp.readRAM t 16 (pos+1+([operand]++rest).length) ([operand]++rest) m
  let fee := bodyCost (Batch.unitCost work) 25
  have charged (enough : 25 ≤ (dispatchState st).remaining)
      {out : RAM} (same : ∀ i, i < BaseOp.base t+536 ∨ BaseOp.base t+552 ≤ i →
        out i = receipt t h fee i) :=
    handler.charge (args := [operand]) (rest := rest) paid current read caller initial.abi enough
      (h := out) (fun i away => same i (by omega))
  have result := code.resolve (file := (dispatchState st).registers) (operand := operand)
    handler.links.code handler.links.entry.toLayout handler.move.image hit active field
    (fun i lo hi => mapped i (by omega) (by omega)) (fun i lo hi => mapped i (by omega) (by omega))
    (handler.machine initial.abi current.state.budget)
    (fun enough _ _ r frame target out abi call =>
      handler.sighashLookup (r := r)
        (st := {dispatchState st with remaining := (dispatchState st).remaining-25})
        (charged (by rw [balance]; exact enough) (out := receipt t h fee) (fun _ _ => rfl)).1
        initial.abi frame target out abi call)
  rw [← balance] at result
  split <;> rename_i enough
  case isFalse =>
    rw [if_neg enough] at result
    exact handler.sighashReject current caller result
  rw [if_pos enough] at result
  have reject (bad : ∃ out : RAM,
      (∀ i, i < BaseOp.base t+536 ∨ BaseOp.base t+552 ≤ i → out i = receipt t h fee i) ∧
      PolicyOp.Answer e.text e.domain s t (e.start+356) out false) : e.result none s := by
    obtain ⟨_,same,failed⟩ := bad
    obtain ⟨next,kept⟩ := charged enough same
    exact handler.sighashReject next kept failed
  cases kind : VM.hashType {registers := (dispatchState st).registers} operand with
  | none =>
    rw [kind] at result
    exact reject result
  | some flag =>
    rw [kind] at result
    simp only [BaseOp.Sighash.FlagResult] at result
    split at result <;> rename_i valid
    · simp only [if_pos valid]
      obtain ⟨_,_,_,same,live⟩ := result
      obtain ⟨next,kept⟩ := charged enough same
      exact ⟨_,_,_,next,kept,live⟩
    simp only [if_neg valid]
    exact reject result

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
