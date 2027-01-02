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

open BaseOp.Sighash

/-- The tag is only peeked at by the walk switch. The base operation
    still owns the byte read, including the reader position update. -/
theorem Paid.sighashEntry {inv : DataInvariant}
    (paid : Paid e inv k pos b ([operand] ++ rest) st s a z work calls cursor w)
    (code : BaseReads e.text e.bytes e.addr e.start sites.base sites.byte)
    (entry : DequeCaller e.domain e.v e.caller e.pc)
    (family : b.toNat / 16 = 13) (low : operand.toNat ≤ 47) :
    ∃ m t r, BeforeArgs e.v m a ∧ BaseEntry e sites.base k pos b [operand] rest s w t r m
      (Batch.unitCost work) (calls+1) 423 := by
  have state := paid.op.state
  have head := Suspended.rest_after paid.before.head
  have first := paid.op.hit
  rw [Scope.afterByte paid.before.head] at state head first
  obtain ⟨caller,input⟩ := paid.op.call.active paid.op.args entry state.driver
  rw [head] at input
  obtain ⟨_,v,frame,f,_,hit⟩ := code.unary.peek code.exit.image family first caller input
    (by simp [Scope.reader]; omega)
  rw [if_neg (by omega)] at hit
  have branch := code.flags v
  rw [f.mode, if_pos paid.op.call.execute] at branch
  have setup := (hit.then_tail code.exit.image (by decide) branch).then_tail
    code.exit.image (by decide) (code.flagSetup rv v)
  have enter := setup.then_tail code.exit.image (by decide) (RV64.Replay.direct_call code.flagCall _)
  let t := put (put (put (put v 11 (rv.plus (v 12) 0)) 12 (rv.plus 0 13)) 10
    (rv.plus (v 19) 0)) 1 (address (e.start+423))
  have inner : Frame e.domain w (e.site+216) t z := by
    unfold t
    iterate 4 refine Frame.write ?_ _ _ (by decide)
    exact frame
  have saved : WalkCaller e.domain e.v w t e.caller e.pc z e.site e.owner :=
    ⟨paid.op.args, paid.op.call, paid.op.frame, inner⟩
  have rd : t 11 = w 12 := by
    change rv.plus (v 12) 0 = w 12
    rw [f.rd]; exact Nat.mod_eq_of_lt (paid.op.args.fits 12)
  have abi : BaseArgs e.v t e.start b 423 := by
    refine ⟨?_, rfl, inner.top.trans paid.op.args.sp, ?_, rd.trans paid.op.call.reader, ?_, ?_⟩
    · obtain ⟨_, _, ready, _⟩ := enter
      exact inner.nested_fits paid.op.args.fits (.refl _) ready
    · change rv.plus (v 19) 0 = e.v 10
      rw [f.machine, show rv.plus (w 10) 0 = w 10 from Nat.mod_eq_of_lt (paid.op.args.fits 10)]
      exact paid.op.call.machine
    · rw [family]; rfl
    · exact f.dst.trans (Nat.and_two_pow_sub_one_eq_mod _ 4)
  obtain ⟨spills,current⟩ := abi.savedState entry state
  have stack := abi.stack entry
  obtain ⟨r, active, selected⟩ := code.entry.run (i := ⟨b.toNat / 16, by omega⟩)
    code.exit.image enter stack abi.op (code.table current.rom.toRodata)
  have := stack.top
  have := abi.sp
  have changes : VisitWrites e.v (BaseOp.saved t z) z :=
    fun i away _ => BaseOp.saved.keep stack.room (by omega)
  obtain ⟨after,read⟩ := paid.op.call.active paid.op.args entry current.driver
  rw [head, ← rd] at read
  exact ⟨_, t, r, changes.before.trans paid.writes, .sighash family rfl, saved.keep spills,
    abi, current, active, by rw [rd]; exact after.header, after.program, read, _, selected⟩

variable (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)

include handler

private theorem BaseHandler.sighashReject
    (ready : WriteState e lengths storage k pos rest st m work calls cursor)
    (caller : WalkCaller e.domain e.v w t e.caller e.pc m e.site e.owner)
    (answer : PolicyOp.Answer e.text e.domain s t (e.start+423) m false) :
    e.result none s := by
  have finish := handler.control.finish
  have status := sighashStatus handler.links caller answer
  have failed := status.failed finish.status finish.image (by decide) (by decide)
  exact ⟨m,failed.free finish.status finish.exit finish.image,ready.kept,by simp⟩

private theorem BaseHandler.sighashLookup {sel : UInt8}
    (bound : sel.toNat ≤ 15)
    (ready : WriteState e lengths storage k pos rest st m work calls cursor)
    (abi : BaseArgs e.v t e.start b 423)
    (active : BaseOp.ByteCaller e.domain t u (e.start+423) m)
    (target : u 10 = t 10) (out : u 12 = BaseOp.base t+528)
    (input : SourceOp.Args u (sites.base+355) sel)
    (hit : Link.AtPC e.text e.domain s fuel sites.source u m) :
    SourceOp.Reads e.text e.domain s u (sites.base+355) m
      (if h : sel.toNat < 15 then some (st.registers ⟨sel.toNat,h⟩) else none) := by
  have := active.stack.top
  have src := handler.source ready.cells ready.state (ready.frames.ordinal ready.idle)
    abi target (by omega) input hit
  by_cases reg : sel.toNat < 15
  · rw [SourceOp.value, dif_pos reg] at src
    rw [dif_pos reg]
    obtain ⟨ptr,_,back,borrow,clear,_⟩ := src
    exact ⟨ptr,back,borrow,clear⟩
  rw [dif_neg reg]
  have eq : sel = 15 := UInt8.toNat_inj.mp (by change sel.toNat = 15; omega)
  subst sel
  exact src

theorem BaseHandler.sighashFlag
    (code : BaseOp.Sighash.FlagCode (loadLinked e.text 0) sites.base sites.source)
    (paid : Paid e (invariant e (Cells e lengths storage)) k pos b ([operand]++rest)
      st s a z work calls cursor w)
    (before : BeforeArgs e.v m a)
    (initial : BaseEntry e sites.base k pos b [operand] rest s w t q m (Batch.unitCost work) (calls+1) 423)
    (family : b.toNat / 16 = 13) (low : operand.toNat ≤ 47) :
    if 25 ≤ (dispatchState st).remaining then
      match VM.hashType {registers := (dispatchState st).registers} (expanded operand) with
      | none => e.result none s
      | some flag =>
        if (VM.CCrypto.sighashSlot flag).toNat < 7 then
          ∃ u n h, WriteState e lengths storage k (pos+2) rest
              {dispatchState st with remaining := (dispatchState st).remaining-25}
              h (bodyCost (Batch.unitCost work) 25) (calls+1) cursor ∧
            WalkCaller e.domain e.v w t e.caller e.pc h e.site e.owner ∧
            BaseOp.ByteCaller e.domain t u (e.start+423) h ∧
            rv.mask (u 11) 255 = flag.toNat ∧ u 19 = (VM.CCrypto.sighashSlot flag).toNat ∧
            (if expanded operand &&& 0x40 == 0 then
              u 12 = 2^64-1 ∧ Link.AtPC e.text e.domain s n (sites.base+482) u h
            else Link.AtPC e.text e.domain s n (sites.base+375) u h)
        else e.result none s
    else e.result none s := by
  obtain ⟨_,first⟩ := initial.hit
  rw [family] at first
  have := initial.abi.sp
  have := initial.abi.reader
  obtain ⟨u,back,next⟩ := handler.links.code.sighash.run handler.links.leaf first
    initial.active.byteCaller (by decide) (by omega) initial.header (fun _ => initial.wire) initial.input
  have test := handler.links.code.sighashCheck u
  have ok : u 10 = 1 := back.result
  rw [if_neg (by omega)] at test
  have hit := next.then_tail handler.move.image (by decide) test
  have entry := handler.ctrl.entry
  obtain ⟨mapped,above,_,apart⟩ := initial.readerSpace entry handler.space
  have := initial.active.stack.top
  have input := BaseOp.readRAM.tail (pos := 8) initial.input (by omega) (by omega)
  obtain ⟨read,spills,current⟩ := initial.readState entry handler.space handler.arena
    handler.origin before paid (fun i outside rd =>
      BaseOp.readRAM.keep (pos := 8) i (by omega) rd) input
  have caller := initial.caller.keep spills
  have balance := dispatchState.balance paid.before.balance.symm paid.funded
  let h := BaseOp.readRAM t 8 (pos+1+([operand]++rest).length) ([operand]++rest) m
  let fee := bodyCost (Batch.unitCost work) 25
  have charged (enough : 25 ≤ (dispatchState st).remaining)
      {out : RAM} (same : ∀ i, i < BaseOp.base t+528 ∨ BaseOp.base t+544 ≤ i →
        out i = receipt t h fee i) :=
    handler.charge (args := [operand]) (rest := rest) paid current read caller initial.abi enough
      (h := out) (fun i away => same i (by omega))
  have result := code.resolve (file := (dispatchState st).registers) (operand := operand)
    handler.links.code handler.links.entry.toLayout handler.move.image hit back.toByteCaller BaseOp.readRAM.value low
    (fun i lo hi => mapped i (by omega) (by omega)) (fun i lo hi => mapped i (by omega) (by omega))
    (handler.machine initial.abi current.state.budget)
    (fun enough _ _ sel bound frame target out abi call =>
      handler.sighashLookup (sel := sel) bound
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
      (∀ i, i < BaseOp.base t+528 ∨ BaseOp.base t+544 ≤ i → out i = receipt t h fee i) ∧
      PolicyOp.Answer e.text e.domain s t (e.start+423) out false) : e.result none s := by
    obtain ⟨_,same,failed⟩ := bad
    obtain ⟨next,kept⟩ := charged enough same
    exact handler.sighashReject next kept failed
  cases kind : VM.hashType {registers := (dispatchState st).registers} (expanded operand) with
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
