import WalkExecAllBankFields
import WalkExecAllSliceEntry
import WalkExecAllSegmentCursor
import ExecBankDecode

/-! Pass the paid packed call through the bank prologue and consume the ID
  only when it is explicit. The bank limits come from the current pool. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open ReleaseBatch ReleaseControl Verifier CSource.Charge BankSemantics

variable {e : Main} {k : Scope} {st : State} {s : Cpu} {v w : Registers}
  {m z a : RAM} {lengths storage slots pos cursor pc start id : Nat}
  {b kind : UInt8} {work : Work} {calls : UInt32} {bs tail : Bytes}
  {policy take reader writer cell byte slice product : Nat} {sites : BaseSites} {site : BatchId.Site}

variable (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)

include handler

theorem BaseHandler.bankEnter
    (packed : PackedCode e.text e.start byte policy slice product start)
    (layout : BankOp.Layout (loadLinked e.text 0) start)
    (code : BankOp.DecodeCode (loadLinked e.text 0) start)
    (range : 64 ≤ kind.toNat ∧ kind.toNat ≤ 166)
    (header : Header kind id bs tail)
    (paid : Paid e (invariant e (Cells e lengths storage)) k pos b (kind::bs)
      st s a z work calls cursor w)
    (before : BeforeArgs e.v m a)
    (initial : PackedEntry e 528 start k pos b kind bs s w m (Batch.unitCost work) (calls+1)) :
    ∃ v pc h, SliceCaller e v pc b h ∧
      WriteState e lengths storage k (pos+2+bs.length-tail.length) tail (dispatchState st)
        h (Batch.unitCost work) (calls+1) cursor ∧
      BankOp.Decoded e.text e.domain s v pc start h kind id := by
  obtain ⟨_, _, fuel, v, saved, call, state, input, hit⟩ := initial
  let pc := packedResume e.start 528
  have caller : SliceCaller e v pc b m := by
    refine ⟨call.top.trans saved.args.sp, call.machine.trans saved.call.machine,
      call.reader.trans saved.call.reader, call.dst, ?_⟩
    intro back r ok same answer
    obtain ⟨_, u, held, value, out⟩ := answer
    rw [← value]
    exact (saved.keep same).packedReturn (route := 528) packed held out
  have entry := handler.ctrl.entry
  have := entry.low
  have := caller.sp
  have stack : BankOp.Stack e.domain v pc := by
    refine ⟨call.fits, call.resume, by omega, ?_⟩
    intro i lo hi
    unfold BankOp.base at lo hi
    exact entry.stack i (by omega) (by omega)
  obtain ⟨frame, next⟩ := layout.enter handler.move.image hit stack
  have spills : WalkSpills e.v (BankOp.saved v m) m :=
    fun i area => BankOp.saved.keep stack.room (by omega)
  have read : ReadStep e.v m a := fun i area cur fee => before i (by omega) cur fee
  have free : bodyCost (Batch.unitCost work) 0 = Batch.unitCost work := by simp [bodyCost]
  rw [← free] at state
  have current := paid.writeState (args := [kind]) (rest := bs)
    entry handler.space handler.arena (Nat.zero_le _) read state
  rw [free] at current
  have ready : WriteState e lengths storage k (pos+2) bs (dispatchState st)
      (BankOp.saved v m) (Batch.unitCost work) (calls+1) cursor :=
    current.scratch entry handler.space handler.arena handler.origin
      fun i away => BankOp.saved.keep stack.room (by unfold BankOp.base; omega)
  cases header with
  | short small =>
    rw [Nat.add_sub_cancel]
    exact ⟨v, pc, _, caller.keep spills, ready,
      code.short handler.move.image next frame call.kind range.1 small⟩
  | long i long =>
    have rd := caller.reader
    obtain ⟨mapped, wire, data⟩ := ready.segmentRead entry rd
    have advanced := ready.segmentAdvance handler rd
    rw [List.length_cons, show pos+2+(tail.length+1)-tail.length = pos+2+1 by omega]
    refine ⟨v, pc, _, (caller.keep spills).keep ?_, advanced,
      code.extended handler.move.image next frame call.kind long (by omega) mapped wire data⟩
    exact fun i area => store_outside _ _ _ _ _ (by omega)

theorem BaseHandler.bankDispatch
    (layout : BankOp.Layout (loadLinked e.text 0) start)
    (code : BankOp.Dispatch (loadLinked e.text 0) e.bytes e.addr start)
    (range : 64 ≤ kind.toNat ∧ kind.toNat ≤ 166)
    (ready : WriteState e lengths storage k pos tail st m work calls cursor)
    (caller : SliceCaller e v pc b m)
    (decoded : BankOp.Decoded e.text e.domain s v pc start m kind id) :
    let op := opcode kind.toNat id
    let selected := bankId kind.toNat id
    if selected < st.banks.length then
      ∃ fuel u, BankOp.Active e.domain v u pc m selected op (poolBase e.v) ∧
        Link.AtPC e.text e.domain s fuel (start+BankOp.arm op) u m
    else e.result none s := by
  obtain ⟨_, w, selected, hit⟩ := decoded
  have entry := handler.ctrl.entry
  have := caller.sp
  have := entry.low
  have := caller.machine
  have := entry.machine
  have := entry.room
  have same := RangeWrites.refl e.v m
  let probe := put v 12 (BankOp.base v+16)
  have banks := ready.cells.banks same.store same (t := probe) caller.machine (by
    change e.v 2-writerDepth ≤ BankOp.base v+16 ∧ BankOp.base v+16+16 ≤ e.v 2
    unfold BankOp.base
    omega)
  have gate := code.run layout handler.move.image hit selected (valid range)
    ready.state.rom.toRodata (by omega) (fun i lo hi => entry.mapped i (by omega) (by omega))
    banks.pointer banks.room banks.mapped banks.count banks.bound
  dsimp only
  split
  · rename_i ok
    rw [if_pos ok] at gate
    obtain ⟨u, live, arrive⟩ := gate
    exact ⟨_, u, live, arrive⟩
  rename_i bad
  rw [if_neg bad] at gate
  have status := caller.status (fun _ _ => rfl) gate
  have finish := handler.control.finish
  have failed := status.failed finish.status finish.image (by decide) (by decide)
  exact ⟨m, failed.free finish.status finish.exit finish.image, ready.kept, by simp⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
