import WalkExecAllSegmentCursor
import WalkExecAllPushEntry
import ExecExtensionPool

/-! Numeric selectors in extension helpers use the live register file,
  bank rows and current ordinal. Their own stack writes leave that
  source view unchanged across repeated calls. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

open ReleaseBatch ReleaseControl Verifier CSource.Charge

set_option maxRecDepth 32768
set_option maxHeartbeats 1200000

variable {e : Main} {lengths storage slots start policy take reader writer cell ext word : Nat}
  {site : BatchId.Site} {sites : BaseSites} {defs : List Routine}
  {ctx : Extensions.TxGet.Context} {host : ReleaseMachine.Host}
  {k : Scope} {pos cursor fuel : Nat} {b : UInt8} {args rest : Bytes} {work : Work}
  {calls : UInt32} {w t u : Registers} {a m z : RAM} {s : Cpu} {st : State}

theorem BaseHandler.extensionWords {machine rd lo hi : Nat}
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (resolve : ExtensionOp.Word.Code (loadLinked e.text 0) word sites.byte sites.source)
    (back : address (word+17) < 2^64)
    (ready : WriteState e lengths storage k pos rest st m work calls cursor)
    (machineEq : machine = e.v 10) (readerEq : rd = e.v 2+10088)
    (floor : e.v 2-writerDepth ≤ lo) (top : hi ≤ e.v 2) :
    ExtensionOp.Words e.text e.domain word sites.byte sites.source lo hi machine rd m
      (SourceOp.value st.registers st.banks k.ids.head?) := by
  refine ⟨resolve, handler.links.leaf, back, ?_⟩
  intro s t a fuel sel same mac low high abi hit
  have entry := handler.ctrl.entry
  have ptr := mac.trans machineEq
  have inside : e.v 2-writerDepth ≤ t 12 ∧ t 12+16 ≤ e.v 2 := by omega
  let z : RAM := fun i => if i < lo ∨ hi ≤ i then m i else a i
  have current := ready.scratch entry handler.space handler.arena handler.origin
    (z := z) (fun i away => if_pos (by omega))
  have read : PolicyRead e.v a z := by
    intro i _ cursor
    unfold z
    split
    · exact same i (by assumption) (by omega)
    rfl
  have ordinal := current.frames.ordinal current.idle
  have state := current.state
  rw [handler.origin] at state
  have := handler.space.rom
  have data := state.operandInputs entry handler.move.constants (by omega) read ptr inside
  rw [ordinal] at data
  exact handler.ctrl.reads current.cells read.range ptr inside handler.move.select
    handler.access handler.move.image hit abi data

theorem BaseHandler.extensionPool {machine : Nat}
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (cells : Cells e lengths storage st m) (machineEq : machine = e.v 10) :
    ExtensionOp.Pool e.domain machine (poolBase e.v) st.banks.length m := by
  obtain ⟨pool, _⟩ := cells.pushPool handler.space (RangeWrites.refl e.v m)
  have entry := handler.ctrl.entry
  have := entry.machine
  have := entry.room
  rw [machineEq]
  exact ⟨by omega, fun i lo hi => entry.mapped i (by omega) (by omega),
    cells.regs.fields.pool, pool.room, pool.mapped, pool.count, pool.bound⟩

theorem WriteState.extensionAdvance
    (ready : WriteState e lengths storage k pos (args++rest) st m work calls cursor)
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (same : ExtensionOp.Unchanged (e.v 2-writerDepth) (e.v 2) (e.v 2+10088) a m)
    (position : readLE a 8 (e.v 2+10104) = pos+args.length) :
    WriteState e lengths storage k (pos+args.length) rest st a work calls cursor := by
  have entry := handler.ctrl.entry
  have := entry.top
  have := entry.high
  have := entry.machine
  have read : ReadStep e.v a m := fun i away cursor _ => same i away cursor
  have budget := ready.state.budget.keep (a := a) (fun i lo hi => same i (by omega) (by omega))
  refine ⟨readArgs ready.state entry handler.origin handler.space read budget position,
    ready.frames.read entry read rfl, ready.root, Scope.readArgs ready.head,
    read.inactive entry ready.idle, read.stream entry ready.stream, ready.remaining, ready.bound,
    ready.words.keep (fun i lo hi => same i (by omega) (by omega)), ready.kept.store read.range.store,
    ready.metadata.control entry read.range, ready.backed,
    handler.ctrl.keep (ticks := 0) (cost := 0) ready.cells read.range (Nat.zero_le _)⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
