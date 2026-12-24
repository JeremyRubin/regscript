import WalkExecAllCells

/-! Lift a resident MOVE through the paid instruction boundary. Each
  successful copy supplies the updated register bytes at the next cursor. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl
open Verifier CSource.Charge

variable {e : Main} {lengths storage slots pos cursor : Nat} {st : State}
  {k : Scope} {s : Cpu} {a z : RAM} {w : Registers} {work : Work} {calls : UInt32}
  {b sel : UInt8} {rest xs : Bytes}
  {effects : ReleaseControl.Effects State} {defs : List Routine}
  {l : BatchId.Site} {policy take reader byte operand source writer cell : Nat}

theorem Scope.readByte {dir : ReleaseControl.Directory} {program : Bytes}
    (head : (k.reader dir pos (b::rest)).rest program = b::rest) :
    (k.reader dir pos (b::rest)).afterId program = k.reader dir (pos+1) rest ∧
      (k.reader dir (pos+1) rest).rest program = rest := by
  have eq : (k.reader dir pos (b::rest)).afterId program = k.reader dir (pos+1) rest := by
    rw [Suspended.afterId, head]
    simp [Scope.reader]
    omega
  exact ⟨eq, by rw [← eq]; exact Suspended.rest_after head⟩

theorem Metadata.store (old : Metadata e a)
    (entry : DequeCaller e.domain e.v e.caller e.pc)
    (space : MoveSpace e.domain e.v (e.caller 11) e.program.length e.bytes.length e.workspace e.width)
    (arena : ArenaSpace e.domain e.v e.workspace slots e.width)
    (writes : StoreWrites e.v e.workspace e.width z a) : Metadata e z := by
  apply old.keep (fun _ lo hi => writes.machine arena entry (by omega) (by omega))
  have := space.cells
  have := entry.top
  have := entry.high
  have := entry.machine
  exact fun i live =>
    writes i (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

theorem Boundary.store {j cost : Nat} {wire : Bytes} {back : Cpu} {file : Register → Bytes}
    (before : Boundary e k pos wire st s a work calls cursor)
    (values : invariant e (Cells e lengths storage) k pos wire st a)
    (entry : DequeCaller e.domain e.v e.caller e.pc)
    (space : MoveSpace e.domain e.v (e.caller 11) e.program.length e.bytes.length e.workspace e.width)
    (arena : ArenaSpace e.domain e.v e.workspace slots e.width)
    (writes : StoreWrites e.v e.workspace e.width z a) (paid : cost ≤ st.remaining)
    (walk : AtRange e.text e.domain back e.v e.caller e.pc e.site e.start e.owner e.program
      e.dir.routines.length e.addr e.bytes (k.reader e.dir j rest) [] k.saved k.ids z
        (bodyCost work cost) (calls+1))
    (head : (k.reader e.dir j rest).rest e.program = rest)
    (regs : CallRegisters e.v z e.workspace e.width file) (idle : Inactive e.v z k.ids) :
    e.live (invariant e (Cells e lengths storage)) k j rest
      {chargedState st cost 1 with registers := file} back := by
  have counters := before.words.charged (ticks := 1) before.bound before.balance.symm paid
    before.walk.1.2.budget walk.1.2.budget (fun _ lo hi => writes.machine arena entry lo (by omega))
  have stream := before.stream.keep (a := z) fun _ lo hi =>
    writes.machine arena entry (by omega) (by omega)
  exact ⟨z, _, _, cursor, ⟨walk, before.root, Nat.le_trans (Nat.sub_le _ _) before.bound,
    head, idle, stream, before.remaining, counters.registers file, before.kept.store writes,
    before.metadata.store entry space arena writes⟩,
    values.1, values.2.stored entry space writes regs rfl values.2.clean⟩

variable (address : e.addr = 0x1b078)
  (code : ControlCode e.text e.bytes e.addr e.site e.start l policy take reader)
  (move : MoveCode e.text e.start byte policy)
  (linked : PolicyOp.Move.Linked e.text e.bytes policy operand source writer cell)
  (access : SourceOp.AccessCode (loadLinked e.text 0) source)
  (entry : DequeCaller e.domain e.v e.caller e.pc)
  (space : MoveSpace e.domain e.v (e.caller 11) e.program.length e.bytes.length e.workspace e.width)
  (arena : ArenaSpace e.domain e.v e.workspace slots e.width)
  (gap : e.workspace+workspaceSize slots e.width ≤ e.v 2-768 ∨ e.v 2+22576 ≤ e.workspace)
  (endPtr : e.workspace+(4080+15*e.width) < 2^64)
  (apart : WorkspaceSeparation e.workspace slots e.width (e.caller 11) e.program.length
    e.addr e.bytes.length)
  (copy : CopyEffects effects)

include address code move linked access entry space arena gap endPtr apart copy

theorem Paid.moveValue
    (h : Paid e (invariant e (Cells e lengths storage)) k pos b (0x15::sel::rest)
      st s a z work calls cursor w)
    (family : b.toNat / 16 = 11) (dst : b.toNat % 16 < 15)
    (value : AssignValue e.width st.registers k.ids.head? sel xs) :
    Run (e.model (invariant e (Cells e lengths storage)) effects defs) s
      (effects.ordinary k.ids pos b [0x15,sel] (dispatchState st))
      (e.live (invariant e (Cells e lengths storage)) k (pos+1+2) rest) := by
  have data := h.data.2
  have step := h.op
  rw [address] at step code apart
  have read : ReadStep e.v z a := fun i sp loc fee => h.writes i (by omega) loc fee
  have old := data.regs.afterControl arena entry (depth := 704) (by omega) read.range
  have clear := read.range.store.preserve entry space data.clear
  have run := step.store code move linked access.registers endPtr entry space arena gap apart
    (by simp) old (read.inactive entry h.before.idle) family dst (by simp [ordinarySlot, clear])
    clear value h.frames (Suspended.rest_after h.before.head)
  obtain ⟨hit, _⟩ := value.release st.banks
  rw [copy k.ids pos b sel (some xs) (dispatchState st) family dst hit
    (fun ys found => data.sourceBound arena _ _ ys (hit.trans found)) data.clean,
    Option.bind_some, meteredCost]
  have balance := dispatchState.balance h.before.balance.symm h.funded
  rw [← balance] at run
  split
  · rename_i enough
    rw [if_neg (Nat.not_lt.mpr enough)] at run
    have paid : 1+VM.units xs.length ≤ st.remaining := by
      change VM.units xs.length ≤ st.remaining-1 at enough
      have := h.funded
      have := h.before.balance
      omega
    have charge : bodyCost (Batch.unitCost work) (VM.units xs.length) =
        bodyCost work (1+VM.units xs.length) := bodyCost.add work 1 _
    obtain ⟨first, afterId⟩ := Scope.readByte h.before.head
    obtain ⟨kind, afterKind⟩ := Scope.readByte afterId
    obtain ⟨last, tail⟩ := Scope.readByte afterKind
    rw [charge, first, kind, last, ← address] at run
    apply Link.ThroughMoves.map run
    rintro back ⟨m, writes, walk, regs, idle⟩
    have live := h.before.store h.data entry space arena (writes.trans read.range.store)
      paid walk tail regs idle
    simpa only [dispatchState, chargedState, Nat.sub_sub] using live
  rename_i short
  rw [if_pos (Nat.lt_of_not_ge short)] at run
  exact Link.ThroughMoves.done (h.before.reject (run.prepend read.range))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
