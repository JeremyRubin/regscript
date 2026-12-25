import WalkExecAllWriteRegister
import WalkExecAllPairRetained
import WalkExecAllWritePrepare

/-! A resident register write changes the selected cell, leaving
  the reader and work counters ready for another destination. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl Verifier CSource.Charge

variable {e : Main} {k : Scope} {slots lengths storage writer pc cell p pos cursor : Nat}
  {s : Cpu} {u : Registers} {m : RAM} {b : UInt8} {rest xs : Bytes}
  {work : Work} {calls : UInt32} {st : State}

theorem WriterSource.outside (source : WriterSource e u p xs)
    (entry : DequeCaller e.domain e.v e.caller e.pc)
    (space : MoveSpace e.domain e.v (e.caller 11) e.program.length e.bytes.length e.workspace e.width)
    (address : e.addr = 0x1b078)
    (sp : e.v 2-writerDepth ≤ u 2 ∧ u 2+40 ≤ e.v 2) (live : xs.length ≠ 0) :
    p+xs.length ≤ u 2-64 ∨ u 2 ≤ p := by
  rcases source live with frame | rom | wire | stream | digest | ⟨rom, _, _, _, _, cells, pointer⟩
  · omega
  · have := space.rom
    omega
  · have := space.wire
    omega
  · apply Decidable.byContradiction
    intro overlap
    have := (stream (max p (u 2-64)) (by omega) (by omega)).1.stack
    omega
  · have := entry.machine
    have := entry.top
    have := entry.high
    omega
  have := pointer.outsideFrame cells entry space rom
  omega

theorem WriteCall.registerStep
    (call : WriteCall e s u m writer pc (b.toNat%16) p xs)
    (ready : WriteState e lengths storage k pos rest st m work calls cursor)
    (sp : e.v 2-writerDepth ≤ u 2 ∧ u 2+40 ≤ e.v 2)
    (source : WriterSource e u p xs) (fits : xs.length ≤ 520)
    (image : Link.Image e.text) (store : PolicyOp.Move.Writer (loadLinked e.text 0) writer cell)
    (entry : DequeCaller e.domain e.v e.caller e.pc)
    (space : MoveSpace e.domain e.v (e.caller 11) e.program.length e.bytes.length e.workspace e.width)
    (arena : ArenaSpace e.domain e.v e.workspace slots e.width)
    (apart : WorkspaceSeparation e.workspace slots e.width (e.caller 11) e.program.length
      e.addr e.bytes.length)
    (address : e.addr = 0x1b078)
    (width : e.width = 520) (small : b.toNat%16 < 15) :
    Link.ThroughMemory e.text e.domain
      (WriteOutcome e lengths storage k pos rest work calls cursor u pc m (writeValue st b xs)) s := by
  have run := call.register image store entry space arena ready.cells sp
    (source.outside entry space address sp) small (by omega)
  rw [writeValue, if_neg (Nat.ne_of_lt small)]
  apply Link.ThroughMemory.map run.memory
  rintro back ⟨r, result, writes, frame, regs⟩
  have state := ready.state
  rw [address] at apart state
  have next := writes.executed small arena entry space apart state
  rw [← address] at next
  obtain ⟨frames, idle⟩ := writes.live small arena entry space ready.frames ready.idle
  have same := writes.store small
  have machine := fun i lo hi => writes.machine (k := i) small arena entry lo hi
  have words := ready.words.keep (fun i lo hi => machine i (by omega) (by omega))
  refine ⟨r, result, writes.spills small space, frame, ?_⟩
  exact ⟨next, frames, ready.root, ready.head, idle,
    ready.stream.keep (fun i lo hi => machine i (by omega) (by omega)),
    ready.remaining, ready.bound, words.registers _, ready.kept.store same,
    ready.metadata.store entry space arena same, ready.backed,
    ready.cells.stored entry space arena same regs rfl rfl ready.cells.clean⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
