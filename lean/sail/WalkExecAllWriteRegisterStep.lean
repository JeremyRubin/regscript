import WalkExecAllWriteRegister
import WalkExecAllArgBankKeep
import WalkExecAllPairRetained
import WalkExecAllWritePrepare

/-! Writing a resident or shadow cell leaves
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

private theorem registerKeep {m a initial : RAM}
    (same : RegisterWrites e.v e.workspace e.width a m)
    (kept : CallerBytes e.v e.workspace e.width e.owner (storageBytes e.dir) initial m) :
    CallerBytes e.v e.workspace e.width e.owner (storageBytes e.dir) initial a := by
  intro i byte away
  have := byte.stack
  have := byte.tables
  exact (same i (by omega) (by omega) (by omega) (by omega) byte.payload).trans
    (kept i byte away)

private theorem Metadata.registerWrite {a : RAM} {d : VM.Domain} {c : CSource.Sighash.Cache}
    (old : Metadata e m d c)
    (entry : DequeCaller e.domain e.v e.caller e.pc)
    (space : MoveSpace e.domain e.v (e.caller 11) e.program.length e.bytes.length e.workspace e.width)
    (arena : ArenaSpace e.domain e.v e.workspace slots e.width)
    (writes : RegisterWrites e.v e.workspace e.width a m) : Metadata e a d c := by
  have gap := arena.safe.2
  unfold workspaceSize at gap
  have := space.cells
  have := entry.top
  have := entry.high
  have := entry.machine
  refine old.keep ?_ ?_ (old.active.keep ?_ (registerKeep writes (fun _ _ _ => rfl)))
    (old.cache.keep ?_)
  all_goals intros i <;> intros <;>
    exact writes i (by omega) (by omega) (by omega) (by omega) (by omega)

private theorem Cells.registerWrite {a : RAM} {file : Register → Bytes}
    (old : Cells e lengths storage st m)
    (entry : DequeCaller e.domain e.v e.caller e.pc)
    (space : MoveSpace e.domain e.v (e.caller 11) e.program.length e.bytes.length e.workspace e.width)
    (arena : ArenaSpace e.domain e.v e.workspace slots e.width)
    (writes : RegisterWrites e.v e.workspace e.width a m) (saved : ArgSaved e a m)
    (regs : CallRegisters e.v a e.workspace e.width file) :
    Cells e lengths storage {st with registers := file} a := by
  have banks : ArgBanks e lengths storage st a := by
    refine old.argBanks.transfer entry (depth := execStackDepth) (Nat.le_refl _) space.cells arena
      ?_ ?_ ?_ rfl (old.cursors.keep ?_ ?_)
    · unfold poolBase
      exact fun i lo hi => writes.stack space (by omega)
    · exact fun i lo hi => writes.machine arena entry (by omega) (by omega)
    · exact fun i sp _ tables payload =>
        writes i (by omega) (by omega) (by omega) (by omega) payload
    · exact fun i lo hi => writes.stack space (by omega)
    have := old.cursors.length
    have := old.cursors.small
    have := space.cells
    exact fun i lo hi => writes i (by omega) (by omega) (by omega) (by omega) (by omega)
  exact ⟨regs, saved.mask.trans old.clear, banks.banks, old.clean, banks.fits, banks.rows,
    banks.backing, banks.cursors⟩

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
  rintro back ⟨r, result, writes, saved, frame, regs⟩
  have state := ready.state
  rw [address] at apart state
  have next := writes.executed arena entry space apart state
  rw [← address] at next
  obtain ⟨frames, idle⟩ := writes.live arena entry space ready.frames ready.idle
  have machine := fun i lo hi => writes.machine (k := i) arena entry lo hi
  have words := ready.words.keep (fun i lo hi => machine i (by omega) (by omega))
  refine ⟨r, result, writes.spills space, frame, ?_⟩
  exact ⟨next, frames, ready.root, ready.head, idle,
    ready.stream.keep (fun i lo hi => machine i (by omega) (by omega)),
    ready.remaining, ready.bound, words.registers _, registerKeep writes ready.kept,
    ready.metadata.registerWrite entry space arena writes, ready.backed,
    ready.cells.registerWrite entry space arena writes saved regs⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
