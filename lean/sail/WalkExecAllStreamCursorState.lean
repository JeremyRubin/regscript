import WalkExecAllState

/-! Advancing the witness stream mutates a single machine word.
  In particular the instruction cursor and return stack are independent
  of this cursor, as are the receipt and the program and stream spans. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl Verifier CSource.Charge Native.Execute

def CursorWrites (v : Registers) (z m : RAM) :=
  ∀ i, i < v 10+56 ∨ v 10+64 ≤ i → z i = m i

variable {e : Main} {v caller : Registers} {domain : Nat → Prop} {z m a : RAM}
  {pc origin count addr length cursor next owner size workspace width : Nat}
  {cur : Suspended} {fs : List Suspended} {program : List UInt8} {bytes : List Nat}
  {frames : List Saved} {ids : List Nat} {work : Work} {calls : UInt32} {st : State}

theorem CursorWrites.stream (same : CursorWrites v z m) (old : StreamCounters v m length cursor)
    (advanced : readLE z 8 (v 10+56) = next) : StreamCounters v z length next :=
  ⟨(read_same _ _ fun i lo hi => same i (by omega)).trans old.size, advanced⟩

theorem CursorWrites.words (same : CursorWrites v z m) (old : ResultWords v a work st m)
    (suffix : Bytes) : ResultWords v a work {st with stream := suffix} z := by
  have kept := old.keep (z := z) fun i lo hi => same i (by omega)
  exact ⟨kept.spent, kept.remaining, kept.dispatched, kept.hashCalls, kept.hashBlocks⟩

theorem CursorWrites.kept (same : CursorWrites v z m)
    (old : CallerBytes v workspace width owner size a m) :
    CallerBytes v workspace width owner size a z := by
  intro i byte away
  have := byte.machine
  exact (same i (by omega)).trans (old i byte away)

theorem CursorWrites.metadata (same : CursorWrites e.v z m)
    (entry : DequeCaller e.domain e.v e.caller e.pc) (old : Metadata e m) : Metadata e z := by
  have := entry.top
  have := entry.machine
  have := entry.high
  apply old.keep <;> intro i live <;> exact same i (by omega)

theorem CursorWrites.live (same : CursorWrites v z m)
    (entry : DequeCaller domain v caller pc) (old : LiveFrames v m cur frames ids)
    (idle : Inactive v m ids) : LiveFrames v z cur frames ids ∧ Inactive v z ids := by
  have := entry.top
  have := entry.machine
  have := entry.high
  have active : readLE z 1 (v 10+73) = readLE m 1 (v 10+73) :=
    read_same _ _ fun i lo hi => same i (by omega)
  refine ⟨⟨old.level, old.stack.keep old.small old.limited ?_,
    (read_same _ _ (fun i lo hi => same i (by omega))).trans old.definition,
    old.count, old.limited, old.branches, fun ne => active.trans (old.active ne)⟩,
    fun empty => active.trans (idle empty)⟩
  intro i region
  change (v 2+10088+24 ≤ i ∧ i < v 2+10088+472) ∨ i = v 10+72 at region
  exact same i (by omega)

theorem CursorWrites.executed (same : CursorWrites v z m)
    (entry : DequeCaller domain v caller pc)
    (old : ExecutionState domain v m origin program count addr bytes work calls cur fs) :
    ExecutionState domain v z origin program count addr bytes work calls cur fs := by
  have := entry.top
  have := entry.machine
  have := entry.high
  have wire := old.outside.2
  have rom := old.rom.outside.2
  have data := old.driver.data
  have kept : DriverData domain v z origin program count := by
    refine ⟨data.bytes.keep ?_, (read_same _ _ ?_).trans data.programBase,
      (read_same _ _ ?_).trans data.pool, data.directory.fits, data.directory.small,
      (read_same _ _ ?_).trans data.directory.size, data.directory.mapped⟩
    all_goals intro i lo hi; try unfold poolBase at lo hi
    all_goals exact same i (by omega)
  have returns : ReturnStack v z fs := by
    apply old.driver.stack.keep
    · exact fun i lo hi => same i (by omega)
    have := old.driver.stack.small
    intro i lo hi
    unfold returnAddress returnBase at hi
    exact same i (by omega)
  have budget := old.budget
  have active := old.driver.current
  refine ⟨⟨kept, returns, ⟨(read_same _ _ ?_).trans active.pointer,
    (read_same _ _ ?_).trans active.length, (read_same _ _ ?_).trans active.position⟩,
    (read_same _ _ ?_).trans old.driver.depth, old.driver.bounds, old.driver.valid⟩,
    ⟨(read_same _ _ ?_).trans budget.spent, (read_same _ _ ?_).trans budget.balance,
    (read_same _ _ ?_).trans budget.dispatched, (read_same _ _ ?_).trans budget.pool⟩,
    old.rom.keep ?_, old.outside⟩
  all_goals exact fun i lo hi => same i (by omega)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
