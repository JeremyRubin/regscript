import WalkExecAllPushWrites

/-! A successful append updates bank zero and its count. Keep the
  current receipt and reader while the handler resumes. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl Verifier CSource.Charge

variable {e : Main} {lengths storage pos cursor pc : Nat} {st : State} {k : Scope}
  {back : Cpu} {m r : RAM} {u : Registers} {work : Work} {calls : UInt32}
  {rest : Bytes} {banks : List ReleaseMachine.Bank}

theorem WriteState.acceptPush
    (ready : WriteState e lengths storage k pos rest st m work calls cursor)
    (sp : e.v 2-writerDepth ≤ u 2 ∧ u 2+40 ≤ e.v 2)
    (result : Batch.CallResult e.text e.domain back u pc r true)
    (same : PushWrites e (u 2) r m)
    (data : Cells e lengths storage {st with banks := banks} r) :
    WriteOutcome e lengths storage k pos rest work calls cursor u pc m
      (some {st with banks := banks}) back := by
  obtain ⟨frames, idle⟩ := same.live ready.frames ready.idle
  have counters := ready.words.keep (fun i lo hi => same.machine i (by omega) (by omega))
  have metadata := ready.metadata.keep (fun i field => same.machine i (by omega) (by omega))
    (fun i relevant => same.stack i (by omega) (by omega) (by omega))
    (ready.metadata.active.keep (fun i lo hi => same.machine i (by omega) (by omega)) same.caller)
    (ready.metadata.cache.machine same.machine)
  refine ⟨r, result, fun i live => same.stack i (by omega) (by omega) (by omega),
    fun i lo hi => same.stack i lo (by omega) (by omega), ?_⟩
  exact ⟨same.executed ready.state, frames, ready.root, ready.head, idle,
    ready.stream.keep (fun i lo hi => same.machine i (by omega) (by omega)),
    ready.remaining, ready.bound,
    ⟨counters.spent, counters.remaining, counters.dispatched, counters.hashCalls, counters.hashBlocks⟩,
    fun i live away => (same.caller i live away).trans (ready.kept i live away),
    metadata, ready.backed, data⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
