import WalkExecFlowRun

/-! Close main at the linked stream check. Preserve live caller bytes
  on every outcome and recover the five receipt words on success. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open BatchId Verifier CSource.Charge

variable {e : FlowContext} {s : Cpu} {m initial : RAM} {cur : Suspended}
  {work : Work} {out : Option FlowResult} {length pos size fee : Nat}

theorem FlowRun.finish
    (run : FlowRun e s m (bodyCost work fee) (readLE initial 4 (e.v 10+24)).toUInt32 out
      (FlowLive e {cur with pos := cur.len} [] [] []))
    (counters : StreamCounters e.v m length pos)
    (enough : fee ≤ work.remaining.toNat)
    (hash : ∀ k, e.v 10+28 ≤ k → k < e.v 10+36 → m k = initial k)
    (kept : CallerBytes e.v e.workspace e.width e.owner size initial m)
    (dir : ReleaseControl.Directory) (stream : List UInt8) :
    Link.ThroughMoves e.text e.domain (fun back =>
      ResultAtFree e.text e.domain back e.v e.caller e.pc e.site e.owner e.workspace e.width
        size initial work (out.bind fun result =>
          if result.cost ≤ (bodyCost work fee).remaining.toNat ∧ pos = length then
            some {meteredState dir stream work fee result.cost result.ticks with registers := result.file}
          else none)) s := by
  apply Link.ThroughMoves.map run
  rintro back ⟨a, writes, result⟩
  have same := kept.store writes
  cases out with
  | none => exact ⟨a, result, same, by simp⟩
  | some r =>
    simp only [Option.bind_some]
    simp only [FlowFinish] at result
    split at result
    · rename_i paid
      have live : StreamCounters e.v a length pos :=
        counters.keep fun k lo hi => writes.machine e.arena e.entry (by omega) (by omega)
      obtain ⟨z, budget, _, localWrites, done⟩ :=
        result.atOp.1.complete e.code.finish e.entry rfl result.atOp.2.level live
      have preserve : CallerBytes e.v e.workspace e.width e.owner size initial z := by
        intro k byte away
        have := byte.stack
        exact (localWrites k (by omega)).trans (same k byte away)
      split
      · rename_i success
        refine ⟨z, by simpa [success.2] using done, preserve, ?_⟩
        intro st eq
        cases eq
        have := e.entry.top
        have := e.entry.machine
        have := e.entry.high
        apply ResultWords.registers
        exact ResultWords.metered enough paid budget fun k lo hi =>
          (localWrites k (by omega)).trans
            ((writes.machine e.arena e.entry lo (by omega)).trans (hash k lo hi))
      rename_i failed
      have short : pos ≠ length := fun eq => failed ⟨paid, eq⟩
      exact ⟨z, by simpa [short] using done, preserve, by simp⟩
    rename_i short
    rw [if_neg (fun h => short h.1)]
    exact ⟨a, result, same, by simp⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight
