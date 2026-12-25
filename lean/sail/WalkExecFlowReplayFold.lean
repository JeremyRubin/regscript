import WalkExecFlowReplayCost

/-! Thread the register file through the release loop fold. In a stopped
  loop, only the visits preceding the failed ordinal need a result. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch

variable {files : Nat → Register → Bytes} {banks : List ReleaseMachine.Bank}
  {fees dispatches : Nat → Nat} {st : ReleaseMachine.State}
  {body : ReleaseMachine.State → Nat → Option ReleaseMachine.State}
  {first count last bad : Nat}

private theorem flowCost.visits (data : FlowReplayState banks (files first) st)
    (each : ∀ i, first ≤ i → i < first+count →
      ∀ u, FlowReplayState banks (files i) u →
        body u i = flowCost (some ⟨files (i+1), fees i, dispatches i⟩) u) :
    (List.range' first count).foldlM body st =
      meteredCost (visitTotal fees first count) (visitTotal dispatches first count)
        {st with registers := files (first+count)} := by
  induction count generalizing first st with
  | zero => simp [visitTotal, meteredCost, ← data.regs]
  | succ count ih =>
    rw [List.range'_succ, List.foldlM_cons, each first (by omega) (by omega) st data,
      visitTotal.succ, visitTotal.succ, show first+(count+1) = first+1+count by omega]
    exact (data.write (files (first+1))).bind
      (out := some ⟨files (first+1+count), visitTotal fees (first+1) count,
        visitTotal dispatches (first+1) count⟩) fun u h =>
      ih h fun i lo hi => each i (by omega) (by omega)

theorem flowCost.fold (data : FlowReplayState banks (files 0) st)
    (each : ∀ i, i < count →
      ∀ u, FlowReplayState banks (files i) u →
        body u i = flowCost (some ⟨files (i+1), fees i, dispatches i⟩) u) :
    (List.range count).foldlM body st =
      meteredCost (visitTotal fees 0 count) (visitTotal dispatches 0 count)
        {st with registers := files count} := by
  rw [List.range_eq_range', flowCost.visits (fees := fees) (dispatches := dispatches)
    data (fun i _ hi => each i (by omega)), Nat.zero_add]

theorem flowCost.stop (bound : bad ≤ last) (data : FlowReplayState banks (files 0) st)
    (each : ∀ i, i < bad →
      ∀ u, FlowReplayState banks (files i) u →
        body u i = flowCost (some ⟨files (i+1), fees i, dispatches i⟩) u)
    (stop : ∀ u, FlowReplayState banks (files bad) u → body u bad = none) :
    (List.range (last+1)).foldlM body st = none := by
  rw [show last+1 = bad+(last-bad+1) by omega, List.range_add, List.foldlM_append,
    flowCost.fold data each]
  apply (data.write (files bad)).bind (out := none)
  intro u h
  rw [List.range_succ_eq_map, List.map_cons, Nat.add_zero, List.foldlM_cons, stop u h]
  rfl

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight
