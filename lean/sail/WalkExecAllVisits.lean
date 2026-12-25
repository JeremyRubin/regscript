import WalkExecAllSteps

/-! Run exactly the visits in the release fold. The current state
  can change on every visit. A failed one skips the rewind, remaining
  visits and enclosing suffix. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl

variable {svc : Link.Services} {m : Model} {k : Scope} {pos first n : Nat} {last : UInt8} {body rest : Bytes}
  {st : State} {s : Cpu} {step : State → Nat → Option State}

theorem Steps.visits (rules : Steps svc m) (count : first+n = last.toNat)
    (each : ∀ {i u t}, i ≤ last.toNat →
      m.live (k.visit pos last body rest i) pos body u t →
      ServiceRun svc m t (step u i) (m.live (k.visit pos last body rest i) (pos+body.length) []))
    (live : m.live (k.visit pos last body rest first) pos body st s) :
    ServiceRun svc m s ((List.range' first (n+1)).foldlM step st)
      (m.live k (pos+body.length) rest) := by
  induction n generalizing first st s with
  | zero =>
    rw [Nat.add_zero] at count
    subst first
    simp only [List.range'_succ, List.range'_zero, List.foldlM_cons, List.foldlM_nil, bind, pure]
    apply (each (by omega) live).bind
    intro u t done
    exact rules.leave done
  | succ n ih =>
    rw [List.range'_succ, List.foldlM_cons]
    apply (each (by omega) live).bind
    intro u t done
    apply Link.ThroughServices.bind (rules.rewind (by omega) done)
    intro cpu ready
    exact ih (first := first+1) (st := u) (by omega) ready

theorem Steps.fold (rules : Steps svc m)
    (each : ∀ {i u t}, i ≤ last.toNat →
      m.live (k.visit pos last body rest i) pos body u t →
      ServiceRun svc m t (step u i) (m.live (k.visit pos last body rest i) (pos+body.length) []))
    (live : m.live (k.visit pos last body rest 0) pos body st s) :
    ServiceRun svc m s ((List.range (last.toNat+1)).foldlM step st)
      (m.live k (pos+body.length) rest) := by
  rw [List.range_eq_range']
  exact rules.visits (Nat.zero_add _) each live

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
