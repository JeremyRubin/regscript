import WalkExecFlowReplay

/-! Connect the flow result to the release interpreter from a successful
  scan. A fully paid program still needs to consume the whole stream. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open CSource.Charge ReleaseBatch
open ReleaseInterpreter (initialBanks)

variable {program stream : Bytes} {dir : ReleaseControl.Directory} {work : Work}
  {width fee length pos : Nat} {out : Option FlowResult}

theorem preflightDecision.flow
    (live : preflightDecision program work = .inr dir)
    (parsed : ReleaseDirectory.parse program = some (dir,fee))
    (ops : Flow width (initialBanks dir.banks) [] 0 (fun _ => []) dir.main out)
    (remaining : length = pos + stream.length)
    (services : ReleaseMachine.Host → ReleaseControl.Effects ReleaseMachine.State)
    (host : ReleaseMachine.Host)
    (model : MeteredEffects ((services {host with program}).located dir))
    (effect : CopyEffects ((services {host with program}).located dir)) :
    ReleaseInterpreter.runWithEffects services ReleaseControl.frame host program stream
      work.remaining.toNat =
      out.bind fun result =>
        if result.cost ≤ (bodyCost work fee).remaining.toNat ∧ pos = length then
          some {meteredState dir stream work fee result.cost result.ticks with registers := result.file}
        else none := by
  obtain ⟨_, defs, main, valid, enough, ready, scan⟩ := preflightDecision.complete live
  rw [parsed] at valid
  cases valid
  let e := (services {host with program}).located dir
  unfold ReleaseInterpreter.runWithEffects
  simp only [parsed, bind, Option.bind_some, guard, enough, ↓reduceIte, pure, ready, scan]
  rw [ReleaseReplay.range_eq dir none e _ dir.main.length 0 ⟨0,0⟩ dir.main [] main scan]
  simp only [ReleaseControl.execList, List.reverse_nil, Option.bind_some]
  rw [ops.range model effect none _ (Nat.le_refl _) ⟨rfl, rfl, rfl⟩, bodyCost.remaining enough]
  cases out with
  | none => rfl
  | some result =>
    simp only [flowCost, Option.bind_some, meteredCost]
    split
    · rename_i funded
      change result.cost ≤ work.remaining.toNat-fee at funded
      cases stream <;> simp [funded, meteredState, mainState, remaining, failure]
    rename_i short
    change ¬result.cost ≤ work.remaining.toNat-fee at short
    rw [if_neg (fun h => short h.1)]
    rfl

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight
