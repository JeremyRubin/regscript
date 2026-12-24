import WalkExecAssignListReplay
import WalkExecSourceRange

/-! Connect a scanned main to replay after all leading MOVEs.
  Test the tail against the final register file, including repeated
  destinations. A short balance can stop before any tail instruction. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open BatchId Verifier CSource.Charge ReleaseBatch
open ReleaseInterpreter (initialBanks)

variable {program stream bs : Bytes} {dir : ReleaseControl.Directory} {work : Work}
  {file : Register → Bytes} {width price n cost ticks fee length pos : Nat}

private theorem preflightDecision.assigns
    (live : preflightDecision program work = .inr dir)
    (parsed : ReleaseDirectory.parse program = some (dir,fee))
    (seq : Assigns width dir.main bs (fun _ => []) file price n)
    (services : ReleaseMachine.Host → ReleaseControl.Effects ReleaseMachine.State)
    (host : ReleaseMachine.Host) (stream : Bytes)
    (model : MeteredEffects ((services {host with program}).located dir))
    (effect : CopyEffects ((services {host with program}).located dir)) :
    let e := (services {host with program}).located dir
    let st := {mainState dir stream (work.remaining.toNat-fee) with registers := file}
    fee ≤ work.remaining.toNat ∧ ∃ call,
      ReleaseInterpreter.runWithEffects services ReleaseControl.frame host program stream
        work.remaining.toNat =
      ((meteredCost price n st).bind
        (ReleaseReplay.range dir none e call (dir.main.length-n) (3*n) ⟨0,0⟩ bs [] 0)).bind
        (fun result => do guard result.stream.isEmpty; return result) := by
  obtain ⟨_, defs, main, valid, enough, ready, scan⟩ := preflightDecision.complete live
  rw [parsed] at valid
  cases valid
  let e := (services {host with program}).located dir
  refine ⟨enough, ReleaseControl.invoke e defs, ?_⟩
  unfold ReleaseInterpreter.runWithEffects
  simp only [parsed, bind, Option.bind_some, guard, enough, ↓reduceIte, pure, ready, scan]
  rw [ReleaseReplay.range_eq dir none e _ dir.main.length 0 ⟨0,0⟩ dir.main [] main scan]
  simp only [ReleaseControl.execList, List.reverse_nil, Option.bind_some]
  rw [seq.replay model effect none _ (Nat.le_refl _) rfl rfl, Nat.zero_add]
  rfl

theorem preflightDecision.assignsMetered
    (live : preflightDecision program work = .inr dir)
    (parsed : ReleaseDirectory.parse program = some (dir,fee))
    (seq : Assigns width dir.main bs (fun _ => []) file price n)
    (ops : MeteredRange (Tests.sources file (initialBanks dir.banks)) [] 0 bs cost ticks)
    (remaining : length = pos + stream.length)
    (services : ReleaseMachine.Host → ReleaseControl.Effects ReleaseMachine.State)
    (host : ReleaseMachine.Host)
    (model : MeteredEffects ((services {host with program}).located dir))
    (effect : CopyEffects ((services {host with program}).located dir)) :
    ReleaseInterpreter.runWithEffects services ReleaseControl.frame host program stream
      work.remaining.toNat =
      if price+cost ≤ (bodyCost work fee).remaining.toNat ∧ pos = length then
        some {meteredState dir stream work fee (price+cost) (n+ticks) with registers := file}
      else none := by
  obtain ⟨enough, call, out⟩ := preflightDecision.assigns live parsed seq services host stream model effect
  have data : ExactState (Tests.sources file (initialBanks dir.banks))
      {mainState dir stream (work.remaining.toNat-fee) with registers := file} := ⟨rfl, rfl⟩
  rw [out, meteredCost.bind data.metered (fun u h => ops.range model none _ seq.tailRoom h),
    meteredCost, bodyCost.remaining enough]
  split
  · rename_i funded
    change price+cost ≤ work.remaining.toNat-fee at funded
    cases stream <;> simp [funded, meteredState, mainState, remaining, guard, failure]
  rename_i short
  change ¬price+cost ≤ work.remaining.toNat-fee at short
  rw [if_neg (fun h => short h.1)]
  rfl

theorem preflightDecision.assignsRejected
    (live : preflightDecision program work = .inr dir)
    (seq : Assigns width dir.main bs (fun _ => []) file price n)
    (ops : RejectedRange (Tests.sources file (initialBanks dir.banks)) [] 0 bs)
    (services : ReleaseMachine.Host → ReleaseControl.Effects ReleaseMachine.State)
    (host : ReleaseMachine.Host) (stream : Bytes)
    (model : MeteredEffects ((services {host with program}).located dir))
    (effect : CopyEffects ((services {host with program}).located dir)) :
    (ReleaseInterpreter.runWithEffects services ReleaseControl.frame host program stream
      work.remaining.toNat).isSome = false := by
  obtain ⟨fee, _, _, parsed, _⟩ := preflightDecision.complete live
  obtain ⟨_, call, out⟩ := preflightDecision.assigns live parsed seq services host stream model effect
  have data : ExactState (Tests.sources file (initialBanks dir.banks))
      {mainState dir stream (work.remaining.toNat-fee) with registers := file} := ⟨rfl, rfl⟩
  rw [out, meteredCost.reject data (fun u h => ops.range model none _ seq.tailRoom h)]
  rfl

theorem preflightDecision.assignsShort
    (live : preflightDecision program work = .inr dir)
    (parsed : ReleaseDirectory.parse program = some (dir,fee))
    (seq : Assigns width dir.main bs (fun _ => []) file price n)
    (short : (bodyCost work fee).remaining.toNat < price)
    (services : ReleaseMachine.Host → ReleaseControl.Effects ReleaseMachine.State)
    (host : ReleaseMachine.Host) (stream : Bytes)
    (model : MeteredEffects ((services {host with program}).located dir))
    (effect : CopyEffects ((services {host with program}).located dir)) :
    (ReleaseInterpreter.runWithEffects services ReleaseControl.frame host program stream
      work.remaining.toNat).isSome = false := by
  obtain ⟨enough, call, out⟩ := preflightDecision.assigns live parsed seq services host stream model effect
  rw [bodyCost.remaining enough] at short
  rw [out]
  simp [meteredCost, mainState, Nat.not_le.mpr short]

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight
