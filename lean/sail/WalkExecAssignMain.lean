import WalkExecAssignReplay
import WalkExecSourceRange

/-! Replay a main that begins with a literal register assignment.
  All subsequent branch and VERIFY tests see the new byte, including
  on repeated visits. Only a fully paid main with an empty stream succeeds. -/
namespace RegScript.RV64.SailProof.WalkBatch

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open BatchId Verifier

namespace Preflight

open CSource.Charge ReleaseBatch

variable {program stream bs : Bytes} {dir : ReleaseControl.Directory} {work : Work}
  {b sel : UInt8} {cost ticks fee length pos : Nat}

theorem preflightDecision.assignMetered
    (live : preflightDecision program work = .inr dir)
    (parsed : ReleaseDirectory.parse program = some (dir,fee))
    (head : dir.main = b::0x15::sel::bs)
    (family : b.toNat / 16 = 11) (dst : b.toNat % 16 < 15)
    (lo : 16 ≤ sel.toNat) (hi : sel.toNat < 32)
    (ops : MeteredRange (assignTest dir b sel) [] 0 bs cost ticks)
    (remaining : length = pos + stream.length)
    (services : ReleaseMachine.Host → ReleaseControl.Effects ReleaseMachine.State)
    (host : ReleaseMachine.Host)
    (model : MeteredEffects ((services {host with program}).located dir))
    (move : AssignEffects ((services {host with program}).located dir)) :
    ReleaseInterpreter.runWithEffects services ReleaseControl.frame host program stream
      work.remaining.toNat =
      if 2+cost ≤ (bodyCost work fee).remaining.toNat ∧ pos = length then
        some {meteredState dir stream work fee (2+cost) (1+ticks) with
          registers := assignFile (fun _ => []) b sel}
      else none := by
  obtain ⟨_, defs, main, valid, enough, ready, scan⟩ := preflightDecision.complete live
  rw [parsed] at valid
  cases valid
  let e := (services {host with program}).located dir
  unfold ReleaseInterpreter.runWithEffects
  simp only [parsed, bind, Option.bind_some, guard, enough, ↓reduceIte, pure, ready, scan]
  rw [ReleaseReplay.range_eq dir none e _ dir.main.length 0 ⟨0,0⟩ dir.main [] main scan]
  simp only [ReleaseControl.execList, List.reverse_nil, Option.bind_some]
  rw [head, List.length_cons, model.assignRange move family dst lo hi _ _ _ _ _ _ _ rfl]
  have data : ExactState (assignTest dir b sel)
      {mainState dir stream (work.remaining.toNat-fee) with registers := assignFile (fun _ => []) b sel} :=
    ⟨rfl, rfl⟩
  erw [meteredCost.bind data.metered (fun u h => ops.range model none _
    (Nat.le_add_right _ 2) h), meteredCost]
  rw [bodyCost.remaining enough]
  split
  · rename_i funded
    change 2+cost ≤ work.remaining.toNat-fee at funded
    cases stream <;> simp [funded, meteredState, mainState, remaining, failure]
  rename_i short
  change ¬2+cost ≤ work.remaining.toNat-fee at short
  rw [if_neg (fun h => short h.1)]
  rfl

theorem preflightDecision.assignRejected
    (live : preflightDecision program work = .inr dir)
    (head : dir.main = b::0x15::sel::bs)
    (family : b.toNat / 16 = 11) (dst : b.toNat % 16 < 15)
    (lo : 16 ≤ sel.toNat) (hi : sel.toNat < 32)
    (ops : RejectedRange (assignTest dir b sel) [] 0 bs)
    (services : ReleaseMachine.Host → ReleaseControl.Effects ReleaseMachine.State)
    (host : ReleaseMachine.Host) (stream : Bytes)
    (model : MeteredEffects ((services {host with program}).located dir))
    (move : AssignEffects ((services {host with program}).located dir)) :
    (ReleaseInterpreter.runWithEffects services ReleaseControl.frame host program stream
      work.remaining.toNat).isSome = false := by
  obtain ⟨fee, defs, main, parsed, _, ready, scan⟩ := preflightDecision.complete live
  let e := (services {host with program}).located dir
  rw [preflightDecision.accept live parsed ready scan services host stream]
  rw [ReleaseReplay.range_eq dir none e _ dir.main.length 0 ⟨0,0⟩ dir.main [] main scan]
  simp only [ReleaseControl.execList, List.reverse_nil, Option.bind_some]
  rw [head, List.length_cons, model.assignRange move family dst lo hi _ _ _ _ _ _ _ rfl]
  have data : ExactState (assignTest dir b sel)
      {mainState dir stream (work.remaining.toNat-fee) with registers := assignFile (fun _ => []) b sel} :=
    ⟨rfl, rfl⟩
  erw [meteredCost.reject data (fun u h => ops.range model none _ (Nat.le_add_right _ 2) h)]
  rfl

/-- If the dispatch or byte charge fails, the tail needs no execution witness. -/
theorem preflightDecision.assignShort
    (live : preflightDecision program work = .inr dir)
    (parsed : ReleaseDirectory.parse program = some (dir,fee))
    (head : dir.main = b::0x15::sel::bs)
    (family : b.toNat / 16 = 11) (dst : b.toNat % 16 < 15)
    (lo : 16 ≤ sel.toNat) (hi : sel.toNat < 32)
    (short : (bodyCost work fee).remaining.toNat < 2)
    (services : ReleaseMachine.Host → ReleaseControl.Effects ReleaseMachine.State)
    (host : ReleaseMachine.Host) (stream : Bytes)
    (model : MeteredEffects ((services {host with program}).located dir))
    (move : AssignEffects ((services {host with program}).located dir)) :
    (ReleaseInterpreter.runWithEffects services ReleaseControl.frame host program stream
      work.remaining.toNat).isSome = false := by
  obtain ⟨_, defs, main, valid, enough, ready, scan⟩ := preflightDecision.complete live
  rw [parsed] at valid
  cases valid
  rw [bodyCost.remaining enough] at short
  let e := (services {host with program}).located dir
  rw [preflightDecision.accept live parsed ready scan services host stream]
  rw [ReleaseReplay.range_eq dir none e _ dir.main.length 0 ⟨0,0⟩ dir.main [] main scan]
  simp only [ReleaseControl.execList, List.reverse_nil, Option.bind_some]
  rw [head, List.length_cons, model.assignRange move family dst lo hi _ _ _ _ _ _ _ rfl]
  simp [meteredCost, mainState, Nat.not_le.mpr short]

theorem ResultWords.registers {v : Registers} {m a : RAM} {st : ReleaseMachine.State}
    (words : ResultWords v m work st a) (file : Register → Bytes) :
    ResultWords v m work {st with registers := file} a :=
  ⟨words.spent, words.remaining, words.dispatched, words.hashCalls, words.hashBlocks⟩

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
