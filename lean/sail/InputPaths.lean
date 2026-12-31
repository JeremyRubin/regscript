import InputAllocation
import VerifierPreflight
import WalkExecBankBacking

/-! Carry an execution result out through the actual backing decision.
  Only a nonnull allocation has to be fresh. Null returns take the
  direct failure continuation without a call to free. -/
namespace RegScript.RV64.SailProof.Input

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier Verifier.Pooled WalkBatch.Preflight

variable {domain : Nat → Prop} {s : Cpu} {m a z : RAM} {w r : Registers}
  {base p owner size : Nat}

def PooledPaths (svc : Option Link.Services) (domain : Nat → Prop) (s : Cpu) (a : RAM)
    (base env p slots width : Nat)
    (dir : ReleaseControl.Directory) (safe : Nat → Prop) (failed : Cpu → Prop)
    (done : Cpu → Nat → Prop) :=
  let complete := fun back owner => Link.ThroughFills text domain
    (Link.ThroughCalls text domain svc (fun state => done state owner)) back
  match backing dir slots width with
  | .resident => complete s 0
  | .allocate zero =>
    trackerSlot (clearLengths a p) (base+80) = env+72 ∧
    ThroughAllocation text domain s (clearLengths a p) (base+80) routineScanSite (storageBytes dir) zero
      fun owner _ back => if owner = 0 then failed back
        else safe owner → (owner+storageBytes dir ≤ base ∨ base+512 ≤ owner) → complete back owner

variable {slots width n : Nat} {dir : ReleaseControl.Directory} {answer : Option ReleaseMachine.State}
  {work : CSource.Charge.Work} {failed : Cpu → Prop} {done : Cpu → Nat → Prop}

theorem liftPaths (r : Registers) {svc : Option Link.Services} {extra : Nat → Prop}
    (table : readLE (clearLengths a p) 8 (w 10+8) = r 11)
    (machine : w 10 = base+80) (separate : Separate base p width 0 0)
    (gap : p+workspaceSize slots width ≤ base ∨ base+512 ≤ p)
    (output : OutsideOutput r p (workspaceSize slots width))
    (run : ResultPaths svc text domain s (dequeView w) w (inputBase+209) a routineScanSite
      p slots width dir (fun owner => FreshSources domain (dequeView w) owner dir (w 11) n
        dataAddress rodata.length p slots width ∧ extra owner) m work answer)
    (failure : ∀ back, CallerResult text domain back w (inputBase+209)
      (allocationError (clearLengths a p) p) false → failed back)
    (finish : ∀ state owner, Separate base p width owner (storageBytes dir) →
      OutsideOutput r (bankBase p width owner) (storageBytes dir) →
      ResultAtFree text domain state (dequeView w) w (inputBase+209) routineScanSite
        owner p width (storageBytes dir) m work answer → done state owner) :
    PooledPaths svc domain s a base (r 11) p slots width dir
      (fun owner => FreshSources domain (dequeView w) owner dir (w 11) n
        dataAddress rodata.length p slots width ∧ extra owner ∧ OutsideOutput r owner (storageBytes dir)) failed done := by
  unfold ResultPaths AfterStorage at run
  unfold PooledPaths
  cases plan : backing dir slots width with
  | resident =>
    rw [plan] at run
    have fits := backing.fits plan
    unfold OutsideOutput workspaceSize at output
    unfold workspaceSize at gap
    refine Link.ThroughFills.map run fun _ memory => Link.ThroughCalls.map memory fun state =>
      finish state 0 ⟨separate.room, separate.workspace, ?_, .inl rfl⟩ ?_
    · simp only [bankBase, if_true, residentBase]
      omega
    simp only [OutsideOutput, bankBase, if_true, residentBase]
    omega
  | allocate zero =>
    rw [plan] at run
    obtain ⟨_, _, hit, call, resume⟩ := run
    rw [machine] at table
    refine ⟨congrArg (· + 72) table, _, _, hit, call, ?_⟩
    intro owner contents bound clear back t state ram same value
    have out := resume owner contents bound (by rw [machine]; exact clear) back t state ram same value
    dsimp only at out
    split
    · rename_i null
      rw [if_pos null] at out
      exact failure back out
    rename_i live
    rw [if_neg live] at out
    rintro ⟨fresh, separation, receipt⟩ frame
    have away := fresh.fresh.2
    unfold AwayFromWorkspace workspaceSize at away
    have address : bankBase p width owner = owner := if_neg live
    exact Link.ThroughFills.map (out ⟨fresh, separation⟩) fun _ memory =>
      Link.ThroughCalls.map memory fun cpu =>
        finish cpu owner ⟨separate.room, separate.workspace, by rw [address]; exact frame, by omega⟩
          (by rw [address]; exact receipt)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Input
