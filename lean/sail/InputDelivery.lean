import InputStorage
import InputExecution

/-! A successful allocation is only needed when the backing decision
  requests one. Any fresh mapped region suffices. Choose a concrete
  initial byte pattern and follow the same fill, move and free
  contracts on both storage paths. -/
namespace RegScript.RV64.SailProof.Input

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier WalkBatch.Preflight

variable {domain : Nat → Prop} {s : Cpu} {m : RAM} {r w : Registers}
  {base p slots width callback wire len owner : Nat} {dir : ReleaseControl.Directory}
  {ok : Bool} {svc : Option Link.Services} {goal failed : Cpu → Prop} {done : Cpu → Nat → Prop}

theorem Delivers.calls {post : Cpu → Prop} (run : Link.ThroughCalls text domain svc post s)
    (resume : ∀ cpu, post cpu → Delivers domain callback ok owner svc cpu goal) :
    Delivers domain callback ok owner svc s goal := by
  cases svc with
  | none => exact Delivers.memory run resume
  | some h => exact Delivers.services run resume

theorem Delivers.storage {extra : Nat → Prop}
    (run : PooledPaths svc domain s m base (r 11) p slots width dir
      (fun addr => FreshSources domain (dequeView w) addr dir (w 11) len
        dataAddress rodata.length p slots width ∧ extra addr ∧ OutsideOutput r addr (storageBytes dir))
      failed done)
    (available : ∀ zero, backing dir slots width = .allocate zero →
      Storage domain r base p slots width wire len owner (storageBytes dir) ∧ extra owner)
    (stack : w 2 = base) (machine : w 10 = base+80) (arg : w 11 = wire) (room : inputStackDepth ≤ base)
    (resume : ∀ cpu addr, addr = 0 ∨ addr = owner → done cpu addr →
      Delivers domain callback ok owner svc cpu goal) :
    Delivers domain callback ok owner svc s goal := by
  unfold PooledPaths at run
  cases plan : backing dir slots width with
  | resident =>
    rw [plan] at run
    exact Delivers.fills run fun _ calls =>
      Delivers.calls calls fun cpu => resume cpu 0 (.inl rfl)
  | allocate zero =>
    rw [plan] at run
    obtain ⟨tracker, _, _, hit, call, cont⟩ := run
    obtain ⟨storage, separation⟩ := available zero plan
    have bound : owner < 2^64 := by have := storage.bound; omega
    let a := allocationRAM (clearLengths m p) zero owner (storageBytes dir) (fun _ => 0)
    obtain ⟨back, t, ready, data, abi, result⟩ := hit.hostReturn a bound
    apply Delivers.call hit (.allocate call result storage.nonzero storage.bound storage.mapped)
      ready data abi
    rw [call.link] at ready
    have clear : AwayFromTracker (clearLengths m p) (base+80) owner (storageBytes dir) := by
      unfold AwayFromTracker
      rw [tracker]
      exact .inr storage.tracker
    have next := cont owner (fun _ => 0) bound clear back t ready data abi result
    dsimp only at next
    rw [if_neg storage.nonzero] at next
    obtain ⟨sources, output, outside⟩ := storage.fresh stack machine arg room
    exact Delivers.fills (next ⟨sources, separation, output⟩ outside) fun _ calls =>
      Delivers.calls calls fun cpu => resume cpu owner (.inr rfl)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Input
