import InputPaths
import InputDebitLayout

/-! A successful backing allocation must leave both callers and all
  persistent inputs intact. The public stack bound includes the deque
  frame and its deepest policy spill. -/
namespace RegScript.RV64.SailProof.Input

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 1200000

open Verifier WalkBatch.Preflight

structure Storage (domain : Nat → Prop) (r : Registers)
    (base p slots width wire len owner size : Nat) : Prop where
  nonzero : owner ≠ 0
  bound : owner+size < 2^64
  mapped : Mapped domain size owner
  stack : OutsideInput base owner size
  output : OutsideOutput r owner size
  tracker : owner+size ≤ r 11+72 ∨ r 11+80 ≤ owner
  workspace : AwayFromWorkspace p slots width owner size
  program : wire+len ≤ owner ∨ owner+size ≤ wire
  constants : dataAddress+rodata.length ≤ owner ∨ owner+size ≤ dataAddress

variable {domain : Nat → Prop} {r w : Registers} {dir : ReleaseControl.Directory}
  {base p slots width wire len owner : Nat}

theorem Storage.fresh (h : Storage domain r base p slots width wire len owner (storageBytes dir))
    (stack : w 2 = base) (machine : w 10 = base+80) (arg : w 11 = wire) (room : inputStackDepth ≤ base) :
    FreshSources domain (dequeView w) owner dir (w 11) len dataAddress rodata.length p slots width ∧
      OutsideOutput r owner (storageBytes dir) ∧
      (owner+storageBytes dir ≤ base ∨ base+512 ≤ owner) := by
  have bottom : dequeView w 2 = base-22576 := by change w 2-22576 = _; rw [stack]
  have state : dequeView w 10 = base+80 := machine
  have gap := h.stack
  unfold OutsideInput at gap
  have outside : OutsideDeque (dequeView w) owner (storageBytes dir) :=
    ⟨by omega, by omega⟩
  rw [arg]
  exact ⟨⟨⟨⟨⟨outside, h.program⟩, h.constants⟩, h.workspace⟩, h.bound, h.mapped, by omega⟩,
    h.output, by omega⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Input
