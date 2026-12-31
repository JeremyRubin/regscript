import WalkArenaAllocation

/-! Both nonnull host returns and reuse reach the same instruction
  with the storage and ownership registers set. Keep the spill frame
  relative to the pre-allocation RAM until freshness is supplied. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

open Native.Scan CSource.ReleaseScan

open CSource.Charge

variable {domain : Nat → Prop} {v w t r u caller : Registers} {s : Cpu} {m a z : RAM}
  {text bytes : List Nat} {site fuel pc addr workspace origin slots width size count : Nat}
  {program : List UInt8} {work : Work} {dir : ReleaseControl.Directory}

variable {zero : Bool} {p owner storage : Nat}

structure AtStorage (text : List Nat) (domain : Nat → Prop) (s : Cpu)
    (v caller : Registers) (pc : Nat) (before m : RAM)
    (site workspace count owner storage : Nat) : Prop where
  active : ∃ fuel w, Link.AtPC text domain s fuel (site+179) w m ∧
    TableArgs domain v w ∧ DequeFrame domain v w caller pc before ∧
    ArenaRegs w workspace count ∧ w 9 = owner ∧ w 22 = storage

def AllocationResult (text : List Nat) (domain : Nat → Prop)
    (v caller : Registers) (pc : Nat) (before : RAM) (site workspace count p : Nat)
    (m : RAM) (s : Cpu) :=
  if p = 0 then ∃ fuel u, Preserved caller u ∧ u 10 = 0 ∧
    Link.AtPC text domain s fuel pc u (allocationError before workspace)
  else AtStorage text domain s v caller pc before m site workspace count p p

theorem AtArena.allocated
    (live : AtArena text domain s v w caller pc m site program addr bytes workspace slots width dir)
    (code : ArenaChoice (loadLinked text 0) site)
    (exit : DequeExit (loadLinked text 0) site) (image : Link.Image text)
    (space : ArenaSpace domain v workspace slots width)
    (request : backing dir slots width = .allocate zero) :
    ThroughAllocation text domain s (clearLengths m workspace) (caller 10) site (storageBytes dir) zero
      (AllocationResult text domain v caller pc (clearLengths m workspace)
        site workspace dir.cursorBanks.length) := by
  have selected := live.selected
  rw [request] at selected
  obtain ⟨fuel, hit, call⟩ := selected
  refine ⟨fuel, w, hit, call, ?_⟩
  intro p contents fits _ back t ready ram saved value
  unfold AllocationResult
  split
  · rename_i null
    rw [null] at ram value
    exact code.null exit image space live.regs live.frame ready ram saved value
  rename_i valid
  obtain ⟨_, _, step, same, regs, owned, payload⟩ :=
    code.returned image ready ram live.regs saved value fits
  rw [if_pos valid] at step
  exact ⟨_, _, step, live.args.after same step, live.frame.steady same, regs, owned, payload⟩

theorem AtArena.resident
    (live : AtArena text domain s v w caller pc m site program addr bytes workspace slots width dir)
    (reuse : backing dir slots width = .resident) :
    AtStorage text domain s v caller pc (clearLengths m workspace) (clearLengths m workspace)
      site workspace dir.cursorBanks.length 0 (residentBase workspace width) ∧
    storageBytes dir ≤ slots*width ∧ arrayFlag dir = false := by
  have selected := live.selected
  rw [reuse] at selected
  obtain ⟨_, hit, owned, ptr⟩ := selected
  refine ⟨⟨_, _, hit, live.args, live.frame, live.regs, owned, ptr⟩, ?_⟩
  unfold backing at reuse
  split at reuse
  · contradiction
  rename_i plain
  split at reuse
  · exact ⟨by assumption, Bool.eq_false_iff.mpr plain⟩
  contradiction

theorem AtStorage.fresh {contents : RAM} {before : RAM}
    (live : AtStorage text domain s v caller pc before
      (allocationRAM before zero p size contents) site workspace count p p)
    (away : OutsideDeque v p size) :
    let a := allocationRAM before zero p size contents
    AtStorage text domain s v caller pc a a site workspace count p p := by
  obtain ⟨_, _, hit, args, frame, regs, own, ptr⟩ := live.active
  have := away.1
  exact ⟨_, _, hit, args, frame.keepSpills (fun _ _ _ => allocationRAM.outside (by omega)),
    regs, own, ptr⟩

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
