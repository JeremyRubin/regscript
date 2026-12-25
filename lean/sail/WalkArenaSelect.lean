import WalkArenaRequest

/-! Determine the observable allocator boundary from the decoded
  directory and workspace size. Equality with the reserve permits
  reuse only when the directory contains no arrays. -/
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

inductive Backing where
  | resident
  | allocate (zero : Bool)

def backing (dir : ReleaseControl.Directory) (slots width : Nat) :=
  if arrayFlag dir then Backing.allocate true
  else if storageBytes dir ≤ slots*width then Backing.resident
  else Backing.allocate false

def Selected (text : List Nat) (domain : Nat → Prop) (s : Cpu) (t : Registers)
    (m : RAM) (site workspace width size : Nat) (plan : Backing) : Prop :=
  match plan with
  | .resident => ∃ fuel, Link.AtPC text domain s fuel (site+179) t m ∧
      t 9 = 0 ∧ t 22 = residentBase workspace width
  | .allocate zero => ∃ fuel, Link.AtPC text domain s fuel (allocPC zero) t m ∧
      ArenaRequest t site size zero

theorem Steady.trans (first : Steady w t) (next : Steady t u) : Steady w u :=
  fun k ne q a b c d e => (next k ne q a b c d e).trans (first k ne q a b c d e)

theorem Steady.ofRestores (same : Restores w t) : Steady w t :=
  fun k ne q _ _ _ _ _ => same k ne q

theorem ArenaChoice.select (code : ArenaChoice (loadLinked text 0) site) (image : Link.Image text)
    (space : ArenaSpace domain v workspace slots width) (data : ArenaHeader m workspace slots width)
    (hit : Link.AtPC text domain s fuel (arenaBranch site dir) w m)
    (regs : ArenaRegs w workspace dir.cursorBanks.length) (bytes : w 11 = storageBytes dir)
    (positive : 0 < storageBytes dir) (limit : storageBytes dir ≤ 520000) :
    ∃ t, Steady w t ∧ ArenaRegs t workspace dir.cursorBanks.length ∧
      Selected text domain s t m site workspace width (storageBytes dir) (backing dir slots width) := by
  unfold arenaBranch at hit
  unfold backing
  split
  · rename_i arrays
    rw [if_pos arrays] at hit
    obtain ⟨_, step, same, call⟩ := code.request image true hit bytes positive limit
    exact ⟨_, .ofRestores same, regs.after same, _, step, call⟩
  rename_i plain
  rw [if_neg plain] at hit
  obtain ⟨_, step, same, cell, length⟩ := code.compare image space data hit regs bytes
  split
  · rename_i fits
    rw [if_pos fits] at step
    obtain ⟨_, endStep, kept, finalRegs, null, ptr⟩ :=
      code.reuse image space step (regs.after same) cell fits positive
    exact ⟨_, (Steady.ofRestores same).trans kept, finalRegs, _, endStep, null, ptr⟩
  rename_i large
  rw [if_neg large] at step
  obtain ⟨_, endStep, keep, call⟩ := code.request image false step length positive limit
  have saved := composeSaved same keep
  exact ⟨_, .ofRestores saved, regs.after saved, _, endStep, call⟩

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
