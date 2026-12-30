import WalkExecFirst

/-! From the storage decision, follow each possible allocator
  return. Only using a nonnull allocation requires separation from
  the caller's stack and machine. -/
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
variable {p n start owner storage : Nat}

def toFirst (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v caller : Registers)
    (pc : Nat) (m : RAM) (site start workspace owner storage : Nat)
    (dir : ReleaseControl.Directory) :=
  Link.ThroughFills text domain (fun back => FirstExec text domain back v caller pc
    (firstRAM v m workspace dir.cursorBanks.length storage
      (caller 11+dir.starts.1) dir.main.length) site start owner) s

def StoragePaths (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v caller : Registers)
    (pc : Nat) (m : RAM) (site start workspace slots width : Nat)
    (dir : ReleaseControl.Directory) :=
  match backing dir slots width with
  | .resident => toFirst text domain s v caller pc (clearLengths m workspace)
      site start workspace 0 (residentBase workspace width) dir
  | .allocate zero =>
    ThroughAllocation text domain s (clearLengths m workspace) (caller 10) site (storageBytes dir) zero
      fun p a back => if p = 0 then ∃ fuel u, Preserved caller u ∧ u 10 = 0 ∧
        Link.AtPC text domain back fuel pc u (allocationError (clearLengths m workspace) workspace)
      else OutsideDeque v p (storageBytes dir) →
        toFirst text domain back v caller pc a site start workspace p p dir

structure ExecCode (text : List Nat) (site start : Nat) : Prop where
  image : Link.Image text
  exit : DequeExit (loadLinked text 0) site
  choice : ArenaChoice (loadLinked text 0) site
  cursor : CursorCode (loadLinked text 0) site
  entry : ExecEntry (loadLinked text 0) site start

theorem AtArena.paths
    (live : AtArena text domain s v w caller pc m site program addr bytes workspace slots width dir)
    (code : ExecCode text site start) (entry : DequeCaller domain v caller pc)
    (space : ArenaSpace domain v workspace slots width)
    (pages : ResidentPages domain v workspace (clearLengths m workspace))
    (decision : preflightDecision program work = .inr dir) :
    StoragePaths text domain s v caller pc m site start workspace slots width dir := by
  obtain ⟨_, _, _, parsed, _⟩ := preflightDecision.complete decision
  have small := (NanoBase.DirectorySpans.facts parsed).cursors
  have fields := live.data.execFields space
  unfold StoragePaths
  cases plan : backing dir slots width with
  | resident =>
    exact (live.resident plan).1.first code.cursor code.entry code.image entry space small fields pages
  | allocate zero =>
    obtain ⟨_, _, hit, call, resume⟩ := live.allocated code.choice code.exit code.image space plan
    refine ⟨_, _, hit, call, ?_⟩
    intro p contents fits clear back t ready ram same value
    have out := resume p contents fits clear back t ready ram same value
    unfold AllocationResult at out
    split
    · rename_i null
      rw [if_pos null] at out
      exact out
    rename_i valid
    rw [if_neg valid] at out
    intro fresh
    apply (out.fresh fresh).first code.cursor code.entry code.image entry space small
      (fields.allocate fresh)
    have := fresh.2
    unfold AwayFromTracker at clear
    rw [← entry.machine] at clear
    apply pages.keep <;> intro k lo hi <;> exact allocationRAM.outside (by omega)

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
