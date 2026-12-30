import WalkExecPaths

/-! Run from the caller's original machine, program and workspace
  through all scans, allocator branches and cursor clears to the first
  rs_walk_step call, retaining the scanned directory for later steps. -/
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

def MainEntry (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v caller : Registers)
    (pc : Nat) (m : RAM) (site start : Nat) (program : List UInt8) (addr : Nat) (bytes : List Nat)
    (workspace slots width : Nat) (work : Work) :=
  let ref := arenaReference v caller m program work
  match preflightDecision program work with
  | .inl ok => Outcome text domain s v caller pc ref site program (caller 11) addr bytes (.inl ok)
  | .inr dir => ∃ a, LocalWrites v a ref ∧
      RuntimeDirectory domain v a program (caller 11) addr bytes dir ∧
      (∀ defs, ReleaseControl.definitionsUsing ReleaseControl.frame dir = some (ReleaseControl.Definitions.ready defs) →
        Recorded v 0 a defs) ∧
      StoragePaths text domain s v caller pc a site start workspace slots width dir

theorem DequeInput.tableAfterScan
    (input : DequeInput domain v caller pc m program addr bytes work workspace)
    (space : ArenaSpace domain v workspace slots width)
    (writes : LocalWrites v a (arenaReference v caller m program work)) :
    ∀ k, v 10+8 ≤ k → k < v 10+16 → clearLengths a workspace k = m k := by
  have := input.top
  have := input.machine
  have := input.high
  intro k lo hi
  rw [clearLengths.machine space k (by omega) (by omega), writes k (by omega),
    arenaReference, preflightRAM.keep (by omega), input.keepMachine (by omega) (by omega)]

theorem DequeInput.pagesAfterScan
    (input : DequeInput domain v caller pc m program addr bytes work workspace)
    (space : ArenaSpace domain v workspace slots width)
    (writes : LocalWrites v a (arenaReference v caller m program work)) :
    ResidentPages domain v workspace (clearLengths a workspace) := by
  have := input.top
  have := input.machine
  have := input.high
  have := input.pages.safe.1
  have := input.pages.safe.2
  have := input.pages.clear
  apply input.pages.keep (input.tableAfterScan space writes)
  intro k lo hi
  rw [show clearLengths a workspace k = a k from if_neg (by omega), writes k (by omega),
    arenaReference, preflightRAM.keep (by omega), input.pages.safe.keep k lo hi]

theorem DequeStart.main (prologue : DequeStart (loadLinked text 0) site)
    (layout : LayoutCode text site addr bytes) (reset : ArenaStart (loadLinked text 0) site)
    (code : ExecCode text site start)
    (entry : Ready s caller (ptr (site-365))) (ram : Covers s m domain)
    (input : DequeInput domain v caller pc m program addr bytes work workspace)
    (space : ArenaSpace domain v workspace slots width) (data : ArenaHeader m workspace slots width) :
    Link.ThroughFills text domain (fun back =>
      MainEntry text domain back v caller pc m site start program addr bytes workspace slots width work) s := by
  apply (prologue.arena layout reset code.choice entry ram input space data).map
  intro back result
  unfold ArenaOutcome at result
  unfold MainEntry
  cases decision : preflightDecision program work with
  | inl ok => rw [decision] at result; exact result
  | inr d =>
    rw [decision] at result
    obtain ⟨_, _, writes, live⟩ := result
    exact ⟨_, writes, live.data, live.records, live.paths code input.toDequeCaller space
      (input.pagesAfterScan space writes) decision⟩

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
