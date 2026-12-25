import WalkExecDispatch
import WalkExecNoWork

/-! Prepare a funded instruction from the post-scan machine without
  assuming its reader, jump table or counters survived the writes.
  The allocation must also leave the linked constants unchanged. -/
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

variable {calls : UInt32} {cost : Nat} {b : UInt8} {bs : List UInt8}

structure ExecInput (domain : Nat → Prop) (v caller : Registers) (m : RAM) (addr : Nat)
    (bytes : List Nat) (dir : ReleaseControl.Directory) (work : Work) (calls : UInt32) : Prop where
  wire : ExecWire domain v m (caller 11+dir.starts.1) dir.main
  budget : ExecBudget v m work calls
  rom : ExecConstants domain v m addr bytes

structure WorkspaceSeparation (workspace slots width p n addr size : Nat) : Prop where
  wire : AwayFromWorkspace workspace slots width p n
  rom : AwayFromWorkspace workspace slots width addr size

theorem WorkspaceSeparation.main
    (apart : WorkspaceSeparation workspace slots width origin program.length addr bytes.length)
    (parsed : ReleaseDirectory.parse program = some (dir,cost)) :
    AwayFromWorkspace workspace slots width (origin+dir.starts.1) dir.main.length := by
  have := (slices parsed).last
  have safe := apart.wire
  unfold AwayFromWorkspace at safe ⊢
  omega

theorem RuntimeDirectory.prepareMain
    (data : RuntimeDirectory domain v a program (caller 11) addr bytes dir)
    (writes : LocalWrites v a (arenaReference v caller m program work))
    (input : DequeInput domain v caller pc m program addr bytes work workspace)
    (space : ArenaSpace domain v workspace slots width)
    (apart : WorkspaceSeparation workspace slots width (caller 11) program.length addr bytes.length)
    (parsed : ReleaseDirectory.parse program = some (dir,cost)) (enough : cost ≤ work.remaining.toNat)
    (initial : readLE m 4 (v 10+24) = calls.toNat) :
    ExecInput domain v caller (clearLengths a workspace) addr bytes dir (bodyCost work cost) calls :=
  ⟨(data.mainWire parsed input.wireSafe).clear space (apart.main parsed),
    (data.budget writes input.toDequeCaller parsed enough initial).keep
      (fun k lo hi => clearLengths.machine space k lo hi),
    (data.constantsAt input.constants).clear space apart.rom⟩

structure FreshMain (v : Registers) (storage size origin n addr len : Nat) : Prop where
  program : FreshProgram v storage size origin n
  constants : addr+len ≤ storage ∨ storage+size ≤ addr

theorem ExecInput.allocate {zero : Bool} {contents : RAM}
    (input : ExecInput domain v caller m addr bytes dir work calls)
    (parsed : ReleaseDirectory.parse program = some (dir,cost))
    (fresh : FreshMain v storage size (caller 11) program.length addr bytes.length) :
    ExecInput domain v caller (allocationRAM m zero storage size contents) addr bytes dir work calls := by
  have := (slices parsed).last
  have := fresh.program.2
  exact ⟨input.wire.allocate (by omega), input.budget.allocate fresh.program.1,
    input.rom.allocate fresh.constants⟩

def AtFirstHandler (text : List Nat) (domain : Nat → Prop) (s : Cpu)
    (v caller : Registers) (pc : Nat) (m : RAM) (site start workspace owner storage : Nat)
    (dir : ReleaseControl.Directory) (b : UInt8) (bs : List UInt8) (work : Work) (calls : UInt32) :=
  Link.ThroughFills text domain (fun back =>
    FirstHandler text domain back v caller pc
      (firstRAM v m workspace dir.cursorBanks.length storage (caller 11+dir.starts.1) dir.main.length)
      site start owner (caller 11+dir.starts.1) b bs work calls) s

theorem toFirst.funded
    (run : toFirst text domain s v caller pc m site start workspace owner storage dir)
    (code : Headers text bytes addr start) (entry : DequeCaller domain v caller pc)
    (space : ArenaSpace domain v workspace slots width)
    (apart : WorkspaceSeparation workspace slots width (caller 11) program.length addr bytes.length)
    (input : ExecInput domain v caller m addr bytes dir work calls)
    (parsed : ReleaseDirectory.parse program = some (dir,cost))
    (head : dir.main = b::bs) (normal : Pending (poolBase v) b)
    (funds : work.remaining.toNat ≠ 0) :
    AtFirstHandler text domain s v caller pc m site start workspace owner storage dir b bs work calls := by
  have small := (NanoBase.DirectorySpans.facts parsed).cursors
  have wire := input.wire.first (storage := storage) space small (apart.main parsed)
  unfold toFirst at run
  unfold AtFirstHandler
  apply run.map
  intro back first
  rw [head] at first wire ⊢
  exact first.dispatch code entry wire (input.budget.first entry space small)
    (input.rom.first space small apart.rom) normal funds

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
