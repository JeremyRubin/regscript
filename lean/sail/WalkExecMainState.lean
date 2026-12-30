import WalkExecDriveRun
import WalkExecNoWork

/-! Recover the driver's program, directory and machine pointers
  from the caller before the first rs_walk_step. Machine.program_start
  is an explicit condition on the original machine. -/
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

variable {cost : Nat}

theorem RuntimeDirectory.driver
    (data : RuntimeDirectory domain v a program (caller 11) addr bytes dir)
    (writes : LocalWrites v a (arenaReference v caller m program work))
    (input : DequeInput domain v caller pc m program addr bytes work workspace)
    (space : ArenaSpace domain v workspace slots width)
    (apart : AwayFromWorkspace workspace slots width (caller 11) program.length)
    (parsed : ReleaseDirectory.parse program = some (dir,cost))
    (base : readLE m 8 (v 10+72) = caller 11) :
    DriverData domain v (clearLengths a workspace) (caller 11) program dir.routines.length := by
  have src : ExecWire domain v a (caller 11) program :=
    ⟨input.short, input.endPtr, input.wireSafe.1, input.wire, data.source.byte⟩
  have := input.top
  have := input.high
  have := input.machine
  have := input.fits 2
  have := input.low
  have small := (NanoBase.DirectorySpans.facts parsed).routines
  refine ⟨src.clear space apart, (read_same _ _ ?_).trans base, (data.execFields space).pool,
    ?_, small, ?_, ?_⟩
  · intro k lo hi
    rw [clearLengths.machine space k (by omega) (by omega), writes k (by omega), arenaReference,
      preflightRAM.keep (by omega), input.keepMachine (by omega) (by omega)]
  · unfold poolBase; omega
  · change readLE _ 4 (v 2+9728) = _
    exact (read_same _ _ (fun k lo hi =>
      clearLengths.stack space k (by omega) (by omega))).trans data.count
  · unfold poolBase
    exact fun k lo hi => input.stack k (by omega) (by omega)

theorem DriverData.preserved (data : DriverData domain v m origin program count)
    (wire : ∀ k, origin ≤ k → k < origin+program.length → a k = m k)
    (top : ∀ k, v 10 ≤ k → k < v 10+352 → a k = m k)
    (header : ∀ k, v 2+9728 ≤ k → k < v 2+9732 → a k = m k) :
    DriverData domain v a origin program count := by
  refine ⟨data.bytes.keep wire, (read_same _ _ ?_).trans data.programBase,
    (read_same _ _ ?_).trans data.pool, data.directory.fits, data.directory.small,
    (read_same _ _ ?_).trans data.directory.size, data.directory.mapped⟩
  · exact fun k lo hi => top k (by omega) (by omega)
  · exact fun k lo hi => top k (by omega) (by omega)
  · unfold poolBase
    exact fun k lo hi => header k (by omega) (by omega)

theorem DriverData.allocate {zero : Bool} {contents : RAM}
    (data : DriverData domain v m origin program count)
    (fresh : FreshProgram v storage size origin program.length) :
    DriverData domain v (allocationRAM m zero storage size contents) origin program count := by
  obtain ⟨⟨stack, machine⟩, wire⟩ := fresh
  apply data.preserved <;> intro k lo hi <;> exact allocationRAM.outside (by omega)

theorem DriverData.first (data : DriverData domain v m origin program dir.routines.length)
    (entry : DequeCaller domain v caller pc) (space : ArenaSpace domain v workspace slots width)
    (small : dir.cursorBanks.length ≤ 255)
    (apart : AwayFromWorkspace workspace slots width origin program.length) :
    DriverData domain v
      (firstRAM v m workspace dir.cursorBanks.length storage (origin+dir.starts.1) dir.main.length)
      origin program dir.routines.length := by
  have := space.headerSize
  have := space.safe.1
  have := data.bytes.outside
  unfold AwayFromWorkspace at apart
  apply data.preserved
  · intro k lo hi
    rw [firstRAM, execRAM.keep (by omega) (by omega), storageRAM.keep (by omega) (by omega) (by omega)]
  · exact fun k lo hi => firstRAM.machine entry space small lo hi
  · intro k lo hi
    rw [firstRAM, execRAM.keep (by omega) (by omega), storageRAM.keep (by omega) (by omega) (by omega)]

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
