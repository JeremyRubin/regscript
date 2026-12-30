import WalkExecMainState
import WalkExecRoute

/-! Initialize the return-driver invariant from the main slice and
  concrete stack stores. Keep the fee-adjusted meter and jump table
  in the very same RAM as the first rs_walk_step. -/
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

variable {cost : Nat} {calls : UInt32}

def mainReader (dir : ReleaseControl.Directory) : Suspended :=
  ⟨dir.starts.1, dir.main.length, 0, 0, false⟩

theorem execRAM.resumed (fits : origin+dir.starts.1 < 2^64) (small : dir.main.length < 2^32) :
    let a := execRAM v m (origin+dir.starts.1) dir.main.length
    Resumed v a origin (mainReader dir) ∧ readLE a 4 (v 2+10548) = 0 := by
  dsimp only [execRAM, initReader, mainReader]
  rw [show execView v 12 = v 2+10088 from rfl]
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · iterate 2 rw [read_disjoint _ _ _ _ _ _ (by omega)]
    exact read_store _ _ _ _ fits
  · rw [read_disjoint _ _ _ _ _ _ (by omega)]
    exact read_store _ _ _ _ (by omega)
  · exact read_store _ _ _ _ (by decide)
  iterate 5 rw [read_disjoint _ _ _ _ _ _ (by omega)]
  exact read_store _ _ _ _ (by decide)

theorem DriverData.initial (data : DriverData domain v m origin program dir.routines.length)
    (entry : DequeCaller domain v caller pc) (space : ArenaSpace domain v workspace slots width)
    (apart : AwayFromWorkspace workspace slots width origin program.length)
    (fields : ExecFields domain v m (origin+dir.starts.1) dir.main.length)
    (parsed : ReleaseDirectory.parse program = some (dir,cost)) :
    DriverState domain v
      (firstRAM v m workspace dir.cursorBanks.length storage (origin+dir.starts.1) dir.main.length)
      origin program dir.routines.length (mainReader dir) [] := by
  have small := (NanoBase.DirectorySpans.facts parsed).cursors
  have := data.bytes.range
  have := data.bytes.small
  have cut := (slices parsed).last
  have setup := fields.initialized (storage := storage) entry space small
  obtain ⟨reader, depth⟩ := execRAM.resumed (v := v) (origin := origin) (dir := dir)
    (m := storageRAM v m workspace dir.cursorBanks.length storage) (by omega) (by omega)
  exact ⟨data.first entry space small apart, execRAM.returns setup entry, reader, depth,
    ⟨Nat.zero_le _, Nat.le_of_eq cut⟩, by simp⟩

structure ExecutionState (domain : Nat → Prop) (v : Registers) (m : RAM) (origin : Nat)
    (program : List UInt8) (count addr : Nat) (bytes : List Nat) (work : Work) (calls : UInt32)
    (cur : Suspended) (fs : List Suspended) : Prop where
  driver : DriverState domain v m origin program count cur fs
  budget : ExecBudget v m work calls
  rom : ExecConstants domain v m addr bytes
  outside : OutsideDeque v origin program.length

structure MainData (domain : Nat → Prop) (v : Registers) (m : RAM) (origin : Nat)
    (program : List UInt8) (dir : ReleaseControl.Directory) (addr : Nat) (bytes : List Nat)
    (work : Work) (calls : UInt32) : Prop where
  driver : DriverData domain v m origin program dir.routines.length
  fields : ExecFields domain v m (origin+dir.starts.1) dir.main.length
  budget : ExecBudget v m work calls
  rom : ExecConstants domain v m addr bytes
  outside : OutsideDeque v origin program.length

theorem MainData.allocate {zero : Bool} {contents : RAM}
    (data : MainData domain v m origin program dir addr bytes work calls)
    (fresh : FreshMain v storage size origin program.length addr bytes.length) :
    MainData domain v (allocationRAM m zero storage size contents) origin program dir addr bytes work calls :=
  ⟨data.driver.allocate fresh.program, data.fields.allocate fresh.program.1,
    data.budget.allocate fresh.program.1, data.rom.allocate fresh.constants, data.outside⟩

theorem MainData.initial (data : MainData domain v m origin program dir addr bytes work calls)
    (entry : DequeCaller domain v caller pc) (space : ArenaSpace domain v workspace slots width)
    (apart : WorkspaceSeparation workspace slots width origin program.length addr bytes.length)
    (parsed : ReleaseDirectory.parse program = some (dir,cost)) :
    ExecutionState domain v
      (firstRAM v m workspace dir.cursorBanks.length storage (origin+dir.starts.1) dir.main.length)
      origin program dir.routines.length addr bytes work calls (mainReader dir) [] := by
  have small := (NanoBase.DirectorySpans.facts parsed).cursors
  exact ⟨data.driver.initial entry space apart.wire data.fields parsed,
    data.budget.first entry space small, data.rom.first space small apart.rom, data.outside⟩

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
