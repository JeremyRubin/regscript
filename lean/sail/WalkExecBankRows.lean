import WalkDequeInput
import SourceBankZero

/-! Read the initial physical descriptor table as release banks.
  The implicit queue uses a separate length table and has no live slots. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

variable {domain : Nat → Prop} {v t caller : Registers} {m a : RAM}
  {pc id storage size used lengths out workspace slots width cost : Nat}
  {b : ReleaseDirectory.Bank} {banks : List ReleaseDirectory.Bank}
  {bank : ReleaseMachine.Bank} {dir : ReleaseControl.Directory} {program : List UInt8}

open SourceOp ReleaseInterpreter

theorem BankCells.row (cells : BankCells v m id b)
    (entry : DequeCaller domain v caller pc) (small : id < 64)
    (placed : Placement b size) (room : storage+size ≤ 2^64) :
    SourceOp.Row domain m (poolBase v+24 * id) storage b 0 b.count := by
  have := entry.top
  have := entry.fits 2
  have := entry.low
  have := placed.extent
  refine ⟨?_, ?_, cells.offset, cells.capacity, cells.first, cells.count, cells.width, cells.stride,
    placed.capacity, placed.count, placed.positive, Nat.le_trans placed.extent placed.limit, ?_⟩
  · unfold poolBase; omega
  · intro k lo hi
    unfold poolBase at lo hi
    exact entry.stack k (by omega) (by omega)
  omega

theorem initialCount (banks : List ReleaseDirectory.Bank) :
    (initialBanks banks).length = (residentBanks banks).length := by
  cases banks <;> simp [initialBanks, residentBanks]

theorem BankRows.fresh (rows : BankRows v m (residentBanks banks))
    (entry : DequeCaller domain v caller pc) (plan : ReleaseDirectory.Plan 0 banks used)
    (room : storage+arenaBytes banks used ≤ 2^64)
    (apart : storage+arenaBytes banks used ≤ v 10 ∨ v 10+360 ≤ storage)
    (zero : banks.any ReleaseDirectory.Bank.array = true →
      lengths = 0 ∧ Cleared domain m storage (arenaBytes banks used) ∧
      (out+16 ≤ storage ∨ storage+arenaBytes banks used ≤ out))
    (found : (initialBanks banks)[id]? = some bank) :
    ∃ b first, Cells domain m (v 10) out (poolBase v+24 * id) storage lengths bank b first := by
  have bound := (List.getElem?_eq_some_iff.mp found).choose
  rw [initialCount] at bound
  have small := Nat.lt_of_lt_of_le bound rows.limit
  cases banks with
  | nil =>
    cases id with
    | zero =>
      cases found
      let implicitBank : ReleaseDirectory.Bank := ⟨0,1000,520,520,0⟩
      have row := (rows.cells 0 implicitBank rfl).row
        entry small Placement.defaultBank (storage := storage) room
      rw [show implicitBank.count = 0 by decide +kernel] at row
      exact ⟨implicitBank, 0, row, fun i xs live => by cases i <;> cases live⟩
    | succ i => cases found
  | cons b rest =>
    change ((b::rest).map freshBank)[id]? = some bank at found
    rw [List.getElem?_map] at found
    obtain ⟨desc, item, rfl⟩ := Option.map_eq_some_iff.mp found
    have member := List.mem_of_getElem? item
    have placed := Placement.declared plan member
    have data := (rows.cells id desc item).row entry small placed (storage := storage) room
    refine ⟨desc, 0, placed.fresh ?_ apart data⟩
    intro array
    exact zero (List.any_eq_true.mpr ⟨desc, member, array⟩)

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
