import WalkExecMoveBank
import PushBank

/-! Tie every live logical bank to its physical descriptor and the
  immutable allocation plan. A nonzero lengths pointer occurs only for
  the implicit queue, whose lengths are stored in the caller workspace. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier SourceOp ReleaseInterpreter

variable {domain : Nat → Prop} {v caller : Registers} {m a : RAM}
  {pc workspace lengths storage slots width cost id : Nat}
  {dir : ReleaseControl.Directory} {program : List UInt8}
  {banks : List ReleaseMachine.Bank} {bank : ReleaseMachine.Bank}
  {b : ReleaseDirectory.Bank}

structure PushRows (domain : Nat → Prop) (v : Registers) (m : RAM)
    (workspace lengths storage : Nat) (dir : ReleaseControl.Directory)
    (banks : List ReleaseMachine.Bank) : Prop where
  plan : ReleaseDirectory.Plan 0 (residentBanks dir.banks) (storageBytes dir)
  count : banks.length = (residentBanks dir.banks).length
  limit : banks.length ≤ 64
  table : lengths = if dir.banks = [] then workspace+1066 else 0
  row : ∀ id bank, banks[id]? = some bank →
    ∃ b first, PushOp.Bank domain m (poolBase v+24 * id) lengths storage bank b first ∧
      (residentBanks dir.banks)[id]? = some b

theorem PushRows.nonempty (rows : PushRows domain v m workspace lengths storage dir banks) :
    banks.length ≠ 0 := by
  rw [rows.count]
  cases h : dir.banks <;> simp [residentBanks]

theorem PushRows.side (rows : PushRows domain v m workspace lengths storage dir banks)
    (live : lengths ≠ 0) : dir.banks = [] ∧ lengths = workspace+1066 := by
  have table := rows.table
  split at table
  · exact ⟨by assumption, table⟩
  contradiction

theorem PushRows.solo (rows : PushRows domain v m workspace lengths storage dir banks)
    (many : 1 < banks.length) : lengths = 0 := by
  by_cases live : lengths = 0
  · exact live
  rw [rows.count, (rows.side live).1] at many
  contradiction

theorem PushRows.placement (rows : PushRows domain v m workspace lengths storage dir banks)
    (decl : (residentBanks dir.banks)[id]? = some b) : Placement b (storageBytes dir) :=
  Placement.declared rows.plan (List.mem_of_getElem? decl)

theorem PushRows.keep (rows : PushRows domain v m workspace lengths storage dir banks)
    (same : ∀ i, v 2+8184 ≤ i → i < v 2+9720 → a i = m i) :
    PushRows domain v a workspace lengths storage dir banks := by
  refine ⟨rows.plan, rows.count, rows.limit, rows.table, ?_⟩
  intro id bank found
  obtain ⟨b, first, data, decl⟩ := rows.row id bank found
  have := (List.getElem?_eq_some_iff.mp found).choose
  have := rows.limit
  refine ⟨b, first, data.keep ?_, decl⟩
  intro i lo hi
  unfold poolBase at lo hi
  exact same i (by omega) (by omega)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight
