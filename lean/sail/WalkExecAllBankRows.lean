import WalkExecPushRows
import WalkExecAllPushSlot

/-! A bank operation can replace the front and count of any row.
  Distinct row indices always have disjoint slot footprints. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

variable {domain : Nat → Prop} {v : Registers} {m a : RAM}
  {workspace lengths storage id first next j i k : Nat} {dir : ReleaseControl.Directory}
  {banks : List ReleaseMachine.Bank} {bank : ReleaseMachine.Bank}
  {b c : ReleaseDirectory.Bank} {values : List Bytes}

theorem PushRows.updated
    (rows : PushRows domain v m workspace lengths storage dir banks)
    (found : banks[id]? = some bank) (decl : (residentBanks dir.banks)[id]? = some b)
    (row : PushOp.Bank domain m (poolBase v+24 * id) lengths storage bank b first)
    (same : ∀ j, poolBase v ≤ j → j < poolBase v+1536 →
      (j < poolBase v+24 * id+8 ∨ poolBase v+24 * id+16 ≤ j) → a j = m j)
    (head : readLE a 4 (poolBase v+24 * id+8) = next)
    (count : readLE a 4 (poolBase v+24 * id+12) = values.length)
    (bounded : next < b.capacity) (valid : values.length ≤ b.capacity) :
    PushRows domain v a workspace lengths storage dir (banks.set id {bank with values}) := by
  have inside := (List.getElem?_eq_some_iff.mp found).choose
  have := rows.limit
  refine ⟨rows.plan, by simpa using rows.count, by simpa using rows.limit, rows.table, ?_⟩
  intro j source lookup
  by_cases selected : id = j
  · subst j
    rw [List.getElem?_set_self inside] at lookup
    cases lookup
    have r := row.row
    refine ⟨b, next, ⟨⟨r.room, r.mapped, ?_, ?_, head, count, ?_, ?_,
      bounded, valid, r.positive, r.limit, r.space⟩, row.shape, row.stride, row.side⟩, decl⟩
    all_goals
      refine (read_same _ _ (fun p lo hi => same p (by omega) (by omega) (by omega))).trans ?_
    exact r.offset
    exact r.capacity
    exact r.width
    exact r.stride
  rw [List.getElem?_set_ne selected] at lookup
  have := (List.getElem?_eq_some_iff.mp lookup).choose
  obtain ⟨d, start, data, item⟩ := rows.row j source lookup
  exact ⟨d, start, data.keep (fun p lo hi => same p (by omega) (by omega) (by omega)), item⟩

/-- A side table can only belong to a single implicit bank. For
    distinct rows both length words live inside the planned spans. -/
theorem PushRows.apart
    (rows : PushRows domain v m workspace lengths storage dir banks)
    (decl : (residentBanks dir.banks)[id]? = some b)
    (other : (residentBanks dir.banks)[j]? = some c)
    (diff : id ≠ j) (first : i < b.capacity) (second : k < c.capacity)
    {p : Nat} (byte : PushOp.SlotByte c lengths storage k p) :
    ¬PushOp.SlotByte b lengths storage i p := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp decl
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp other
  have sorted := List.pairwise_iff_getElem.mp (ReleaseDirectory.plan_pairwise rows.plan)
  rw [rows.solo (by rw [rows.count]; omega)] at byte ⊢
  rcases Nat.lt_or_gt_of_ne diff with lt | gt
  · exact byte.later first (sorted id j hi hj lt)
  exact fun clash => clash.later second (sorted j id hj hi gt) byte

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight
