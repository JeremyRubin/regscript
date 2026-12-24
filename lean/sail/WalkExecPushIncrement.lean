import WalkExecPushRows
import PushRun

/-! Source and register writes leave the descriptor rows untouched.
  A successful push updates just the live count in row zero. -/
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
variable {first ptr : Nat} {xs : List UInt8} {u : Registers}

theorem PushRows.ranged (rows : PushRows domain v m workspace lengths storage dir banks)
    (entry : DequeCaller domain v caller pc) (writes : RangeWrites v a m) :
    PushRows domain v a workspace lengths storage dir banks := by
  have := entry.top
  have := entry.high
  have := entry.machine
  exact rows.keep fun i lo hi => writes i (by omega) (by omega) (by omega) (by omega)

theorem PushRows.stored (rows : PushRows domain v m workspace lengths storage dir banks)
    (entry : DequeCaller domain v caller pc) (space : ArenaSpace domain v workspace slots width)
    (writes : StoreWrites v workspace width a m) :
    PushRows domain v a workspace lengths storage dir banks := by
  have := entry.top
  have := entry.high
  have := entry.machine
  have away := space.safe.1
  unfold workspaceSize at away
  exact rows.keep fun i lo hi =>
    writes i (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

theorem PushRows.head (data : PushOp.Bank domain m (poolBase v) lengths storage bank b first)
    (free : bank.values.length < b.capacity)
    (same : ∀ i, poolBase v ≤ i → i < poolBase v+24 → a i = m i) (xs : List UInt8) :
    PushOp.Bank domain (PushOp.increment a (poolBase v) bank.values.length)
      (poolBase v) lengths storage {bank with values := bank.values ++ [xs]} b first := by
  have row := (data.keep same).row
  have bound := row.small
  refine ⟨?_, data.shape, data.stride, data.side⟩
  change SourceOp.Row _ _ _ _ _ _ (bank.values ++ [xs]).length
  rw [List.length_append, List.length_singleton]
  refine ⟨row.room, row.mapped, ?_, ?_, ?_, ?_, ?_, ?_, row.cursor, free,
    row.positive, row.limit, row.space⟩
  · exact (read_disjoint _ _ _ _ _ _ (by omega)).trans row.offset
  · exact (read_disjoint _ _ _ _ _ _ (by omega)).trans row.capacity
  · exact (read_disjoint _ _ _ _ _ _ (by omega)).trans row.start
  · exact read_store _ _ _ _ (by omega)
  · exact (read_disjoint _ _ _ _ _ _ (by omega)).trans row.width
  exact (read_disjoint _ _ _ _ _ _ (by omega)).trans row.stride

theorem PushRows.increment (rows : PushRows domain v m workspace lengths storage dir (bank::banks))
    (data : PushOp.Bank domain m (poolBase v) lengths storage bank b first)
    (decl : (residentBanks dir.banks)[0]? = some b)
    (free : bank.values.length < b.capacity)
    (same : ∀ i, v 2+8184 ≤ i → i < v 2+9720 → a i = m i) :
    PushRows domain v (PushOp.increment a (poolBase v) bank.values.length)
      workspace lengths storage dir ({bank with values := bank.values ++ [xs]}::banks) := by
  refine ⟨rows.plan, rows.count, rows.limit, rows.table, ?_⟩
  intro id source found
  cases id with
  | zero =>
    cases found
    exact ⟨b, first, head data free (fun i lo hi => same i lo (by unfold poolBase at hi; omega)) xs,
      decl⟩
  | succ i =>
    have lookup : (bank::banks)[i+1]? = some source := found
    obtain ⟨c, n, slot, item⟩ := (rows.keep same).row (i+1) source lookup
    refine ⟨c, n, slot.keep ?_, item⟩
    intro k lo hi
    unfold PushOp.increment
    exact store_outside _ _ _ _ _ (by omega)

theorem PushRows.push (rows : PushRows domain v m workspace lengths storage dir (bank::banks))
    (data : PushOp.Bank domain m (poolBase v) lengths storage bank b first)
    (decl : (residentBanks dir.banks)[0]? = some b)
    (free : bank.values.length < b.capacity)
    (same : ∀ i, v 2+8184 ≤ i → i < v 2+9720 →
      let n := Deque.index first bank.values.length b.capacity
      let dest := slotPtr storage b n
      PushOp.copied (PushOp.saved u m) b lengths n dest ptr xs.length i = m i) :
    PushRows domain v (PushOp.written u m (poolBase v) lengths storage ptr xs bank b first)
      workspace lengths storage dir ({bank with values := bank.values ++ [xs]}::banks) :=
  rows.increment data decl free same

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight
