import WalkExecPushRows
import WalkExecFirst

/-! Construct writable rows at preflight and preserve them through both
  arena launch paths. The implicit queue uses 2,000 workspace bytes for
  lengths. Declared variable-width rows use their two inline bytes. -/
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

private theorem residentPlan {decls : List ReleaseDirectory.Bank} {size : Nat}
    (plan : ReleaseDirectory.Plan 0 decls size) :
    ReleaseDirectory.Plan 0 (residentBanks decls) (arenaBytes decls size) := by
  cases decls with
  | nil =>
    change ReleaseDirectory.Plan 0 (residentBanks []) 520000
    exact ⟨rfl, ⟨by decide, by decide, by decide, rfl, by decide⟩, rfl, by decide⟩
  | cons => exact plan

private theorem initialDescriptor {decls : List ReleaseDirectory.Bank}
    (table : lengths = if decls = [] then workspace+2046 else 0)
    (found : (initialBanks decls)[id]? = some bank) :
    ∃ b, (residentBanks decls)[id]? = some b ∧ bank.values.length = b.count ∧
      bank.shape = ⟨b.width, b.capacity, decide (PushOp.fixedWidth lengths b ≠ 1)⟩ ∧
      (lengths ≠ 0 → b.capacity = 1000) := by
  cases decls with
  | nil =>
    cases id with
    | succ => cases found
    | zero =>
      cases found
      have nonzero : lengths ≠ 0 := by rw [table, if_pos rfl]; omega
      refine ⟨⟨0,1000,520,520,0⟩, rfl, rfl, ?_, fun _ => rfl⟩
      rw [PushOp.fixedWidth, if_neg (fun h => nonzero h.1)]
      rfl
  | cons b rest =>
    change ((b::rest).map freshBank)[id]? = some bank at found
    rw [List.getElem?_map] at found
    obtain ⟨desc, item, rfl⟩ := Option.map_eq_some_iff.mp found
    have zero : lengths = 0 := by rw [table, if_neg (by simp)]
    refine ⟨desc, item, List.length_replicate, ?_, fun ne => (ne zero).elim⟩
    change (⟨_, _, desc.variable⟩ : BankStorage.Shape) = _
    by_cases same : desc.stride = desc.width
    · simp [ReleaseDirectory.Bank.variable, PushOp.fixedWidth, zero, same]
    simp [ReleaseDirectory.Bank.variable, PushOp.fixedWidth, zero, same, Ne.symm same]

theorem BankStorage.pushRows (data : BankStorage v m dir.banks dir.bankBytes)
    (entry : DequeCaller domain v caller pc) (parsed : ReleaseDirectory.parse program = some (dir,cost))
    (pointer : readLE m 8 (v 10) = workspace)
    (room : storage+storageBytes dir ≤ 2^64)
    (apart : workspace+4046 ≤ storage ∨ storage+storageBytes dir ≤ workspace+2046) :
    PushRows domain v m workspace (readLE m 8 (v 2+9744)) storage dir (initialBanks dir.banks) := by
  have plan := residentPlan (ReleaseDirectory.parse_plan parsed)
  have table : readLE m 8 (v 2+9744) = if dir.banks = [] then workspace+2046 else 0 := by
    have lengths := data.lengths
    split <;> rename_i decl
    · rw [if_pos decl] at lengths
      exact lengths.2.trans (by rw [pointer])
    rwa [if_neg decl] at lengths
  have limit : (initialBanks dir.banks).length ≤ 64 := by rw [initialCount]; exact data.rows.limit
  refine ⟨plan, initialCount _, limit, table, ?_⟩
  intro id bank found
  obtain ⟨b, decl, count, shape, cap⟩ := initialDescriptor table found
  have small := Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp found).choose limit
  have placed : Placement b (storageBytes dir) := Placement.declared plan (List.mem_of_getElem? decl)
  have row := (data.rows.cells id b decl).row entry small placed room
  rw [← count] at row
  refine ⟨b, 0, ⟨row, shape, ?_, ?_⟩, decl⟩
  · have := placed.stride
    split <;> omega
  intro live
  have := cap live
  have := placed.extent
  split at table <;> omega

variable {p n count : Nat}

private theorem firstRAM.pushRows (data : BankStorage v m dir.banks dir.bankBytes)
    (entry : DequeCaller domain v caller pc) (space : ArenaSpace domain v workspace slots width)
    (parsed : ReleaseDirectory.parse program = some (dir,cost)) (small : count ≤ 255)
    (preserved : ∀ i, v 2+8184 ≤ i → i < v 2+9720 → a i = m i)
    (machine : ∀ i, v 10 ≤ i → i < v 10+8 → a i = m i)
    (room : storage+storageBytes dir ≤ 2^64)
    (apart : workspace+4046 ≤ storage ∨ storage+storageBytes dir ≤ workspace+2046)
    (pointer : readLE (firstRAM v a workspace count storage p n) 8 (v 10) = workspace) :
    PushRows domain v (firstRAM v a workspace count storage p n) workspace
      (readLE m 8 (v 2+9744)) storage dir (initialBanks dir.banks) := by
  have old : readLE m 8 (v 10) = workspace := by
    refine Eq.trans ?_ pointer
    exact read_same _ _ fun i lo hi =>
      ((firstRAM.machine entry space small lo (by omega)).trans (machine i lo hi)).symm
  apply (data.pushRows entry parsed old room apart).keep
  have := space.headerSize
  have := space.safe.1
  intro i lo hi
  rw [firstRAM, execRAM.keep (by omega) (by omega),
      storageRAM.keep (by omega) (by omega) (by omega), preserved i lo hi]

theorem firstRAM.residentPushRows (data : BankStorage v m dir.banks dir.bankBytes)
    (entry : DequeCaller domain v caller pc) (space : ArenaSpace domain v workspace slots width)
    (parsed : ReleaseDirectory.parse program = some (dir,cost)) (small : count ≤ 255)
    (plan : backing dir slots width = .resident)
    (pointer : readLE (firstRAM v (clearLengths m workspace) workspace count
      (residentBase workspace width) p n) 8 (v 10) = workspace) :
    PushRows domain v (firstRAM v (clearLengths m workspace) workspace count
      (residentBase workspace width) p n) workspace (readLE m 8 (v 2+9744))
      (residentBase workspace width) dir (initialBanks dir.banks) := by
  refine firstRAM.pushRows data entry space parsed small
    (fun i lo hi => clearLengths.stack space i (by omega) (by omega))
    (fun i lo hi => clearLengths.machine space i lo (by omega)) ?_ ?_ pointer
  · have room := space.room
    unfold workspaceSize at room
    unfold residentBase
    unfold backing at plan
    split at plan
    · cases plan
    split at plan <;> first | omega | cases plan
  exact .inl (by unfold residentBase; omega)

theorem firstRAM.allocatedPushRows {origin addr len : Nat} {contents : RAM} {zero : Bool}
    (data : BankStorage v m dir.banks dir.bankBytes)
    (entry : DequeCaller domain v caller pc) (space : ArenaSpace domain v workspace slots width)
    (parsed : ReleaseDirectory.parse program = some (dir,cost)) (small : count ≤ 255)
    (fresh : FreshSources domain v storage dir origin program.length addr len workspace slots width)
    (pointer : readLE (firstRAM v
      (allocationRAM (clearLengths m workspace) zero storage (storageBytes dir) contents)
      workspace count storage p n) 8 (v 10) = workspace) :
    PushRows domain v (firstRAM v
      (allocationRAM (clearLengths m workspace) zero storage (storageBytes dir) contents)
      workspace count storage p n) workspace (readLE m 8 (v 2+9744))
      storage dir (initialBanks dir.banks) := by
  have outside := fresh.fresh.1.program.1
  have := outside.1
  have := outside.2
  refine firstRAM.pushRows data entry space parsed small ?_ ?_ fresh.room ?_ pointer
  · intro i lo hi
    exact (allocationRAM.outside (by omega)).trans (clearLengths.stack space i (by omega) (by omega))
  · intro i lo hi
    exact (allocationRAM.outside (by omega)).trans (clearLengths.machine space i lo (by omega))
  have apart := fresh.fresh.2
  unfold AwayFromWorkspace workspaceSize at apart
  omega

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight
