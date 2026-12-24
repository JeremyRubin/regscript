import WalkExecAllPushProtected
import WalkExecBankBacking
import WalkExecPushRows

/-! Locate a permitted push in the selected arena. Only the implicit
  bank has out-of-line lengths, in the 2,000 bytes just after the
  register lengths. Both locations are outside the caller's live data. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl

open Verifier PushOp SourceOp

variable {e : Main} {a : RAM} {lengths storage first slots : Nat}
  {bank : ReleaseMachine.Bank} {banks : List ReleaseMachine.Bank}
  {b : ReleaseDirectory.Bank} {xs : Bytes}

theorem pushGeometry
    (rows : PushRows e.domain e.v a e.workspace lengths storage e.dir banks)
    (decl : (residentBanks e.dir.banks)[0]? = some b)
    (data : PushOp.Bank e.domain a (poolBase e.v) lengths storage bank b first)
    (backing : BankBacking e.domain e.v e.owner e.dir (e.caller 11) e.program.length
      e.addr e.bytes.length e.workspace e.width storage)
    (arena : ArenaSpace e.domain e.v e.workspace slots e.width)
    (apart : WorkspaceSeparation e.workspace slots e.width (e.caller 11) e.program.length
      e.addr e.bytes.length)
    (gap : e.workspace+workspaceSize slots e.width ≤ e.v 2-execStackDepth ∨ e.v 2+22576 ≤ e.workspace)
    (permitted : Permitted bank xs) :
    let i := Deque.index first bank.values.length b.capacity
    let dest := slotPtr storage b i
    PushProtected e lengths i dest xs.length b ∧
      (PushOp.fixedWidth lengths b ≠ 1 → header lengths i dest+2 < 2^64) ∧
      payloadPtr b lengths dest+xs.length ≤ 2^64 ∧
      Mapped e.domain xs.length (payloadPtr b lengths dest) := by
  intro i dest
  have free := permitted.1
  rw [data.capacity] at free
  have valid : i < b.capacity := wrapped.small data.row.cursor free
  have size := (data.accepts.mp permitted.2).1
  have bound := backing.bound
  have start : storage ≤ dest := by unfold dest slotPtr; omega
  have limit : dest+b.stride ≤ storage+storageBytes e.dir := by
    have := (rows.placement decl).extent
    have mul := Nat.mul_le_mul_right b.stride valid
    rw [Nat.succ_mul] at mul
    unfold dest slotPtr
    omega
  have payload : storage ≤ payloadPtr b lengths dest := by
    unfold payloadPtr
    split <;> omega
  have endPayload : payloadPtr b lengths dest+xs.length ≤ storage+storageBytes e.dir :=
    Nat.le_trans (data.slotBound size) limit
  have location (write : PushOp.fixedWidth lengths b ≠ 1) :
      (storage ≤ header lengths i dest ∧ header lengths i dest+2 ≤ storage+storageBytes e.dir) ∨
      (e.workspace+2046 ≤ header lengths i dest ∧ header lengths i dest+2 ≤ e.workspace+4046) := by
    by_cases side : lengths = 0
    · have variableWidth : b.stride ≠ b.width := by
        intro same
        exact write (if_pos ⟨side, same⟩)
      have stride := data.stride
      rw [if_pos ⟨side, variableWidth⟩] at stride
      rw [header, if_pos side]
      omega
    obtain ⟨empty, table⟩ := rows.side side
    rw [empty] at decl
    have cap : b.capacity = 1000 := by
      simp only [residentBanks, List.isEmpty_nil, if_true, List.getElem?_cons_zero,
        Option.some.injEq] at decl
      subst b
      rfl
    rw [header, if_neg side]
    omega
  have outside (k : Nat) (out : k < storage ∨ storage+storageBytes e.dir ≤ k)
      (side : k < e.workspace+2046 ∨ e.workspace+4046 ≤ k) :
      PushOp.Outside b lengths i dest xs.length k := by
    refine ⟨?_, by omega⟩
    by_cases fixed : PushOp.fixedWidth lengths b = 1
    · exact .inl fixed
    have := location fixed
    omega
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, by omega, ?_⟩
  · have := backing.stack
    unfold workspaceSize at gap
    exact fun k lo hi => outside k (by omega) (by omega)
  · have := backing.machine
    have machine := arena.safe.2
    unfold workspaceSize at machine
    exact fun k lo hi => outside k (by omega) (by omega)
  · have := backing.wire
    have wire := apart.wire
    unfold AwayFromWorkspace workspaceSize at wire
    exact fun k lo hi => outside k (by omega) (by omega)
  · have := backing.rom
    have rom := apart.rom
    unfold AwayFromWorkspace workspaceSize at rom
    exact fun k lo hi => outside k (by omega) (by omega)
  · have := backing.workspace
    exact fun k span => outside k (by omega) (by omega)
  · intro m z same k live away
    have := live.tables
    rw [← backing.address] at away
    exact same k (outside k away (by omega))
  · intro write
    have := location write
    have := arena.fits
    omega
  exact fun k lo hi => backing.mapped k (by omega) (by omega)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
