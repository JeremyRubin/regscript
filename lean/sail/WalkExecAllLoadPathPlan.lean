import WalkExecAllLoadPathEntry
import WalkExecAllTransactionData
import WalkExecAllServiceInitial
import WalkExecAllJoin
import WalkExecAllBankState
import ExecExtensionLoadPath

/-! A successful LOADPATH callback can supply only an authenticated
  path. Its bytes are outside the bank arena, and the declaration alone
  proves room for every possible depth. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

open ReleaseBatch ReleaseControl Verifier CSource.Charge

set_option maxRecDepth 32768
set_option maxHeartbeats 1200000

variable {e : Main} {lengths storage slots start policy take reader writer cell ext word : Nat}
  {site : BatchId.Site} {sites : BaseSites} {defs : List Routine}
  {ctx : Extensions.TxGet.Context} {host : ReleaseMachine.Host}
  {k : Scope} {pos cursor fuel : Nat} {b : UInt8} {args rest : Bytes} {work : Work}
  {calls : UInt32} {w t u : Registers} {a m z : RAM} {s : Cpu} {st : State}

open ExtensionOp.LoadPath

variable {id : UInt8} {index : Nat} {d : ReleaseDirectory.Bank} {svc : Link.Services}

def PathRow (e : Main) (st : State) (m : RAM) (id : UInt8) (lengths storage : Nat)
    (d : ReleaseDirectory.Bank) :=
  ∃ bank first, st.banks[id.toNat]? = some bank ∧
    PushOp.Bank e.domain m (poolBase e.v+24 * id.toNat) lengths storage bank d first ∧
    (residentBanks e.dir.banks)[id.toNat]? = some d

theorem PathRow.fixed (row : PathRow e st m id lengths storage d)
    (cells : Cells e lengths storage st m) (width : d.width = 32) : lengths = 0 := by
  by_cases live : lengths ≠ 0
  · obtain ⟨_, _, _, _, decl⟩ := row
    rw [(cells.rows.side live).1] at decl
    cases eq : id.toNat <;> rw [eq] at decl
    · cases decl; contradiction
    contradiction
  omega

theorem PathRow.room (row : PathRow e st m id lengths storage d)
    (cells : Cells e lengths storage st m) (valid : shape d) :
    d.offset+4096 ≤ storageBytes e.dir := by
  obtain ⟨_, _, _, _, decl⟩ := row
  have limit := (cells.rows.placement decl).extent
  rw [valid.2.1, Nat.mul_comm d.capacity] at limit
  have := valid.2.2
  omega

theorem ExtensionEntry.pathPlan (h : ExtensionEntry e lengths storage k pos rest b st s a m work
      calls cursor start w t u)
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (installed : InstalledServices e svc) (data : TransactionData e svc) (id : UInt8) :
    ∃ d, (id.toNat < st.banks.length → PathRow e st m id lengths storage d) ∧
      ∀ index, ∃ ptr table, Plan e.text e.domain svc.transaction t m work id index table (poolBase e.v)
        st.banks.length storage ptr d := by
  have cells := h.ready.cells
  have chosen : ∃ d, id.toNat < st.banks.length → PathRow e st m id lengths storage d := by
    by_cases inside : id.toNat < st.banks.length
    · obtain ⟨d, first, row, decl⟩ := cells.rows.row id.toNat _ (List.getElem?_eq_getElem inside)
      exact ⟨d, fun _ => ⟨_, first, List.getElem?_eq_getElem inside, row, decl⟩⟩
    exact ⟨⟨0,0,0,0,0⟩, fun bad => (inside bad).elim⟩
  obtain ⟨d, row⟩ := chosen
  refine ⟨d, row, ?_⟩
  intro index
  have entry := handler.ctrl.entry
  have := entry.top
  have := entry.machine
  have := entry.high
  have := h.caller.inner.top.trans h.caller.args.sp
  have := h.frame.stack.top
  have := h.machine
  have := handler.space.room
  have table := installed.table.current h.ready.kept
  have pointer : readLE m 8 (e.v 10+8) = readLE e.initial 8 (e.v 10+8) :=
    read_same _ _ (fun i lo hi => h.ready.metadata.pointer i (.inl ⟨lo,hi⟩))
  obtain ⟨host, separate⟩ := table.transactionView pointer h.machine
  obtain ⟨ptr, span, safe⟩ := data.storage h.ready.kept 256 index h.machine
    (lo := ExtensionOp.base t+1240) (hi := ExtensionOp.base t+1256) (by omega) (by omega)
  obtain ⟨_, _, area⟩ := cells.pushPool handler.space (RangeWrites.refl e.v m)
  have room := fun live valid => (row live).room cells valid
  have := cells.backing.stack
  have := cells.backing.machine
  refine ⟨ptr, _, handler.extensionVerifyMachine h.caller h.machine h.ready.state.budget,
    host, by omega, handler.extensionPool cells h.machine, by unfold poolBase; omega,
    by unfold poolBase; omega, ?_, area, fun _ _ => span, ?_, ?_, ?_, ?_, ?_⟩
  · intro inside
    obtain ⟨_, _, _, bank, _⟩ := row inside
    exact ⟨_, _, bank.row⟩
  · intro live valid i low high
    have := room live valid
    exact cells.backing.mapped i (by omega) (by omega)
  · intro live valid
    have := room live valid
    omega
  · intro live valid xs found
    have := room live valid
    have limit : xs.length ≤ 4096 := by
      rw [Link.Transaction.path] at found
      obtain ⟨p, _, rfl⟩ := Option.map_eq_some_iff.mp found
      exact (Extensions.TapPath.copy_bound p).2
    obtain ⟨outside, empty⟩ := safe xs found
    by_cases zero : xs = []
    · rw [empty zero,zero,List.length_nil]; omega
    have := List.length_pos_iff.mpr zero
    by_cases above : storage+d.offset+xs.length ≤ ptr
    · exact .inl above
    by_cases below : ptr+xs.length ≤ storage+d.offset
    · exact .inr below
    have disjoint := (outside (max ptr (storage+d.offset)) (by omega) (by omega)).2
    rw [← cells.backing.address] at disjoint
    omega
  · intro live valid
    have := room live valid
    unfold poolBase
    omega
  intro live valid
  have := room live valid
  omega

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
