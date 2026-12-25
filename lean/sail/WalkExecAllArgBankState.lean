import WalkExecArgStep
import WalkExecAllCells
import WalkExecAllPushArea

/-! Additional invariants for calls with bank arguments. The register
  view permits a RESTORE shadow. A successful argument changes no
  bank payload, but it can advance one workspace cursor. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch Verifier BatchId CSource.Charge

variable {e : Main} {m a z : RAM} {w t u : Registers} {s : Cpu}
  {lengths storage slots p len pc fuel remaining selector n src index first j : Nat}
  {id arity b : UInt8} {work : Work} {calls : UInt32} {st next : State}
  {bs tail rest xs : Bytes} {bank : ReleaseMachine.Bank} {shape : ReleaseDirectory.Bank}
  {l : Site} {reader take writePC cell helper cursor : Nat}

structure ArgBanks (e : Main) (lengths storage : Nat) (st : State) (m : RAM) : Prop where
  banks : MoveBanks e.domain e.v m e.workspace e.width lengths storage st.banks
  rows : PushRows e.domain e.v m e.workspace lengths storage e.dir st.banks
  backing : BankBacking e.domain e.v e.owner e.dir (e.caller 11) e.program.length e.addr
    e.bytes.length e.workspace e.width storage
  fits : ∀ bank ∈ st.banks, ∀ xs ∈ bank.values, xs.length ≤ bank.shape.width
  cursors : CursorRows e.v m e.workspace e.dir.cursorBanks st.ages

structure ArgBankState (e : Main) (lengths storage : Nat) (w : Registers) (m : RAM)
    (p len : Nat) (id arity : UInt8) (work : Work) (calls : UInt32)
    (bs : Bytes) (st : State) : Prop
    extends ArgState e.domain e.v w m e.workspace e.width p len id arity work calls bs st,
      ArgBanks e lengths storage st m

theorem Cells.argBanks (cells : Cells e lengths storage st m) : ArgBanks e lengths storage st m :=
  ⟨cells.banks,cells.rows,cells.backing,cells.fits,cells.cursors⟩

theorem ArgBanks.bound (banks : ArgBanks e lengths storage st m)
    (found : st.banks[index]? = some bank) (item : bank.values[j]? = some xs) :
    xs.length ≤ 520 :=
  banks.rows.bounded banks.fits _ (List.mem_of_getElem? found) xs (List.mem_of_getElem? item)

theorem ArgBanks.lookup (banks : ArgBanks e lengths storage st m)
    (binding : e.dir.cursorBanks[j]? = some b) :
    ∃ bank, st.banks[b.toNat]? = some bank := by
  have member := List.mem_of_getElem? binding
  unfold ReleaseDirectory.Directory.cursorBanks at member
  obtain ⟨⟨decl,i⟩,inside,elements⟩ := List.mem_flatMap.mp member
  have valid := (List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp inside)).choose
  have eq : b = i.toUInt8 := (List.mem_replicate.mp elements).2
  have count := banks.rows.count
  have limit := banks.rows.limit
  have ordinary : e.dir.banks.length ≤ (residentBanks e.dir.banks).length := by
    cases e.dir.banks <;> simp [residentBanks]
  rw [eq,UInt8.toNat_ofNat_of_lt' (show i < 256 by omega)]
  exact ⟨_,List.getElem?_eq_getElem (by omega)⟩

theorem ArgBanks.memory (banks : ArgBanks e lengths storage st m)
    (visit : Writer e.v w) (entry : DequeCaller e.domain e.v e.caller e.pc) :
    SourceOp.Banks e.domain m (put w 12 (Batch.base w+48)) (poolBase e.v)
      lengths storage st.banks := by
  have := visit.low
  have := visit.stack
  have := entry.low
  refine banks.banks (RangeWrites.refl e.v m).store (RangeWrites.refl e.v m) visit.machine ?_
  change e.v 2-writerDepth ≤ Batch.base w+48 ∧ Batch.base w+48+16 ≤ e.v 2
  unfold Batch.base
  omega

theorem ArgBanks.span (banks : ArgBanks e lengths storage st m)
    (found : st.banks[index]? = some bank) (item : bank.values[j]? = some xs)
    (data : PushOp.Bank e.domain m (poolBase e.v+24 * index) lengths storage bank shape first)
    (decl : (residentBanks e.dir.banks)[index]? = some shape) :
    let i := Deque.index first j shape.capacity
    let ptr := SourceOp.payloadPtr shape lengths (SourceOp.slotPtr storage shape i)
    OutsideWrite e.v ptr xs.length := by
  intro i ptr
  have valid : i < shape.capacity := SourceOp.wrapped.small data.row.cursor
    (Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp item).choose data.row.live)
  obtain ⟨lo,hi⟩ := (banks.rows.placement decl).slot (storage := storage) valid
  have size := banks.fits bank (List.mem_of_getElem? found) xs (List.mem_of_getElem? item)
  rw [data.shape] at size
  have endPtr : ptr+xs.length ≤ SourceOp.slotPtr storage shape i+shape.stride := data.slotBound size
  have := banks.backing.stack
  have start : SourceOp.slotPtr storage shape i ≤ ptr := by
    unfold ptr SourceOp.payloadPtr; split <;> omega
  unfold OutsideWrite
  omega

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
