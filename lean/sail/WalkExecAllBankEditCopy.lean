import WalkExecAllBankState
import WalkExecAllBankSource
import WalkExecAllPushEntry
import WalkExecAllPushGeometry
import ExecBankEdit

/-! deque_store borrows a resident register. The stack save and
  optional length update both miss it, even for the implicit bank
  with an out-of-line length table. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open ReleaseBatch ReleaseControl Verifier CSource.Charge

variable {e : Main} {m a z : RAM} {lengths storage slots id first next i j p : Nat}
  {b c : ReleaseDirectory.Bank} {bank : ReleaseMachine.Bank} {banks : List ReleaseMachine.Bank}
  {change : Option (Nat × Bytes)} {values : List Bytes} {st : State} {xs : Bytes}
  {site : BatchId.Site} {sites : BaseSites} {policy take reader writer cell : Nat}
variable {k : Scope} {pos cursor pc fuel start entry store ret fwd age reg : Nat}
  {s back : Cpu} {v u w : Registers} {rest : Bytes} {work : Work} {calls : UInt32}
  {op : UInt8} {effects : ReleaseControl.Effects State} {defs : List Routine}

def CellRegion (e : Main) (p : Nat) (xs : Bytes) :=
  e.workspace+4080 ≤ p ∧ p+xs.length ≤ e.workspace+4080+15*e.width

theorem Cells.editBorrow
    (cells : Cells e lengths storage st m)
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (dst : op.toNat%16 < 15) :
    let r : Register := ⟨op.toNat%16,dst⟩
    let p := CellWrite.residentPtr e.workspace e.width r.val
    SourceOp.Borrow e.domain m p (st.registers r) ∧ CellRegion e p (st.registers r) := by
  intro r p
  obtain ⟨_,_,fits,value⟩ := cells.bankSource handler r
  have := CellWrite.residentBound (width := e.width) r.isLt
  exact ⟨value,by unfold p CellWrite.residentPtr; omega,by unfold p CellWrite.residentPtr; omega⟩

structure StorePreserved (e : Main) (v : Registers) (id : Nat) (a z m : RAM) : Prop where
  frame : ∀ j, BankOp.base v+40 ≤ j → j < v 2 → a j = z j
  caller : WalkSpills e.v a m
  row : ∀ j, poolBase e.v+24 * id ≤ j → j < poolBase e.v+24 * id+24 → a j = z j

private theorem storePreserved
    (sp : v 2+80 = e.v 2) (small : id < 64)
    (changed : ∀ j, j < poolBase e.v+24 * id+8 ∨ poolBase e.v+24 * id+12 ≤ j → z j = m j)
    (same : ∀ j, BankOp.base v ≤ j → j < e.v 2+22576 → a j = z j) :
    StorePreserved e v id a z m := by
  refine ⟨fun j lo hi => same j (by omega) (by omega), ?_, ?_⟩
  · intro j live
    unfold BankOp.base poolBase at *
    exact (same j (by omega) (by omega)).trans (changed j (by omega))
  intro j lo hi
  unfold BankOp.base poolBase at *
  exact same j (by omega) (by omega)

private theorem BankTouch.saved
    (sp : u 2+176 = e.v 2) (room : 16 ≤ u 2)
    (changed : ∀ j, j < poolBase e.v+24 * id+8 ∨ poolBase e.v+24 * id+12 ≤ j → z j = m j) :
    BankTouch e.v id (PushOp.saved u z) m := by
  intro j away row
  exact (PushOp.saved.keep room (by unfold PushOp.base; omega)).trans (changed j (by omega))

private theorem Cells.editPool
    (cells : Cells e lengths storage st m)
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (changed : ∀ j, j < poolBase e.v+24 * id+8 ∨ poolBase e.v+24 * id+12 ≤ j → z j = m j) :
    PushOp.Pool e.domain z (poolBase e.v) st.banks.length ∧
    readLE z 8 (poolBase e.v+1560) = lengths ∧ readLE z 8 (poolBase e.v+1584) = storage := by
  obtain ⟨memory,table,base⟩ := cells.pushPool handler.space (RangeWrites.refl e.v m)
  exact ⟨⟨memory.room,memory.mapped,
    (read_same _ _ (fun j lo hi => changed j (by omega))).trans memory.count,memory.bound⟩,
    (read_same _ _ (fun j lo hi => changed j (by omega))).trans table,
    (read_same _ _ (fun j lo hi => changed j (by omega))).trans base⟩

private theorem editStack
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (caller : SliceCaller e v pc op m)
    (call : BankOp.EditCall e.text e.domain s v u pc store ret z (poolBase e.v)
      (poolBase e.v+24 * id) fwd p xs.length) :
    u 2+176 = e.v 2 ∧ PushOp.Stack e.domain u ret := by
  have := caller.sp
  have := call.stack.top
  have := call.sp
  have := handler.ctrl.entry.low
  refine ⟨by omega,call.fits,call.link,by omega,?_⟩
  intro j lo hi
  unfold PushOp.base at lo hi
  exact handler.ctrl.entry.stack j (by omega) (by omega)

private theorem editTarget
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (small : id < 64) (sp : u 2+176 = e.v 2)
    (stack : PushOp.Stack e.domain u ret)
    (safe : PushProtected e lengths i (SourceOp.slotPtr storage b i) xs.length b)
    (region : CellRegion e p xs) (source : SourceOp.Borrow e.domain m p xs)
    (changed : ∀ j, j < poolBase e.v+24 * id+8 ∨ poolBase e.v+24 * id+12 ≤ j → z j = m j)
    (header : PushOp.fixedWidth lengths b ≠ 1 →
      PushOp.header lengths i (SourceOp.slotPtr storage b i)+2 < 2^64)
    (room : SourceOp.payloadPtr b lengths (SourceOp.slotPtr storage b i)+xs.length ≤ 2^64)
    (mapped : Mapped e.domain xs.length (SourceOp.payloadPtr b lengths (SourceOp.slotPtr storage b i))) :
    PushOp.Target e.domain u (poolBase e.v+24 * id) lengths i (SourceOp.slotPtr storage b i) xs.length b ∧
    SourceOp.Borrow e.domain
      (PushOp.lengthRAM (PushOp.saved u z) b lengths i (SourceOp.slotPtr storage b i) xs.length) p xs := by
  have target := safe.target (u := u) (by omega) header room mapped
  refine ⟨⟨header,room,mapped,target.stack,?_⟩,?_⟩
  · intro j lo hi
    unfold poolBase at lo hi
    exact safe.stack j (by omega) (by omega)
  have before := (BankTouch.saved sp stack.room changed).control handler small
  apply source.keep
  intro j lo hi
  unfold CellRegion at region
  exact (PushOp.lengthRAM.keep (safe.regs j (.inr (.inr (by omega)))).1).trans
    (before.regs j (.inr (.inr (by omega))))

theorem Cells.copyBank
    (cells : Cells e lengths storage st m)
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (apart : WorkspaceSeparation e.workspace slots e.width (e.caller 11) e.program.length
      e.addr e.bytes.length)
    (code : BankStore.Code (loadLinked e.text 0) store) (caller : SliceCaller e v pc op m)
    (found : st.banks[id]? = some bank) (decl : (residentBanks e.dir.banks)[id]? = some b)
    (row : PushOp.Bank e.domain m (poolBase e.v+24 * id) lengths storage bank b first)
    (data : PushOp.Bank e.domain z (poolBase e.v+24 * id) lengths storage bank b next)
    (changed : ∀ j, j < poolBase e.v+24 * id+8 ∨ poolBase e.v+24 * id+12 ≤ j → z j = m j)
    (region : CellRegion e p xs) (source : SourceOp.Borrow e.domain m p xs)
    (call : BankOp.EditCall e.text e.domain s v u pc store ret z (poolBase e.v)
      (poolBase e.v+24 * id) fwd p xs.length) (valid : fwd < b.capacity)
    (commit : RAM → RAM) (touch : ∀ r, BankTouch e.v id (commit r) r) :
    if bank.shape.accepts xs then
      let i := Deque.index next fwd b.capacity
      ∃ a, StorePreserved e v id a z m ∧
        BankMemory e id lengths storage b (some (i,xs)) (commit a) m ∧
        Link.ThroughMemory e.text e.domain (fun back =>
          Batch.CallResult e.text e.domain back u ret a true) s
    else
      ∃ a, StorePreserved e v id a z m ∧ BankTouch e.v id a m ∧
        Batch.CallResult e.text e.domain s u ret a false := by
  have small := Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp found).choose cells.rows.limit
  obtain ⟨sp,stack⟩ := editStack handler caller call
  obtain ⟨memory,table,base⟩ := cells.editPool handler changed
  let i := Deque.index next fwd b.capacity
  have inside : i < b.capacity := SourceOp.wrapped.small data.row.cursor valid
  have writable := fun (ok : PushOp.Accepts lengths b xs.length) =>
    bankGeometry (e := e) (xs := xs) cells.rows decl row cells.backing handler.arena apart
      handler.gap inside ok.1
  have prep := fun ok => editTarget handler small sp stack (writable ok).1 region source changed
    (writable ok).2.1 (writable ok).2.2.1 (writable ok).2.2.2
  obtain ⟨_,hit⟩ := call.hit
  have result := code.run (xs := xs) handler.move.image hit stack call.args memory table base data
    (by unfold poolBase; omega) (by unfold poolBase; omega) valid prep
  have before := BankTouch.saved sp stack.room changed
  have saveEq : ∀ j, BankOp.base v ≤ j → PushOp.saved u z j = z j :=
    fun j lo => PushOp.saved.keep stack.room (.inr (call.sp ▸ lo))
  simp only [row.accepts]
  split
  · rename_i ok
    rw [if_pos ok] at result
    let a := BankStore.written u z lengths storage i p xs.length b
    have safe := (writable ok).1
    refine ⟨a,storePreserved caller.sp small changed ?_,
      BankMemory.store handler cells found decl row inside ok safe before (prep ok).2 (touch a),
      result.memory⟩
    intro j lo hi
    have := call.sp
    exact (PushOp.copied.keep (safe.stack j (by omega) hi)).trans (saveEq j lo)
  rename_i bad
  rw [if_neg bad] at result
  exact ⟨_,storePreserved caller.sp small changed (fun j lo _ => saveEq j lo),before,result⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
