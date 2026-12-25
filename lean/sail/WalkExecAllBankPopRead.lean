import ExecBankPopRead
import WalkExecAllBankState
import WalkExecAllBankBranches
import WalkExecAllPairRetained

/-! POP and POPFRONT remove opposite ends of the same live row.
    Retain a source pointer into the pre-pop cells for the later
    register write, even though that slot ceases to be live. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open ReleaseBatch ReleaseControl Verifier CSource.Charge BankOp.Pop

variable {e : Main} {m a : RAM} {k : Scope} {b : UInt8} {bank : ReleaseMachine.Bank}
  {lengths storage slots id op pos pc cursor first start fuel : Nat} {work : Work} {calls : UInt32}
  {v u : Registers} {site : BatchId.Site} {sites : BaseSites}
  {policy take reader writer cell : Nat} {st : State} {rest : Bytes} {s : Cpu}
  {shape : ReleaseDirectory.Bank} {xs : Bytes}

def BankSemantics.removed (op : Nat) (values : List Bytes) :=
  if op = 4 then values.drop 1 else values.dropLast

theorem BankSemantics.popValue
    (item : bank.values[logical op bank.values.length]? = some xs) :
    pop st b id bank (op = 4) =
      pricedWrite (updated st id bank (removed op bank.values)) b xs (VM.units xs.length) := by
  obtain ⟨inside, rfl⟩ := List.getElem?_eq_some_iff.mp item
  have ne : bank.values ≠ [] := List.ne_nil_of_length_pos (by omega)
  by_cases front : op = 4 <;>
    simp [pop, BankStorage.pop, logical, removed, front, List.head?_eq_some_head ne,
      List.head_eq_getElem, List.getLast?_eq_some_getLast ne, List.getLast_eq_getElem]

private theorem edited
    (ready : WriteState e lengths storage k pos rest st m work calls cursor)
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (found : st.banks[id]? = some bank)
    (row : SourceOp.Row e.domain m (poolBase e.v+24 * id) storage shape first bank.values.length)
    (head : readLE a 4 (poolBase e.v+24 * id+8) = newHead op first shape.capacity)
    (count : readLE a 4 (poolBase e.v+24 * id+12) = bank.values.length-1)
    (touch : BankTouch e.v id a m) :
    WriteState e lengths storage k pos rest
      (BankSemantics.updated st id bank (BankSemantics.removed op bank.values)) a work calls cursor := by
  have small := Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp found).choose ready.cells.rows.limit
  obtain ⟨d, next, data, decl⟩ := ready.cells.rows.row id bank found
  rw [row.start.symm.trans data.row.start, row.capacity.symm.trans data.row.capacity] at head
  unfold BankSemantics.removed
  unfold newHead at head
  by_cases front : op = 4
  · rw [if_pos front] at head ⊢
    exact ready.bankEdit handler found decl data (BankIndices.popFront data.row.cursor data.row.live)
      head (by rw [List.length_drop]; exact count) (BankMemory.pop handler small touch)
  rw [if_neg front] at head ⊢
  exact ready.bankEdit handler found decl data (BankIndices.popBack data.row.cursor data.row.live)
    head (by rw [List.length_dropLast]; exact count) (BankMemory.pop handler small touch)

/-- Commit the linked head and count stores and keep the value span
    alive across the resulting change in the abstract bank. -/
theorem WriteState.bankPopRead
    (ready : WriteState e lengths storage k pos rest st m work calls cursor)
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (code : BankOp.Pop.Code (loadLinked e.text 0) start)
    (caller : SliceCaller e v pc b m)
    (found : st.banks[id]? = some bank)
    (mode : op = 3 ∨ op = 4)
    (args : RowArgs e.domain v u pc m op (poolBase e.v) (poolBase e.v+24 * id) bank.values.length)
    (hit : Link.AtPC e.text e.domain s fuel (start+84) u m)
    (item : bank.values[logical op bank.values.length]? = some xs) :
    ∃ n w z p,
      WriteState e lengths storage k pos rest
        (BankSemantics.updated st id bank (BankSemantics.removed op bank.values)) z work calls cursor ∧
      SliceCaller e v pc b z ∧ SourcePointer e m lengths storage st xs p ∧
      SourceOp.Borrow e.domain z p xs ∧ SourceOp.MeterClear (v 10) p xs.length ∧
      BankOp.Pop.Ready e.domain v w pc z p xs.length ∧ Link.AtPC e.text e.domain s n (start+216) w z := by
  have := caller.sp
  have := args.stack.top
  let probe := put v 12 (BankOp.base v+16)
  have scratch : e.v 2-writerDepth ≤ probe 12 ∧ probe 12+16 ≤ e.v 2 := by
    change e.v 2-writerDepth ≤ BankOp.base v+16 ∧ BankOp.base v+16+16 ≤ e.v 2
    omega
  have same := RangeWrites.refl e.v m
  have memory := ready.cells.banks same.store same (t := probe) caller.machine scratch
  obtain ⟨d, j, data⟩ := memory.cells id bank found
  have stored := data.values _ _ item
  obtain ⟨borrow, _, clear⟩ := stored.span
  let p := SourceOp.payloadPtr d lengths (SourceOp.slotPtr storage d
    (Deque.index j (logical op bank.values.length) d.capacity))
  have pointer : SourcePointer e m lengths storage st xs p :=
    ⟨MoveBanks.away (t := probe) ready.cells.banks caller.machine scratch found data item,
      .inr ⟨id, bank, _, d, j, found, item, data.data, rfl⟩⟩
  have outside := pointer.outsideFrame ready.cells handler.ctrl.entry handler.space handler.rom
  obtain ⟨n, w, z, state, edit, head, count, done⟩ :=
    code.remove handler.move.image hit args memory data mode (by unfold poolBase; omega) item
  have small := Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp found).choose ready.cells.rows.limit
  have touch : BankTouch e.v id z m := fun i lo hi => edit i (by omega) hi
  have held : WalkSpills e.v z m :=
    fun i area => edit i (by omega) (by unfold poolBase; omega)
  refine ⟨n, w, z, p, edited ready handler found data.data head count touch,
    caller.keep held, pointer, ?_, clear, state, done⟩
  apply SourceOp.Borrow.keep borrow
  intro i lo hi
  exact edit i (by omega) (by unfold poolBase; omega)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
