import ExecBankPopEdit
import SourceBankMemory

/-! The physical slot is selected before either cursor field changes.
    Its address and length are carried to the value charge. -/
namespace RegScript.RV64.SailProof.BankOp.Pop

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {domain : Nat → Prop} {v w probe : Registers} {s : Cpu} {m : RAM}
  {text : List Nat} {pc start fuel op arena lengths first pool id : Nat}
  {b : ReleaseDirectory.Bank} {bank : ReleaseMachine.Bank} {banks : List ReleaseMachine.Bank}
  {xs : Bytes}

theorem Code.remove (code : Code (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+104) w m)
    (args : RowArgs domain v w pc m op pool (pool+24 * id) bank.values.length)
    (memory : SourceOp.Banks domain m probe pool lengths arena banks)
    (data : SourceOp.Cells domain m (probe 10) (probe 12) (pool+24 * id) arena lengths bank b first)
    (mode : op = 3 ∨ op = 4) (above : v 2 ≤ pool)
    (item : bank.values[logical op bank.values.length]? = some xs) :
    let j := Deque.index first (logical op bank.values.length) b.capacity
    let p := SourceOp.payloadPtr b lengths (SourceOp.slotPtr arena b j)
    ∃ fuel w a, Ready domain v w pc a p xs.length ∧ Edited v (pool+24 * id) a m ∧
      readLE a 4 (pool+24 * id+8) = newHead op first b.capacity ∧
      readLE a 4 (pool+24 * id+12) = bank.values.length-1 ∧
      Link.AtPC text domain s fuel (start+278) w a := by
  have row := data.data
  have inside := (List.getElem?_eq_some_iff.mp item).choose
  obtain ⟨_, c, flag, table, base, offset, stride, h⟩ :=
    code.loadFields image hit args row (by omega) memory.room memory.mapped memory.table memory.base
  obtain ⟨_, c, table, base, stride, index, h⟩ :=
    code.choose image h c row mode flag table base offset stride
  obtain ⟨_, c, table, index, stride, ptr, h⟩ :=
    code.slot image h c row table base stride index inside
  have valid := SourceOp.wrapped.small row.cursor (Nat.lt_of_lt_of_le inside row.live)
  have stored := data.values _ _ item
  have span := code.span image h c row table index stride ptr valid stored
  exact code.commit image span row (by omega) (by have := stored.span.1.room; omega)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BankOp.Pop
