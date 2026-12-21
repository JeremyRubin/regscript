import RegScript.CSource.Physical.Source
import RegScript.CSource.Memory.OperandSize
import RegScript.CSource.Policy.Inline

namespace RegScript.CSource.Physical
open VM ReleaseWords ResidentRegisters

variable {ctx : Invocation}

/-- A bank selector has already paid for deque_read. P_MOVE then
charges for the same captured length before forwarding the pointer. -/
def move (ord : Option Nat) (dst : Nat) :
    Action ctx (do
      let v ← ReleaseWords.operand (ReleaseMachine.effects ord)
      ReleaseMachine.debit (units v.length)
      ReleaseMachine.write dst v) where
  run m := match h : (operandInput ord).run m with
    | none => none
    | some (x,t) => do
      let balance ← t.balance.pay (PolicyInline.move.ticks .word64 x.length)
      Machine.forward {t with balance} dst x ((operandInput ord).live m x t h)
  correct m := by
    change _ = ((ReleaseWords.operand (ReleaseMachine.effects ord) (view m)).bind fun pair =>
      (ReleaseMachine.debit (units pair.1.length) pair.2).bind fun paid =>
        ReleaseMachine.write dst pair.1 paid.2)
    rw [← (operandInput ord).correct m]
    dsimp only
    split
    · rename_i miss
      rw [miss]; rfl
    · rename_i x t got
      conv => rhs; rw [got]
      have size : (t.value x).length = x.length := ValueInput.bytes_length _ _
      have room : (t.value x).length ≤ 520 := by
        apply operand_size (ord := ord) (m := m) (t := t)
        simp only [operand,Source.load,got,Option.map_some]
      rw [size] at room
      have fee := (debit (ctx := ctx) (units x.length)).correct t
      simp only [debit] at fee
      simp only [bind,Option.map_some,Option.bind_some]
      change _ = ((ReleaseMachine.debit (units (t.value x).length) (view t)).bind
        fun paid => ReleaseMachine.write dst (t.value x) paid.2)
      rw [size,← fee,PolicyInline.move_fee .word64 room]
      cases pay : t.balance.pay (units x.length) with
      | none => rfl
      | some balance =>
        let next := {t with balance}
        have ok : next.live x := (operandInput ord).live m x t got
        change (next.forward dst x ok).map _ = _
        rw [Machine.forward_eq]
        exact (write dst (next.value x)).correct next

end RegScript.CSource.Physical
