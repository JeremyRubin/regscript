import RegScript.CSource.Physical.Source

namespace RegScript.CSource.Physical
open VM ReleaseWords ResidentRegisters

variable {ctx : Invocation}

/-- A bank selector has already paid for deque_read. P_MOVE then
charges for the same captured length before forwarding the pointer. -/
def moveSource (ord : Option Nat) (sel : UInt8) (dst : Nat) :
    Action ctx (do
      let v ← ReleaseMachine.source ord sel
      ReleaseMachine.debit (units v.length)
      ReleaseMachine.write dst v) where
  run m := match h : (select ord sel).run m with
    | none => none
    | some (x,t) => do
      let balance ← t.balance.pay (units x.length)
      Machine.forward {t with balance} dst x ((select ord sel).live m x t h)
  correct m := by
    change _ = ((ReleaseMachine.source ord sel (view m)).bind fun pair =>
      (ReleaseMachine.debit (units pair.1.length) pair.2).bind fun paid =>
        ReleaseMachine.write dst pair.1 paid.2)
    rw [← (select ord sel).correct m]
    dsimp only
    split
    · rename_i miss
      rw [miss]; rfl
    · rename_i x t got
      conv => rhs; rw [got]
      have size : (t.value x).length = x.length := ValueInput.bytes_length _ _
      have fee := (debit (ctx := ctx) (units x.length)).correct t
      simp only [debit] at fee
      simp only [bind,Option.map_some,Option.bind_some]
      change _ = ((ReleaseMachine.debit (units (t.value x).length) (view t)).bind
        fun paid => ReleaseMachine.write dst (t.value x) paid.2)
      rw [size,← fee]
      cases pay : t.balance.pay (units x.length) with
      | none => rfl
      | some balance =>
        let next := {t with balance}
        have ok : next.live x := (select ord sel).live m x t got
        change (next.forward dst x ok).map _ = _
        rw [Machine.forward_eq]
        exact (write dst (next.value x)).correct next

def move (ord : Option Nat) (dst : Nat) :
    Action ctx (do
      let v ← ReleaseWords.operand (ReleaseMachine.effects ord)
      ReleaseMachine.debit (units v.length)
      ReleaseMachine.write dst v) := by
  unfold ReleaseWords.operand
  rw [bind_assoc]
  exact bindAction codeByte fun sel => moveSource ord sel dst

end RegScript.CSource.Physical
