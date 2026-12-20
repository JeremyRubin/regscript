import RegScript.CSource.Physical.Source
import RegScript.CSource.Physical.Transfer

namespace RegScript.CSource.Physical
open VM ReleaseWords ResidentRegisters

variable {ctx : Invocation}

/-- rs_write_value keeps the original source pointer when forwarding
to either write_cell or a non-overwriting push into bank zero. -/
def Machine.forward (m : Machine ctx) (dst : Nat) (x : ValueInput) (live : m.live x) :
    Option (Unit × Machine ctx) :=
  if dst = 15 then m.pushInput 0 false x (v := m.value x) live
  else match x with
  | .buffer v => (write dst v).run m
  | .pointer src n =>
    if h : dst < 15 then
      have ready := ValueInput.pointer_valid m.valid m.fits m.bound live
      let input := m.cells.withBanks ctx.backing ctx.bankBytes m.table.arena
      let cells := input.receive providers ⟨dst,h⟩ ⟨some src,n⟩ ready.1 ready.2
      some ((),{m with cells})
    else none

/-- Even self-assignment and a source in bank zero agree on the
entire successor machine, including bytes outside the new value. -/
theorem Machine.forward_eq (m : Machine ctx) (dst : Nat) (x : ValueInput) (live : m.live x) :
    m.forward dst x live = (write dst (m.value x)).run m := by
  by_cases last : dst = 15
  · subst dst
    change m.pushInput 0 false x live = m.pushInput 0 false (.buffer (m.value x)) (v := m.value x) rfl
    have hit := m.cells.push_eq ctx.backing m.valid m.fits m.bound 0 false (x := x) (v := m.value x) live
    have same := hit.trans (m.cells.push_eq ctx.backing m.valid m.fits m.bound 0 false
      (x := .buffer (m.value x)) (v := m.value x) rfl).symm
    unfold Machine.pushInput
    congr 1
  cases x with
  | buffer v => rw [Machine.forward,if_neg last]; rfl
  | pointer src n =>
    obtain ⟨ok,short⟩ := ValueInput.pointer_valid m.valid m.fits m.bound live
    have size : (m.value (.pointer src n)).length ≤ 520 := by
      rw [Machine.value,ValueInput.bytes_length]
      exact short
    by_cases named : dst < 15
    · have eq := m.cells.receive_computed (bankBytes := ctx.bankBytes) (a := m.table.arena)
        ctx.backing ⟨dst,named⟩ ⟨some src,n⟩ ok short size
      simp only [Machine.forward,last,if_false,named,dif_pos,write,size,true_and]
      exact congrArg (fun cells => some ((),{m with cells})) eq
    · simp [Machine.forward,last,named,write,failure]
      rfl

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
