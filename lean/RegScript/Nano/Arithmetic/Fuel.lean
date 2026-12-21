import RegScript.Nano.Arithmetic.Charge
import RegScript.Nano.Arithmetic.Sources

namespace RegScript.NanoBase.ArithmeticCharge
open ReleaseMachine

def paid (st : State) (enter : Bool) (x y wide : Nat) := do
  let (_,t) ← debit (x+y+wide+enter.toNat) st
  return {t with dispatched := t.dispatched+enter.toNat}

theorem expected_state (enter : Bool) (st : State) (x y wide : Nat) (budget : st.remaining < 2^32) :
    expected enter (ExecMeter.ofState st) x y wide = (paid st enter x y wide).map ExecMeter.ofState := by
  let n := x+y+wide+enter.toNat
  by_cases fits : n < 2^32
  · rw [expected,if_pos fits]
    have h := ExecMeter.state_step st n enter.toNat 0 0 budget fits
    rw [ExecMeter.evaluate_eq] at h
    change ExecMeter.applyDelta _ _ = _ at h
    rw [←show (0 : Nat).toUInt32 = (0 : UInt32) from rfl,h]
    unfold paid
    cases debit n st with
    | none => rfl
    | some pair => obtain ⟨_,u⟩ := pair; simp [ExecMeter.ofState]
  · have unfunded : ¬n ≤ st.remaining := by omega
    dsimp only [n] at fits unfunded
    simp only [expected,if_neg fits,paid,debit,if_neg unfunded,bind,Option.bind_none,Option.map_none]

theorem pay_add (st : State) (x y : Nat) :
    OperandFrame.pay st x y = (debit (x+y) st).map Prod.snd := by
  unfold OperandFrame.pay debit
  by_cases left : x ≤ st.remaining
  · simp only [if_pos left,bind,Option.bind_some]
    by_cases enough : y ≤ st.remaining-x
    · simp [enough,show x+y≤st.remaining by omega,Nat.sub_add_eq]
    · simp [enough,show ¬x+y≤st.remaining by omega]
  · simp [left,show ¬x+y≤st.remaining by omega,bind]

/-- MUL's setup tick may be checked before decoding its operands.
Combining it with both read charges preserves rejection at either debit. -/
theorem paid_prefix (st : State) (x y wide : Nat) :
    paid st false x y wide = (debit wide st).bind (fun p => OperandFrame.pay p.2 x y) := by
  simp only [paid,Bool.toNat_false,Nat.add_zero,bind]
  unfold debit
  by_cases upfront : wide ≤ st.remaining
  · rw [if_pos upfront,Option.bind_some,pay_add,debit]
    by_cases rest : x+y ≤ st.remaining-wide
    · simp [rest,show x+y+wide≤st.remaining by omega,Nat.sub_sub,Nat.add_comm wide]
    · simp [rest,show ¬x+y+wide≤st.remaining by omega]
  · simp [upfront,show ¬x+y+wide≤st.remaining by omega]

end RegScript.NanoBase.ArithmeticCharge
