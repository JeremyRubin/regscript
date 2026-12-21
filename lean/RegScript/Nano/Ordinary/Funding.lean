import RegScript.Nano.Ordinary.Inputs
import RegScript.Nano.Arithmetic.Fuel

namespace RegScript.NanoBase.OrdinaryRow
open CandidateProbe ReleaseMachine OperandFrame

def payment (op : Op) (s : State) (x y : Bytes) (l r : Nat) : Option State := do
  let u ← pay s l r
  return (← debit (cost op x y) u).2

private theorem first (s : State) (l r : Nat) :
    ArithmeticCharge.paid s false l r 0=pay s l r := by
  rw [ArithmeticCharge.paid_prefix]
  simp [debit]

private theorem feeOnly (s : State) (fee : Nat) : pay s fee 0=(debit fee s).map Prod.snd := by
  rw [ArithmeticCharge.pay_add,Nat.add_zero]

theorem paid (op : Op) (st : State) (x y : Bytes) (l r : Nat) (bound : st.remaining<2^32) :
    (ArithmeticCharge.expected false (ExecMeter.ofState st) l r 0).bind
      (fun c => ArithmeticCharge.expected false c (cost op x y) 0 0) =
    (payment op st x y l r).map ExecMeter.ofState := by
  rw [ArithmeticCharge.expected_state _ _ _ _ _ bound,first]
  unfold payment
  cases e : pay st l r with
  | none => rfl
  | some u =>
    have smaller : u.remaining<2^32 := by
      rw [ArithmeticCharge.pay_add,debit] at e
      split at e <;> simp_all only [Option.map_some,Option.some.injEq,Option.map_none,reduceCtorEq]
      subst u;exact Nat.lt_of_le_of_lt (Nat.sub_le ..) bound
    rw [Option.map_some,Option.bind_some,ArithmeticCharge.expected_state _ _ _ _ _ smaller,first,feeOnly]
    simp only [bind,Option.bind_some]
    cases debit (cost op x y) u <;> rfl

/-- Read the accepted state and value from the physical row packet after
charging both bank read fees and the selected instruction's own tariff. -/
theorem receipt (op : Op) (p : Inputs n) (f : Frame n) (st : State) (x y : Bytes) (l r : Nat)
    (old : ExecMeter.unpack (bits fun i => f (p.counters i))=ExecMeter.ofState st)
    (left : ValueProgram.read (bits fun i => f (p.left i))=x)
    (right : (if binary op then ValueProgram.read (bits fun i => f (p.right i)) else [])=y)
    (lc : number f p.leftCost=l) (rc : (if binary op then number f p.rightCost else 0)=r)
    (bound : st.remaining<2^32) :
    expected op p f = if valid op x then (payment op st x y l r).map (fun t => (ExecMeter.ofState t,result op x y))
      else none := by
  unfold expected funded
  simp only [left,right,lc,rc,old]
  split
  · let fee := cost op x y
    let initial := ArithmeticCharge.expected false (ExecMeter.ofState st) l r 0
    let final := fun c => ArithmeticCharge.expected false c fee 0 0
    have defers : (do let b ← initial;let c ← final b;pure (c,result op x y)) =
      (initial.bind final).map (fun c => (c,result op x y)) := by
      cases initial with
      | none => rfl
      | some c => simp only [bind,Option.bind_some]; cases final c <;> rfl
    rw [defers,show initial.bind final=(payment op st x y l r).map ExecMeter.ofState from paid op st x y l r bound]
    cases payment op st x y l r <;> rfl
  · rfl

end RegScript.NanoBase.OrdinaryRow
