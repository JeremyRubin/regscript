import RegScript.Nano.Meter.MeteredWindow
import RegScript.Nano.Arithmetic.Packed

namespace RegScript.NanoBase.MeteredCall
open OperandFrame ArithmeticCall ReleaseMachine CandidateProbe

/-- Evaluate only the selected transfer rows. Packed counters obey the
same width, overflow, and funding checks as the scalar charge program. -/
def packed (bs cs : Nat) (short : 8≤bs) (enter : Bool) (st : State)
    (a : Args) (ord : Option Nat) (tail : Bytes) : Option (Unit × State) := do
  let p := args bs cs short
  let s := grid bs cs st a ord
  let x ← selected p.left s
  let y ← selected p.right s
  let t := {st with code:=tail}
  let c ← ArithmeticCharge.expected enter (ExecMeter.ofState t) x.2.toNat y.2.toNat (decide (a.op=32)).toNat
  publishRows bs cs (by omega) a (recover enter t c)
    (ValueALU.operate a.op a.sx a.sy (rowValue s x.1) (rowValue s y.1))

private theorem spentRows (bs cs : Nat) (stack : 0<bs) (enter : Bool) (t : State)
    (a : Args) (x y : Nat) (rows : Option (Bytes × Option Bytes)) (bound : t.remaining<2^32) :
    (ArithmeticCharge.expected enter (ExecMeter.ofState t) x y (decide (a.op=32)).toNat).bind
      (fun c => publishRows bs cs stack a (recover enter t c) rows) =
    (ArithmeticCharge.paid t enter x y (decide (a.op=32)).toNat).bind
      (fun u => ArithmeticFrame.writeResults a.dst.toNat a.upper.toNat rows u) := by
  rw [ArithmeticCharge.expected_state _ _ _ _ _ bound]
  cases h : ArithmeticCharge.paid t enter x y (decide (a.op=32)).toNat with
  | none => rfl
  | some u =>
    simp only [Option.map_some,Option.bind_some,recover_paid _ _ _ _ _ _ bound h,publishRows_eq]

attribute [local irreducible] ValueALU.circuit selected rowValue ValueALU.reference
theorem packed_eq (bs cs : Nat) (short : 8≤bs) (enter : Bool) (st : State)
    (a : Args) (ord : Option Nat) (tail : Bytes) (fit : StoreFrame.fits bs cs st) (bound : st.remaining<2^32) :
    packed bs cs short enter st a ord tail = execute bs cs short enter st a ord tail := by
  rw [evaluated _ _ _ _ _ _ _ _ fit bound]
  let p := args bs cs short
  let s := grid bs cs st a ord
  have op : octet s p.op = a.op := UInt8.toNat_inj.mp (number_eq bs cs st a ord 0)
  have sx : octet s p.left.selector = a.sx := UInt8.toNat_inj.mp (number_eq bs cs st a ord 1)
  have sy : octet s p.right.selector = a.sy := UInt8.toNat_inj.mp (number_eq bs cs st a ord 2)
  unfold packed ArithmeticFrame.result ArithmeticFrame.inputs
  dsimp only [p,s] at *
  rw [ValueALU.operate_eq]
  cases x : selected (args bs cs short).left (grid bs cs st a ord) <;>
    cases y : selected (args bs cs short).right (grid bs cs st a ord) <;>
    simp only [bind,Option.bind_none,Option.bind_some,pure,ArithmeticFrame.outcome,applyRows,op,sx,sy]
  exact spentRows _ _ _ _ {st with code:=tail} _ _ _ _ bound

end RegScript.NanoBase.MeteredCall
