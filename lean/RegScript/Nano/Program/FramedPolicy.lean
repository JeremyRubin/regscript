import RegScript.ReleaseOrdinary

namespace RegScript.NanoBase.FramedPolicy
open ReleaseMachine

def finish (step : Option (Unit × State)) : Option State := do
  let (_,next) ← step
  guard next.code.isEmpty
  return next

/-- The ordinary-frame rule consumes its kind byte before running the
policy handler, then requires the handler to consume all operands. -/
theorem ordinary (host : Host) (ords : List Nat) (pc : Nat) (h k : UInt8) (args : Bytes) (st : State)
    (policyHeader : h.toNat/16=11) (other : ReleaseSliceFields.policyForm k = none)
    (plain : ReleaseProduct.handles k = false) :
    ReleaseMachine.ordinary host ords pc h (k::args) st =
      finish (runArm false host ords k (h.toNat%16) (CSource.ReleaseRoute.wireArm k) {st with code:=args}) := by
  have op : (family h).val=11 := policyHeader
  simp only [ReleaseMachine.ordinary,framed,execute,op,if_true]
  simp only [StateT.run,policy,codeByte,pure,bind,StateT.bind,Option.bind_some,other,plain,Bool.false_eq_true,if_false]
  rfl

theorem product (host : Host) (ords : List Nat) (pc : Nat) (h k : UInt8) (args : Bytes) (st : State)
    (policyHeader : h.toNat/16=11) (other : ReleaseSliceFields.policyForm k = none)
    (selected : ReleaseProduct.handles k = true) :
    ReleaseMachine.ordinary host ords pc h (k::args) st =
      finish (ReleaseProduct.execute (effects ords.head?) k (h.toNat%16) {st with code:=args}) := by
  have op : (family h).val=11 := policyHeader
  simp only [ReleaseMachine.ordinary,framed,execute,op,if_true,StateT.run,policy,codeByte,pure,bind,StateT.bind,
    Option.bind_some,other,selected]
  rfl

theorem slice (host : Host) (ords : List Nat) (pc : Nat) (h k : UInt8) (args : Bytes) (st : State)
    (policyHeader : h.toNat/16=11) (form : ReleaseSliceFields.Form)
    (selected : ReleaseSliceFields.policyForm k = some form) :
    ReleaseMachine.ordinary host ords pc h (k::args) st =
      finish (ReleaseMachine.slice false host.program form ords.head? (h.toNat%16) {st with code:=args}) := by
  have op : (family h).val=11 := policyHeader
  simp only [ReleaseMachine.ordinary,framed,execute,op,if_true,StateT.run,policy,codeByte,pure,bind,StateT.bind,
    Option.bind_some,selected]
  rfl

theorem completed (x : Option α) (obs : α → Unit × State) (done_ : ∀ y,(obs y).2.code=[]) :
    finish (x.map obs)=x.map (fun y => (obs y).2) := by
  cases x with
  | none => rfl
  | some y => simp [finish,done_ y,guard]

end RegScript.NanoBase.FramedPolicy
