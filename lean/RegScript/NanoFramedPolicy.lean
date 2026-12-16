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
    (policyHeader : h.toNat/16=11) (kind : k≠0x1b) :
    ReleaseMachine.ordinary host ords pc h (k::args) st =
      finish (runArm false host ords k (h.toNat%16) (CSource.ReleaseRoute.wireArm k) {st with code:=args}) := by
  have op : (family h).val=11 := policyHeader
  simp only [ReleaseMachine.ordinary,framed,execute,op,if_true]
  change finish ((codeByte {st with code:=k::args}).bind (fun q =>
    (if q.1=0x1b then selectSite false host ords pc else
      runArm false host ords q.1 (h.toNat%16) (CSource.ReleaseRoute.wireArm q.1)) q.2))=_
  simp only [codeByte,pure,Option.bind_some,if_neg kind]

theorem completed (x : Option α) (obs : α → Unit × State) (done_ : ∀ y,(obs y).2.code=[]) :
    finish (x.map obs)=x.map (fun y => (obs y).2) := by
  cases x with
  | none => rfl
  | some y => simp [finish,done_ y,guard]

end RegScript.NanoBase.FramedPolicy
