import RegScript.Nano.Stack.StackDepth
import RegScript.Nano.Meter.MeterCharge

namespace RegScript.NanoBase.WalkStack
open ReleaseMachine

def erased (v : Bank) (age : Nat) (st : State) : State :=
  {st with banks:=st.banks.set 0 {v with values:=v.values.eraseIdx (v.values.length-1-age)}}

def picked (st : State) (age : Nat) (take : Bool) : Option (Bytes × State) := do
  let v ← st.banks[0]?
  let x ← BankStorage.peek v.values age
  let paid ← WalkMeter.chargeState st (VM.units x.length) 0
  if take then
    let t ← WalkMeter.chargeState paid (age*VM.units v.shape.stride) 0
    return (x,erased v age t)
  else return (x,paid)

def stackResult (st : State) (tag : UInt8) (x : Bytes) (dst : Nat) (take : Bool) : Option State :=
  (ReleaseWords.numeric tag x).bind fun age => (picked st age.toNat take).bind fun value =>
    (ReleaseMachine.write dst value.1 value.2).map Prod.snd

end RegScript.NanoBase.WalkStack
