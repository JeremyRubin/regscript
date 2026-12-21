import RegScript.Nano.Stack.StackDepth
import RegScript.Nano.Bank.PushEffect

namespace RegScript.NanoBase.WalkStack
open ReleaseMachine

/-- TOALT applies its copy debit and appends to the alternate stack. -/
def deposit (st : State) (x : Bytes) := (st.banks[1]?).bind (fun v =>
  if v.shape.accepts x && v.values.length<v.shape.capacity then
    (WalkMeter.chargeState st (VM.units x.length) 0).map (WalkBank.inserted 1 v x)
  else none)

end RegScript.NanoBase.WalkStack
