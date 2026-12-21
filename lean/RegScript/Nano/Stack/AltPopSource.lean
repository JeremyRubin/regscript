import RegScript.Nano.Stack.StackDepth
import RegScript.Nano.Bank.PopSource

namespace RegScript.NanoBase.WalkStack
open ReleaseMachine

-- The standalone plan reads the newest row and writes against the post-pop state.
def withdraw (st : State) (dst : Nat) := (st.banks[1]?).bind (fun v =>
  (BankStorage.peek v.values 0).bind (fun x => (WalkMeter.chargeState st (VM.units x.length) 0).bind (fun paid =>
    (ReleaseMachine.write dst x (WalkBank.removed 1 v false paid)).map Prod.snd)))

end RegScript.NanoBase.WalkStack
