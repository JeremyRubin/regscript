import RegScript.Nano.Mounted.Row
import RegScript.Nano.Meter.MeterCharge

namespace RegScript.NanoBase.WalkPayload
open ReleaseMachine

/-- Writes preserve the instruction suffix used by frame closure. -/
theorem frameResult (dst : Nat) (v : Bytes) (st : State) :
    ((ReleaseMachine.write dst v st).bind fun x => (if x.2.code.isEmpty=true then some () else none).bind fun _ => some x.2)=
      if st.code.isEmpty then (ReleaseMachine.write dst v st).bind (fun pair => some pair.2) else none := by
  cases wrote : ReleaseMachine.write dst v st with
  | none => simp
  | some pair =>
    obtain ⟨⟨⟩,t⟩ := pair
    have fields := congrArg State.code (MountedTrace.writeFields _ _ _ _ wrote)
    have held : t.code=st.code := fields
    simp only [Option.bind_some,held]
    split <;> rfl

end RegScript.NanoBase.WalkPayload
