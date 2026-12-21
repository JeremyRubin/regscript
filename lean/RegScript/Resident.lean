import RegScript.ZstdHost
import RegScript.Nano.Verifier
import RegScript.Nano.Raw.Evaluation

/-! Resident entry points for the verification CLI and timing driver. -/
namespace RegScript.Resident

abbrev base := BaseMode.verifyUsing ZstdHost.decode Hash.sha256
abbrev nanoHash := BaseMode.verifyNanoHash ZstdHost.decode
abbrev nanoFrame := BaseMode.verifyNanoFrame ZstdHost.decode
abbrev nano := NanoBase.verifyWith ZstdHost.decode

/-- The closed bit circuit includes the historical decoder. Admit a
selector-prefixed item only if it authenticates directly as raw bytes. -/
def rawOnly (tx : Host.Tx) (idx : UInt32) (witness : List Bytes) (ticks : UInt32) :=
  let rejected := CSource.ReleasePublic.zero
  if (witness[1]?.bind List.head?) == some 0x04 then
    match tx.inputs[idx.toNat]? with
    | none => rejected
    | some i =>
      if (ReleaseHost.authenticateWith (fun _ _ => none) i.spent witness).isSome then
        NanoBase.RawSpend.verify tx idx witness ticks
      else rejected
  else NanoBase.RawSpend.verify tx idx witness ticks

end RegScript.Resident
