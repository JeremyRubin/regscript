import RegScript.ReleaseSpend

namespace RegScript.ReleaseHost

/-- Preflight the decoded program, including unused routines and both arms.
The result distinguishes invalid framing, early SUCCESS and ordinary code.
It says nothing about authentication, funding or runtime validity. -/
def scanUsing (reader : ReleaseControl.FrameReader) (program : Bytes) : Option Bool := do
  let (d, _) ← ReleaseDirectory.parse program
  let .ready _ ← ReleaseControl.definitionsUsing reader d | some true
  match ReleaseControl.scan d none d.main reader with
  | .invalid => none
  | .success => some true
  | .code _ => some false

abbrev scan := scanUsing Extensions.reader

/-- A funded marker returns at directory initialization. In particular it
leaves the stream untouched. Zero dispatches alone cannot prove the converse
because an empty main program can also finish with zero dispatches. -/
theorem marker_run (services : ReleaseMachine.Host → ReleaseControl.Effects ReleaseMachine.State)
    (reader : ReleaseControl.FrameReader) (host : ReleaseMachine.Host)
    (program stream : Bytes) (ticks : Nat) (d : ReleaseControl.Directory) (cost : Nat)
    (parsed : ReleaseDirectory.parse program = some (d, cost)) (paid : cost ≤ ticks)
    (marker : scanUsing reader program = some true) :
    ReleaseInterpreter.runWithEffects services reader host program stream ticks =
      some {banks := ReleaseInterpreter.initialBanks d.banks
            ages := List.replicate d.cursorBanks.length 0
            stream, remaining := ticks - cost} := by
  unfold scanUsing at marker
  unfold ReleaseInterpreter.runWithEffects
  simp only [parsed, paid, guard, ↓reduceIte, bind, pure, Option.bind_some] at marker ⊢
  cases defs : ReleaseControl.definitionsUsing reader d with
  | none => simp [defs] at marker
  | some result =>
    cases result with
    | success => rfl
    | ready code =>
      cases main : ReleaseControl.scan d none d.main reader <;>
        simp [defs, main] at marker ⊢

#guard scan [0] == some false
#guard scan [0,0xf0] == some true
#guard scan [0,0x80,0xff] == none
#guard scan [0,0x8f,0xff,0x1f] == some false
#guard scan [0,0x8f,0xf8,0x20] == some true
#guard scan [0,0x80,0x52,0x11] == some false
#guard ([2,4,5,6,7,8,9,0x15,0x25,0x26,0x27] : Bytes).all fun k =>
  scan [0,0xbf,k] == some true
#guard scan [0,0xb0,0x30] == none
#guard scan [0,0xb0,0x30,0,0x52,0x20] == some false
#guard scan [0,0xb0,0x30,12] == none
#guard scan [0,0xb0,0x30,13] == some false
#guard scan [0,0xb0,0x30,14] == some false
#guard scan [0,0xb0,0x30,15,0x52,0x20] == some true
#guard scan [0,0x53,0x11,0,1,0xf0] == some true

end RegScript.ReleaseHost
