import RegScript.ReleaseDefinitions
import RegScript.ReleaseMachine

namespace RegScript.ReleaseInterpreter

open ReleaseMachine

def freshBank (b : ReleaseDirectory.Bank) : Bank :=
  ⟨⟨b.width, b.capacity, b.variable⟩, b.initialValues⟩

/-- An empty descriptor table selects the implicit variable-width queue.
Its lengths live outside the arena. It costs no descriptor ticks. -/
def initialBanks : List ReleaseDirectory.Bank → List Bank
  | [] => [⟨⟨520, 1000, true⟩, []⟩]
  | banks => banks.map freshBank

/-- Body execution starts after the pooled entry charge. Each declaration
supplies its initial live count. The structural scan settles early success before
ordinary main execution or the witness-exhaustion check. -/
def runWithEffects (services : ReleaseMachine.Host → ReleaseControl.Effects State)
    (reader : ReleaseControl.FrameReader) (host : ReleaseMachine.Host) (program stream : Bytes) (remaining : Nat) : Option State := do
  let (d, cost) ← ReleaseDirectory.parse program
  guard (cost ≤ remaining)
  let start : State := {
    banks := initialBanks d.banks
    ages := List.replicate d.cursorBanks.length 0
    stream
    remaining := remaining-cost }
  let .ready defs ← ReleaseControl.definitionsUsing reader d | some start
  match ReleaseControl.scan d none d.main reader with
  | .invalid => none
  | .success => some start
  | .code main =>
    let e := (services {host with program}).located d
    let result ← ReleaseControl.execList e (ReleaseControl.invoke e defs) [] 0 start main
    guard result.stream.isEmpty
    return result

end RegScript.ReleaseInterpreter
