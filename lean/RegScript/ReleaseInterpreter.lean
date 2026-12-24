import RegScript.ReleaseDefinitions
import RegScript.ReleaseBankOps
import RegScript.ReleaseOrdinary

namespace RegScript.ReleaseInterpreter

open ReleaseMachine

private def modifyState (op : Op Unit) (s : State) := (op s).map Prod.snd

def effects (host : ReleaseMachine.Host) : ReleaseControl.Effects State where
  debit := fun n => modifyState (debit n)
  dispatch := fun s => {s with dispatched := s.dispatched + 1}
  source := fun ords sel => source ords.head? sel
  write := fun dst value => modifyState (write dst value)
  move := moveCursor
  peek := fun id age s => (peek id age s).map Prod.fst
  restore := fun mask saved result =>
    {result with registers := fun r =>
      if mask.testBit r.val then result.registers r else saved.registers r}
  ordinary := ordinary host
  bank := fun ords dst kind id age => modifyState (bankOp ords.head? dst kind id age)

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

abbrev runUsing := runWithEffects effects

abbrev run := runUsing ReleaseControl.frame

end RegScript.ReleaseInterpreter
