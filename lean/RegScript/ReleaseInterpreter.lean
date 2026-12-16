import RegScript.ReleaseControl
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
  peek := fun id age s => (peek id age s).map Prod.fst
  ordinary := ordinary host
  bank := fun ords dst kind id age => modifyState (bankOp ords.head? dst kind id age)

def freshBank (b : ReleaseDirectory.Bank) : Bank :=
  ⟨⟨b.width, b.capacity, b.variable⟩, b.initialValues⟩

/-- Body execution starts after the pooled entry charge. Each declaration
supplies its initial live count. The structural scan settles early success before
ordinary main execution or the witness-exhaustion check. -/
def runWithEffects (services : ReleaseMachine.Host → ReleaseControl.Effects State)
    (reader : ReleaseControl.FrameReader) (host : ReleaseMachine.Host) (program stream : Bytes) (remaining : Nat) : Option State := do
  let (d, cost) ← ReleaseDirectory.parse program
  guard (cost ≤ remaining)
  let start : State := {banks := d.banks.map freshBank, stream, remaining := remaining-cost}
  let defs ← d.routines.mapM (ReleaseControl.routineUsing reader d)
  match ReleaseControl.scan d false d.main reader with
  | .invalid => none
  | .success => some start
  | .code main =>
    let code := ReleaseControl.layoutCode main
    let siteAt := fun ords pc => (VM.ExecFrame.mk code d.main.length ords).siteAt pc
    let e := services {host with mainSize := d.main.length, siteAt}
    let result ← ReleaseControl.execList e (ReleaseControl.invoke e defs) [] 0 start main
    guard result.stream.isEmpty
    return result

abbrev runUsing := runWithEffects effects

abbrev run := runUsing ReleaseControl.frame

end RegScript.ReleaseInterpreter
