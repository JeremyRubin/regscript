import RegScript.ReleaseInterpreter.Run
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

abbrev runUsing := runWithEffects effects

abbrev run := runUsing ReleaseControl.frame

end RegScript.ReleaseInterpreter
