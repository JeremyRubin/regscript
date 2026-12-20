import RegScript.CSource.Physical.Interpreter
import RegScript.CSource.Batch.Walk

namespace RegScript.CSource.Physical

theorem peek_bounded (h : ReleaseMachine.Host) : BatchCursor.SafePeek (effects (total := total) h) := by
  intro id age s v hit
  have out : s.table.peek id age = some v := by
    change ((s.table.peek id age).map (fun x => (x,s))).map Prod.fst = some v at hit
    simpa using hit
  exact BatchCursor.peek_bound s.table s.valid id age v out

end RegScript.CSource.Physical
