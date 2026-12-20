import RegScript.CSource.Physical.Interpreter
import RegScript.CSource.Batch.Walk

namespace RegScript.CSource.Physical

theorem peek_bounded (h : ReleaseMachine.Host) : BatchCursor.SafePeek (effects (ctx := ctx) h) := by
  intro id age s v hit
  have out : s.table.peek id age = some v := by
    change ((s.cells.peek ctx.backing ctx.bankBytes s.table id age).map (fun x => (x,s))).map
      Prod.fst = some v at hit
    rw [s.cells.peek_eq ctx.backing s.valid s.fits s.bound] at hit
    simpa using hit
  exact BatchCursor.peek_bound s.table s.valid id age v out

end RegScript.CSource.Physical
