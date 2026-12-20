import RegScript.CSource.Physical.Interpreter
import RegScript.CSource.Batch.Transfer

namespace RegScript.CSource.Physical

theorem reads_table (h : ReleaseMachine.Host) :
    BatchCursor.ReadsTable (effects (ctx := ctx) h).peek := by
  intro id age s
  change ((s.cells.peek ctx.backing ctx.bankBytes s.table id age).map (fun x => (x,s))).map
    Prod.fst = s.table.peek id age
  rw [s.cells.peek_eq ctx.backing s.valid s.fits s.bound]
  cases s.table.peek id age <;> rfl

end RegScript.CSource.Physical
