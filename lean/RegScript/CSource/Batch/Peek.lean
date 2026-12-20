import RegScript.CSource.Physical.Interpreter
import RegScript.CSource.Batch.Transfer

namespace RegScript.CSource.Physical

theorem cell_services (h : ReleaseMachine.Host) :
    let e := effects (ctx := ctx) h
    BatchCursor.CellServices e.peek e.debit e.write := by
  constructor
  · intro id age s
    change ((s.cells.peek ctx.backing ctx.bankBytes s.table id age).map (fun x => (x,s))).map
      Prod.fst = s.table.peek id age
    rw [s.cells.peek_eq ctx.backing s.valid s.fits s.bound]
    cases s.table.peek id age <;> rfl
  · intro n s
    change ((debit n).run s).map Prod.snd = _
    simp only [debit,Option.map_map,Function.comp_def]
  · intro r v size s
    have named : r.val < 15 := r.isLt
    change ((write r.val v).run s).map Prod.snd = _
    simp [write,Nat.ne_of_lt named,named,size]

end RegScript.CSource.Physical
