import RegScript.CSource.Physical.Ordinary
import RegScript.CSourceReleaseReplay
import RegScript.ControlProjection

namespace RegScript.CSource.Physical
open VM
open ReleaseMachine (Host)

private def mutate (f : ReleaseWords.Step (Machine ctx) Unit) (s : Machine ctx) :=
  (f s).map Prod.snd

def effects (host : Host) : ReleaseControl.Effects (Machine ctx) where
  debit n := mutate (debit n).run
  dispatch s := {s with dispatched := s.dispatched.add 1}
  source ords sel := (source ords.head? sel).run
  write d v := mutate (write d v).run
  peek id age s := ((peek id age).run s).map Prod.fst
  move selector n := (moveCursor selector n).run
  restore mask saved result :=
    {result with cells := ResidentRegisters.File.restore mask saved.cells result.cells}
  ordinary := ordinary host
  bank ords dst kind id age := mutate (bank ords.head? dst kind id age).run

private theorem change_eq {spec : ReleaseMachine.Op Unit} (action : Action ctx spec) (m : Machine ctx) :
    (mutate action.run m).map view = (spec (view m)).map Prod.snd := by
  unfold mutate
  rw [←action.correct m]
  cases action.run m <;> rfl

theorem projects (host : Host) :
    ReleaseControl.Projects (view (ctx := ctx)) (effects host) (ReleaseReplay.sourceEffects host) := by
  constructor
  · intro n s
    exact change_eq (debit n) s
  · intro s; rfl
  · intro ords sel s
    change _ = MemoryServices.source ords.head? sel (view s)
    rw [MemoryServices.source_eq]
    exact (source ords.head? sel).correct s
  · intro dst v s
    change _ = (MemoryServices.write dst v (view s)).map Prod.snd
    rw [MemoryServices.write_eq]
    exact change_eq (write dst v) s
  · intro id age s
    change ((peek id age).run s).map Prod.fst = (ReleaseMachine.peek id age (view s)).map Prod.fst
    rw [←(peek id age).correct s]
    cases (peek id age).run s <;> rfl
  · exact ordinary_eq host
  · intro ords dst k id age s
    exact change_eq (bank ords.head? dst k id age) s
  · intro _ os off h args s
    change (ordinary host os off h args s).map view = ReleaseMachine.ordinary host os off h args (view s)
    rw [← ReleaseMachine.sourceOrdinary_eq]
    exact ordinary_eq host os off h args s
  · intro selector n s
    exact (moveCursor selector n).correct s
  · intro mask saved result
    simp only [view,effects,ResidentRegisters.File.restore_view]
    rfl

end RegScript.CSource.Physical
