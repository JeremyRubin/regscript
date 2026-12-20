import RegScript.CSource.Physical.Ordinary
import RegScript.CSourceReleaseReplay
import RegScript.ControlProjection

namespace RegScript.CSource.Physical
open VM
open ReleaseMachine (Host)

private def mutate (f : ReleaseWords.Step (Machine total) Unit) (s : Machine total) :=
  (f s).map Prod.snd

def effects (host : Host) : ReleaseControl.Effects (Machine total) where
  debit n := mutate (debit n).run
  dispatch s := {s with dispatched := s.dispatched.add 1}
  source ords sel := (source ords.head? sel).run
  write d v := mutate (write d v).run
  peek id age s := ((peek id age).run s).map Prod.fst
  ordinary := ordinary host
  bank ords dst kind id age := mutate (bank ords.head? dst kind id age).run

private theorem change_eq {spec : ReleaseMachine.Op Unit} (action : Action total spec) (m : Machine total) :
    (mutate action.run m).map view = (spec (view m)).map Prod.snd := by
  unfold mutate
  rw [←action.correct m]
  cases action.run m <;> rfl

theorem projects (host : Host) :
    ReleaseControl.Projects (view (total := total)) (effects host) (ReleaseReplay.sourceEffects host) := by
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

end RegScript.CSource.Physical
