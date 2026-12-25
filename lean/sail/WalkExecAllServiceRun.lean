import WalkExecAllModel
import Link.ServiceCall

/-! Memory-only executions lift into the service-aware replay. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

variable {svc : Link.Services} {s : Cpu}

/-- A service can occur before any of the writer's memory calls. -/
def ServiceRun {α : Type} (svc : Link.Services) (model : Model) (s : Cpu)
    (out : Option α) (post : α → Cpu → Prop) :=
  Link.ThroughServices model.text model.domain svc (fun t =>
    match out with
    | none => model.failed t
    | some x => post x t) s

theorem Run.services {α : Type} {out : Option α} {next : α → Cpu → Prop} {model : Model}
    (run : Run model s out next) : ServiceRun svc model s out next :=
  Link.ThroughMemory.services run

theorem ServiceRun.reject {α : Type} {next : α → Cpu → Prop} {model : Model}
    (failed : model.failed s) : ServiceRun svc model s (none : Option α) next :=
  Link.ThroughServices.done failed

variable {m : Model} {α β : Type} {out : Option α} {x : α}
  {p : α → Cpu → Prop} {q : β → Cpu → Prop}

theorem ServiceRun.done (ready : p x s) : ServiceRun svc m s (some x) p :=
  Link.ThroughServices.done ready

theorem ServiceRun.bind {next : α → Option β} (run : ServiceRun svc m s out p)
    (resume : ∀ {x t}, p x t → ServiceRun svc m t (next x) q) :
    ServiceRun svc m s (out.bind next) q := by
  apply Link.ThroughServices.bind run
  intro t live
  cases out with
  | none => exact Link.ThroughServices.done live
  | some a => exact resume (x := a) live

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
