import WalkExecAllSteps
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

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
