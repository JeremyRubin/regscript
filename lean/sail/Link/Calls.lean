import Link.ServiceCall

/-! Retain the selected call interface across the backing decision.
  An execution without an installed service table can use only the
  memory routines between the initial fills and the return to free. -/
namespace RegScript.RV64.SailProof.Link

def ThroughCalls (text : List Nat) (domain : Nat → Prop) (svc : Option Services)
    (post : Cpu → Prop) (s : Cpu) : Prop :=
  match svc with
  | none => ThroughMemory text domain post s
  | some h => ThroughServices text domain h post s

variable {text : List Nat} {domain : Nat → Prop} {svc : Option Services} {s : Cpu}
  {post other : Cpu → Prop}

theorem ThroughMemory.calls (run : ThroughMemory text domain post s) :
    ThroughCalls text domain svc post s := by
  cases svc with
  | none => exact run
  | some h => exact run.services

theorem ThroughCalls.map (run : ThroughCalls text domain svc post s)
    (step : ∀ t, post t → other t) : ThroughCalls text domain svc other s := by
  cases svc with
  | none => exact ThroughMemory.map run step
  | some h => exact ThroughServices.map run step

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Link
