import InputServiceFields
import WalkExecAllServiceView
import WalkExecAllMain

/-! Initialize the service view after either bank setup. The default
  curve has no descriptor to preserve in caller memory. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl Verifier CSource.Charge

variable {e : Main} {k : Scope} {st : State} {s : Cpu} {w t u q : Registers}
  {a z m h : RAM} {lengths storage slots pos cursor ptr fuel pc cost : Nat}
  {b hi lo off sel : UInt8} {work : Work} {calls : UInt32} {args rest xs : Bytes}
  {policy writer cell take reader : Nat} {sites : BaseSites}
  {site : BatchId.Site} {effects : ReleaseControl.Effects State} {defs : List Routine}

variable {svc : Link.Services} {table : Nat} {stream : Bytes} {fee : Nat}

theorem ServiceView.initial
    (input : Input.ServiceFields e.domain e.v e.initial table)
    (slots : ServiceTable e svc e.initial table)
    (kept : CallerBytes e.v e.workspace e.width e.owner (storageBytes e.dir) e.initial a)
    (setup : StartupFields e.v a e.initial) :
    ServiceView e svc (e.initialState stream fee) a := by
  have zero : readLE e.initial 8 (e.v 10+344) = 0 := input.curve.fields.2.2
  have curve : Link.Curve e.domain a (e.v 10+328) (.named 1) := by
    apply input.curve.keep
    · exact fun i lo hi => setup.curve i lo (by omega)
    intro i lo hi
    change readLE e.initial 8 (e.v 10+336) ≤ i at lo
    change i < readLE e.initial 8 (e.v 10+336)+readLE e.initial 8 (e.v 10+344) at hi
    rw [zero] at hi
    omega
  refine ⟨⟨table,?_,slots.current kept⟩,curve,?_⟩
  · exact (read_same _ _ (fun i lo hi => setup.fixed i (.inl ⟨lo,hi⟩))).trans input.table
  intro i lo hi
  have empty : readLE a 8 (e.v 10+344) = 0 := curve.fields.2.2
  rw [empty] at hi
  omega

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
