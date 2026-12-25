import WalkExecAllServiceView
import ExecPolicyTimelockContext

/-! Recover the installed service table and current curve at any
  instruction boundary from the table handed to the interpreter. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

open ReleaseBatch CSource.Charge

/-- The transaction fields and callbacks remain fixed even when
    LOADCURVE changes the selected curve. -/
structure InstalledServices (e : Main) (svc : Link.Services) : Prop where
  /-- PATH uses an aligned stack address as the high bits of a byte pointer. -/
  aligned : e.v 2 % 8 = 0
  table : ServiceTable e svc e.initial (readLE e.initial 8 (e.v 10+8))
  context : PolicyOp.Timelock.Input e.domain e.initial (readLE e.initial 8 (e.v 10+8)) svc.context

theorem Boundary.services {e : Main} {k : Scope} {pos cursor : Nat} {wire : Bytes}
    {st : State} {s : Cpu} {a : RAM} {work : Work} {calls : UInt32} {svc : Link.Services}
    (before : Boundary e k pos wire st s a work calls cursor)
    (installed : InstalledServices e svc) :
    ServiceView e svc st a := by
  exact ⟨⟨_, read_same _ _ (fun i lo hi => before.metadata.pointer i (.inl ⟨lo,hi⟩)),
    ServiceTable.current installed.table before.kept⟩, before.metadata.active⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
