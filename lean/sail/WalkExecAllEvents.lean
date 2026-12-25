import WalkExecAllDispatch

/-! Strip the linked debit from each event. A single handler obligation
  applies to all states and to both nested and top-level occurrences. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl

open Verifier

variable {svc : Link.Services} {e : Main} {k : Scope} {pos n loops : Nat} {tail args rest body yes no : Bytes}
  {b cond last : UInt8} {atom : ReleaseControl.Atom} {st : State} {s : Cpu}
  {inv : DataInvariant} {effects : ReleaseControl.Effects State} {defs : List Routine}

/-- The consequences of the debit are fixed by release execution. -/
structure Dispatch (e : Main) (effects : ReleaseControl.Effects State) : Prop where
  headers : Headers e.text e.bytes e.addr e.start
  finish : ExecFinish e.text e.site e.start
  entry : DequeCaller e.domain e.v e.caller e.pc
  meter : UnitDispatch effects

theorem Dispatch.ordinary (d : Dispatch e effects)
    (read : frame e.dir none loops b tail = some (.ordinary (.op args rest)))
    (step : ServicePaidStep svc e inv effects defs k pos b tail (effects.ordinary k.ids pos b args)
      (e.live inv k (pos+1+args.length) rest))
    (live : e.live inv k pos (b::tail) st s) :
    ServiceRun svc (e.model inv effects defs) s
      (execInstr effects (ReleaseControl.invoke effects defs) k.ids k.ifs st
        (.atom pos (.ordinary b args))) (e.live inv k (pos+1+args.length) rest) :=
  step.dispatch d.headers d.finish d.entry d.meter read (by simp) live

theorem Dispatch.special (d : Dispatch e effects)
    (read : frame e.dir none loops b tail = some (.special atom rest))
    (step : PaidStep e inv effects defs k pos b tail
      (fun u => runAtom effects (ReleaseControl.invoke effects defs) k.ids k.ifs pos u atom)
      (e.live inv k (pos+1+tail.length-rest.length) rest))
    (live : e.live inv k pos (b::tail) st s) :
    ServiceRun svc (e.model inv effects defs) s
      (execInstr effects (ReleaseControl.invoke effects defs) k.ids k.ifs st (.atom pos atom))
      (e.live inv k (pos+1+tail.length-rest.length) rest) :=
  ServicePaidStep.dispatch (svc := svc) (defs := defs)
    (action := fun u => runAtom effects (ReleaseControl.invoke effects defs) k.ids k.ifs pos u atom)
    (post := e.live inv k (pos+1+tail.length-rest.length) rest)
    (fun paid => (step paid).services) d.headers d.finish d.entry d.meter read (by simp) live

def choose (effects : ReleaseControl.Effects State) (k : Scope) (cond : UInt8)
    (st : State) : Option (Bool × State) := do
  let (value, next) ← effects.source k.ids cond st
  return (← branchTruth cond value, next)

def armPost (e : Main) (inv : DataInvariant) (k : Scope) (start : Nat)
    (yes no rest : Bytes) (result : Bool × State) :=
  let arm := k.arm (start+yes.length+no.length) rest
  if result.1 then e.live inv arm start yes result.2
  else e.live inv arm (start+yes.length) no result.2

theorem Dispatch.branch (d : Dispatch e effects)
    (read : frame e.dir none loops b tail = some (.ordinary (.branch cond n yes no rest)))
    (step : PaidStep e inv effects defs k pos b tail (choose effects k cond)
      (armPost e inv k (pos+n) yes no rest))
    (live : e.live inv k pos (b::tail) st s) :
    ServiceRun svc (e.model inv effects defs) s (branchAction effects k.ids cond st)
      (armPost e inv k (pos+n) yes no rest) :=
  ServicePaidStep.dispatch (svc := svc) (defs := defs) (PaidStep.services step)
    d.headers d.finish d.entry d.meter read (by simp) live

def payBody (effects : ReleaseControl.Effects State) (body : Bytes) (st : State) : Option State := do
  guard (body.length > 0)
  effects.debit ((body.length+7)/8) st

theorem Dispatch.loop (d : Dispatch e effects)
    (read : frame e.dir none loops b tail = some (.ordinary (.loop last body rest)))
    (step : PaidStep e inv effects defs k pos b tail (payBody effects body)
      (e.live inv (k.visit (pos+3) last body rest 0) (pos+3) body))
    (live : e.live inv k pos (b::tail) st s) :
    ServiceRun svc (e.model inv effects defs) s (loopAction effects body st)
      (e.live inv (k.visit (pos+3) last body rest 0) (pos+3) body) :=
  ServicePaidStep.dispatch (svc := svc) (defs := defs) (PaidStep.services step)
    d.headers d.finish d.entry d.meter read (by simp) live

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
