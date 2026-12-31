import WalkExecAllServiceRun

namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl

/-- These rules stop at the next cursor. In particular a handler
    never has to establish the result of its suffix. -/
structure Steps (svc : Link.Services) (m : Model) : Prop where
  ordinary : ∀ {k : Scope} {pos b tail args rest loops st s},
    Extensions.reader m.dir m.definition loops b tail = some (.ordinary (.op args rest)) →
    m.live k pos (b::tail) st s →
    ServiceRun svc m s (execInstr m.effects m.invoke k.ids k.ifs st (.atom pos (.ordinary b args)))
      (m.live k (pos+1+args.length) rest)
  special : ∀ {k : Scope} {pos b tail atom rest loops st s},
    Extensions.reader m.dir m.definition loops b tail = some (.special atom rest) →
    m.live k pos (b::tail) st s →
    ServiceRun svc m s (execInstr m.effects m.invoke k.ids k.ifs st (.atom pos atom))
      (m.live k (pos+1+tail.length-rest.length) rest)
  branch : ∀ {k : Scope} {pos b tail cond n yes no rest loops st s},
    k.depth.branches < RoutineDepth.conditionalLimit →
    Extensions.reader m.dir m.definition loops b tail = some (.ordinary (.branch cond n yes no rest)) →
    m.live k pos (b::tail) st s →
    ServiceRun svc m s (branchAction m.effects k.ids cond st) (fun result =>
      let arm := k.arm (pos+n+yes.length+no.length) rest
      if result.1 then m.live arm (pos+n) yes result.2
      else m.live arm (pos+n+yes.length) no result.2)
  join : ∀ {k : Scope} {pos stop rest st s}, pos ≤ stop →
    m.live (k.arm stop rest) pos [] st s →
    ServiceRun svc m s (some st) (m.live k stop rest)
  loop : ∀ {k : Scope} {pos b tail last body rest loops st s},
    k.depth.loops < RoutineDepth.repeatLimit →
    Extensions.reader m.dir m.definition loops b tail = some (.ordinary (.loop last body rest)) →
    m.live k pos (b::tail) st s →
    ServiceRun svc m s (loopAction m.effects body st)
      (m.live (k.visit (pos+3) last body rest 0) (pos+3) body)
  rewind : ∀ {k : Scope} {pos last body rest i st s}, i < UInt8.toNat last →
    m.live (k.visit pos last body rest i) (pos+body.length) [] st s →
    ServiceRun svc m s (some st) (m.live (k.visit pos last body rest (i+1)) pos body)
  leave : ∀ {k : Scope} {pos last body rest st s},
    m.live (k.visit pos last body rest last.toNat) (pos+body.length) [] st s →
    ServiceRun svc m s (some st) (m.live k (pos+body.length) rest)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
