import WalkExecControlReplay
import Link.Memory

/-! Local obligations for a successful scan. Execution carries the
  whole release state through each handler. Each continuation receives
  the actual CPU after imported copies and comparisons, even on rejection. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl

/-- A child borrows its own range. The enclosing suffix is unavailable
    until the join or the last visit. -/
inductive Scope where
  | root (ordinals : List Nat) (branches : Nat)
  | arm (outer : Scope) (join : Nat) (rest : Bytes)
  | visit (outer : Scope) (start : Nat) (last : UInt8) (body rest : Bytes) (index : Nat)

def Scope.ids : Scope → List Nat
  | .root ids _ => ids
  | .arm outer .. => outer.ids
  | .visit outer _ _ _ _ i => i::outer.ids

def Scope.ifs : Scope → Nat
  | .root _ n => n
  | .arm outer .. => outer.ifs+1
  | .visit outer .. => outer.ifs

/-- Scan limits are relative to the start of this definition. -/
def Scope.depth : Scope → Depth
  | .root .. => ⟨0, 0⟩
  | .arm outer .. => {outer.depth with branches := outer.depth.branches+1}
  | .visit outer .. => {outer.depth with loops := outer.depth.loops+1}

abbrev State := ReleaseMachine.State

/-- The relation at a cursor includes the state needed by the next
    linked instruction. The implementation chooses its representation
    of registers, bank contents, stream, counters and saved frames. -/
structure Model where
  text : List Nat
  domain : Nat → Prop
  dir : ReleaseControl.Directory
  definition : Option Nat
  effects : ReleaseControl.Effects State
  invoke : ReleaseControl.Invoke State
  live : Scope → Nat → Bytes → State → Cpu → Prop
  failed : Cpu → Prop

def Run {α : Type} (m : Model) (s : Cpu) (out : Option α) (post : α → Cpu → Prop) :=
  Link.ThroughMemory m.text m.domain (fun t =>
    match out with
    | none => m.failed t
    | some x => post x t) s

variable {m : Model} {s : Cpu} {α β : Type} {x : α} {out : Option α}
  {p : α → Cpu → Prop} {q : β → Cpu → Prop}

theorem Run.done (ready : p x s) : Run m s (some x) p :=
  Link.ThroughMemory.done ready

theorem Run.bind {next : α → Option β} (run : Run m s out p)
    (resume : ∀ {x t}, p x t → Run m t (next x) q) :
    Run m s (out.bind next) q := by
  apply Link.ThroughMemory.bind run
  intro t live
  cases out with
  | none => exact Link.ThroughMemory.done live
  | some a => exact resume (x := a) live

/-- These rules stop at the next cursor. In particular a handler
    never has to establish the result of its suffix. -/
structure Steps (m : Model) : Prop where
  ordinary : ∀ {k : Scope} {pos b tail args rest loops st s},
    frame m.dir m.definition loops b tail = some (.ordinary (.op args rest)) →
    m.live k pos (b::tail) st s →
    Run m s (execInstr m.effects m.invoke k.ids k.ifs st (.atom pos (.ordinary b args)))
      (m.live k (pos+1+args.length) rest)
  special : ∀ {k : Scope} {pos b tail atom rest loops st s},
    frame m.dir m.definition loops b tail = some (.special atom rest) →
    m.live k pos (b::tail) st s →
    Run m s (execInstr m.effects m.invoke k.ids k.ifs st (.atom pos atom))
      (m.live k (pos+1+tail.length-rest.length) rest)
  branch : ∀ {k : Scope} {pos b tail cond n yes no rest loops st s},
    k.depth.branches < RoutineDepth.conditionalLimit →
    frame m.dir m.definition loops b tail = some (.ordinary (.branch cond n yes no rest)) →
    m.live k pos (b::tail) st s →
    Run m s (branchAction m.effects k.ids cond st) (fun result =>
      let arm := k.arm (pos+n+yes.length+no.length) rest
      if result.1 then m.live arm (pos+n) yes result.2
      else m.live arm (pos+n+yes.length) no result.2)
  join : ∀ {k : Scope} {pos stop rest st s}, pos ≤ stop →
    m.live (k.arm stop rest) pos [] st s →
    Run m s (some st) (m.live k stop rest)
  loop : ∀ {k : Scope} {pos b tail last body rest loops st s},
    k.depth.loops < RoutineDepth.repeatLimit →
    frame m.dir m.definition loops b tail = some (.ordinary (.loop last body rest)) →
    m.live k pos (b::tail) st s →
    Run m s (loopAction m.effects body st)
      (m.live (k.visit (pos+3) last body rest 0) (pos+3) body)
  rewind : ∀ {k : Scope} {pos last body rest i st s}, i < UInt8.toNat last →
    m.live (k.visit pos last body rest i) (pos+body.length) [] st s →
    Run m s (some st) (m.live (k.visit pos last body rest (i+1)) pos body)
  leave : ∀ {k : Scope} {pos last body rest st s},
    m.live (k.visit pos last body rest last.toNat) (pos+body.length) [] st s →
    Run m s (some st) (m.live k (pos+body.length) rest)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
