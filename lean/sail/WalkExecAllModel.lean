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

/-- The linked driver shares the frame arrays with the caller. -/
def Scope.depth : Scope → Depth
  | .root ids n => ⟨ids.length, n⟩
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

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
