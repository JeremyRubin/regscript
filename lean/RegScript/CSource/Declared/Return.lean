import RegScript.CSource.Declared.Plan
import RegScript.CSource.Public.Control

namespace RegScript.CSource.Declared
open Witness.Check PooledEntry

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Public

def response (s : Frame) : Option Receipt → Bool × Receipt
  | none => (false,s.output.getD {})
  | some r => (true,r)

private def finalState (s : Frame) (finish : Bool) (r : Option Receipt) : Frame :=
  {s with machine := r, valid := some r.isSome, finish := some finish}

/-- The success receipt remains available for comparison even when
the caller supplied a null result. The caller ignores it in that case. -/
def complete (rest : List Tree) (args : Parameters) (s : Frame)
    (finish : Bool) (r : Option Receipt) : Option (Bool × Receipt) :=
  match statements args (finalState s finish r) rest with
  | .done (.returned ok t) =>
    some (ok,t.output.getD (if ok then t.machine.getD {} else {}))
  | _ => none

/-- Check all of the remaining statements, including the finalizer
test and the optional result store. On failure the earlier stores
are preserved even for arbitrary caller contents. -/
theorem exit_state (args : Parameters) (s : Frame) (finish : Bool) (r : Option Receipt) :
    let t := finalState s finish r
    statements args t driver.epilogue =
      .done (match r with
        | none => .returned false t
        | some receipt => if finish then
            .returned true {t with output := t.output.map fun _ => receipt}
          else .returned false t) := by
  obtain ⟨ticks,out,rcpt,ok,cleared,m,valid,reply⟩ := s
  cases out <;> cases r <;> cases finish <;> rfl

theorem complete_eq (args : Parameters) (s : Frame) (finish : Bool) (r : Option Receipt) :
    complete driver.epilogue args s finish r =
      some (response s (if finish then r else none)) := by
  rw [complete, exit_state]
  obtain ⟨ticks,out,rcpt,ok,cleared,m,valid,reply⟩ := s
  cases out <;> cases r <;> cases finish <;> rfl

end RegScript.CSource.Declared
