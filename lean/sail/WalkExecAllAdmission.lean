import WalkExecAllRange
import WalkExecAllInherited
import WalkExecTarget
import BatchInvokeGuard

/-! Relate the live return-stack height and the interpreter's remaining invocation fuel. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl

variable {svc : Link.Services} {m : Model} {s : Cpu} {st : State}
  {effects : ReleaseControl.Effects State} {dir : ReleaseControl.Directory}
  {defs : List Routine} {defn : Routine} {program wire : Bytes}
  {fee id first n count : Nat} {ids : List Nat} {ifs : Nat}

private theorem compiledCount {rows : List (Nat × Bytes)}
    (compiled : rows.mapM (routineUsing Extensions.reader dir) = some defs) :
    defs.length = rows.length := by
  induction rows generalizing defs with
  | nil => cases compiled; rfl
  | cons row rows ih =>
    rw [List.mapM_cons] at compiled
    simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at compiled
    obtain ⟨_, _, _, more, rfl⟩ := compiled
    exact congrArg Nat.succ (ih more)

theorem routineCount (parsed : ReleaseDirectory.parse program = some (dir, fee))
    (ready : definitionsUsing Extensions.reader dir = some (.ready defs)) :
    defs.length = dir.routines.length := by
  have count := compiledCount ((ready_iff Extensions.reader dir _ defs).mp ready)
  rwa [List.length_zip, (NanoBase.DirectorySpans.facts parsed).starts, Nat.min_self] at count

/-- Admission consumes one unit of call depth. The parent's remaining
    fuel is available again when the next sibling is entered. -/
theorem invoke_admission (found : defs[id]? = some defn)
    (effects : ReleaseControl.Effects State) (n count : Nat) (ids : List Nat) (ifs : Nat)
    (st : State) :
    invokeFuel effects defs (count-n) ids ifs id st =
      if Batch.admitted n count ⟨ids.length,ifs⟩ defn.peak then
        execList (effects.callee id) (invokeFuel effects defs (count-(n+1))) ids ifs st defn.code
      else none := by
  by_cases valid : n < count
  · rw [show count-n = count-(n+1)+1 by omega, invokeFuel, found]
    simp only [bind, Option.bind_some, guard, Batch.admitted, valid, true_and]
    split <;> rfl
  rw [Nat.sub_eq_zero_of_le (by omega : count ≤ n), invokeFuel,
    if_neg (fun ok => valid ok.1)]

theorem invoke_start (parsed : ReleaseDirectory.parse program = some (dir, fee))
    (ready : definitionsUsing Extensions.reader dir = some (.ready defs)) :
    ReleaseControl.invoke effects defs = invokeFuel effects defs (dir.routines.length-0) := by
  rw [ReleaseControl.invoke, routineCount parsed ready, Nat.sub_zero]

/-- The body starts at local depth zero. Inherited ordinals and IF
    depth are carried in its root scope. Service calls and failures use
    the same linked image and machine as the caller. -/
def Model.routine (m : Model) (effects : ReleaseControl.Effects State)
    (defs : List Routine) (n id first : Nat) (live : Scope → Nat → Bytes → State → Cpu → Prop) :
    Model :=
  {m with
    definition := some first
    effects := effects.callee id
    invoke := invokeFuel effects defs (m.dir.routines.length-(n+1))
    live := live}

theorem Steps.activate {live : Scope → Nat → Bytes → State → Cpu → Prop}
    (rules : Steps svc (m.routine effects defs n id first live))
    (found : defs[id]? = some defn)
    (compiled : routineUsing Extensions.reader m.dir (first,wire) = some defn)
    (admitted : Batch.admitted n m.dir.routines.length ⟨ids.length,ifs⟩ defn.peak)
    (entry : live (.root ids ifs) 0 wire st s) :
    ServiceRun svc m s (invokeFuel effects defs (m.dir.routines.length-n) ids ifs id st)
      (live (.root ids ifs) wire.length []) := by
  rw [invoke_admission found, if_pos admitted]
  unfold routineUsing at compiled
  cases scan : ReleaseControl.scan m.dir (some first) wire Extensions.reader with
  | invalid | success => rw [scan] at compiled; contradiction
  | code code =>
    rw [scan] at compiled
    cases compiled
    exact rules.scanned (k := .root ids ifs) (d := ⟨ids.length, ifs⟩)
      (inheritedCode scan admitted.2) rfl entry

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
