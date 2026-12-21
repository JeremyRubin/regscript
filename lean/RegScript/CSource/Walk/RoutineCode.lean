import RegScript.CSource.Dispatch.Generator
import RegScript.CSource.Walk.Scan
import RegScript.CSource.Walk.Call

namespace RegScript.CSource
open Clang
open RestrictedC.Verifier.Batch

set_option maxRecDepth 16384

theorem BatchCode.generated (p : RestrictedC.Verifier.Program) (i : Fin programs.length)
    (atIndex : programs.get i = p) : p ∈ Release.generators := by
  have here : p ∈ programs := atIndex ▸ List.get_mem programs i
  simp only [Release.generators, List.mem_append, here, or_true, true_or]

namespace RoutineScan

private theorem generated : scanDequeRoutine ∈ Release.generators :=
  BatchCode.generated _ ⟨4,by decide⟩ rfl

def code := Dispatch.selectedTree scanDequeRoutine generated

theorem selected_plan : decode code.val = some plan := by
  rw [(Dispatch.generator_iff generated _).mp code.property]
  cases Release.layout.val <;> exact round_trip

def selected := (decode code.val).get (Option.isSome_of_eq_some selected_plan)

theorem selected_eq : selected = plan := Option.get_of_eq_some _ selected_plan

end RoutineScan

namespace RoutineCall

private theorem generated : callDequeRoutine ∈ Release.generators :=
  BatchCode.generated _ ⟨0,by decide⟩ rfl

def code := Dispatch.selectedTree callDequeRoutine generated

theorem selected_plan : decode code.val = some plan := by
  rw [(Dispatch.generator_iff generated _).mp code.property]
  cases Release.layout.val <;> exact round_trip

def selected := (decode code.val).get (Option.isSome_of_eq_some selected_plan)

theorem selected_eq : selected = plan := Option.get_of_eq_some _ selected_plan

end RoutineCall
end RegScript.CSource
