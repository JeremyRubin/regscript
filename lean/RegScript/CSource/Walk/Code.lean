import RegScript.CSource.Dispatch.Generator
import RegScript.CSource.Walk.Driver
import RegScript.CSource.Walk.Inverse

namespace RegScript.CSource.Walk
open Clang
open RestrictedC.Verifier.Walk (programs startWalk walkStep walk)

set_option maxRecDepth 16384

theorem generated (p : RestrictedC.Verifier.Program) (i : Fin programs.length)
    (atIndex : programs.get i = p) : p ∈ Release.generators := by
  have here : p ∈ programs := atIndex ▸ List.get_mem programs i
  simp only [Release.generators, List.mem_append, here, or_true, true_or]

private theorem start_mem : startWalk ∈ Release.generators := generated startWalk ⟨9,by decide⟩ rfl
private theorem step_mem : walkStep ∈ Release.generators := generated walkStep ⟨10,by decide⟩ rfl
private theorem driver_mem : walk ∈ Release.generators := generated walk ⟨11,by decide⟩ rfl

def startCode := Dispatch.selectedTree startWalk start_mem
def stepCode := Dispatch.selectedTree walkStep step_mem
def loopCode := Dispatch.selectedTree walk driver_mem

theorem start_release_iff (tree : Tree) :
    decodeStart tree = some Driver.startBody ↔ Clang.read tree = Dispatch.lookup "start_walk" :=
  (decodeHandler.unique initial_eq).trans (Dispatch.generator_iff start_mem tree).symm

theorem step_release_iff (tree : Tree) :
    decodeStep tree = some Step.body ↔ Clang.read tree = Dispatch.lookup "rs_walk_step" :=
  (decodeHandler.unique body_eq).trans (Dispatch.generator_iff step_mem tree).symm

theorem driver_release_iff (tree : Tree) :
    decodeDriver tree = some Driver.driver ↔ Clang.read tree = Dispatch.lookup "walk" :=
  (decodeHandler.unique driver_eq).trans (Dispatch.generator_iff driver_mem tree).symm

theorem start_selected : decodeStart startCode.val = some Driver.startBody :=
  (start_release_iff _).mpr startCode.property

theorem step_selected : decodeStep stepCode.val = some Step.body :=
  (step_release_iff _).mpr stepCode.property

theorem driver_selected : decodeDriver loopCode.val = some Driver.driver :=
  (driver_release_iff _).mpr loopCode.property

def initial := (decodeStart startCode.val).get (Option.isSome_of_eq_some start_selected)
def driver := (decodeDriver loopCode.val).get (Option.isSome_of_eq_some driver_selected)

theorem initial_code : initial = Driver.startBody := Option.get_of_eq_some _ start_selected
theorem driver_code : driver = Driver.driver := Option.get_of_eq_some _ driver_selected

end RegScript.CSource.Walk
