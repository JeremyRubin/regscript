import RegScript.CSource.Frame.BranchProof
import RegScript.CSource.Walk.Code

namespace RegScript.CSource.FrameBranch
open RestrictedC.Verifier.Walk (enterBranch)
open Clang

/-- Use the same word ABI for both guards, both offsets and the
condition and stores. Selection also checks the helper's name. -/
theorem selected : (Dispatch.lookup "enter_branch").bind IR.read =
    some (IR.code Release.layout.val) := by
  have generated := Walk.generated enterBranch ⟨6,by decide⟩ rfl
  have same : Clang.read (enterBranch.tree false Release.layout.val) = Dispatch.lookup "enter_branch" :=
    (Dispatch.generator_iff generated _).mpr rfl
  rw [← same, IR.round_trip]

def code := ((Dispatch.lookup "enter_branch").bind IR.read).get (Option.isSome_of_eq_some selected)

theorem code_eq : code = IR.code Release.layout.val := Option.get_of_eq_some _ selected

end RegScript.CSource.FrameBranch
