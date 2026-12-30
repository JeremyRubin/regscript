import WalkExecControlBytes

/-! One eight-byte array with three elements. Every iteration
  tests both ordinal directions. The first false arm runs VERIFY,
  the second skips VERIFY. Finally test fixed age two. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

private def loopBytes : List UInt8 :=
  [0x53,0x46,0,2,0x52,0x11, 0x53,0x47,2,0,0x52,0x11]

private def fixedBytes : List UInt8 := [0x53,0x42,0,0]

private def bankExample : ReleaseControl.Directory :=
  ⟨⟨1,0,none⟩, [⟨0,3,1032,8,0⟩], 24, [], [0x50,2,12] ++ loopBytes ++ fixedBytes, (4,[]), [], []⟩

private def wire : List UInt8 := [1,0x88,0x10,3] ++ bankExample.main

example : preflightDecision wire ⟨0,17⟩ = .inr bankExample := by decide +kernel

private theorem oneVisit (i : Nat) (bound : i ≤ 2) :
    MeteredRange (initialTest bankExample) [i] 0 loopBytes 4 3 := by
  have first : BranchPrefix.Read ⟨0,2,[0x52,0x11,0x53,0x47,2,0,0x52,0x11]⟩
      [0,2,0x52,0x11,0x53,0x47,2,0,0x52,0x11] :=
    ⟨⟨[2,0x52,0x11,0x53,0x47,2,0,0x52,0x11], rfl, rfl⟩, by decide⟩
  have second : BranchPrefix.Read ⟨2,0,[0x52,0x11]⟩ [2,0,0x52,0x11] :=
    ⟨⟨[0,0x52,0x11], rfl, rfl⟩, by decide⟩
  have results : (initialTest bankExample).branch 0x46 (some i) = some false ∧
      (initialTest bankExample).branch 0x47 (some i) = some false := by
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;> decide +kernel
  exact .branch (yes := false) (by decide) first results.1 (.verify (fee := 1) rfl .nil)
    (.branch (yes := false) (by decide) second results.2 .nil .nil)

example : MeteredRange (initialTest bankExample) [] 0 bankExample.main 16 11 := by
  have last : BranchPrefix.Read ⟨0,0,[]⟩ [0,0] := ⟨⟨[0], rfl, rfl⟩, by decide⟩
  exact .loop (x := ⟨2,12,loopBytes ++ fixedBytes⟩) (fees := fun _ => 4) (dispatches := fun _ => 3)
    (by decide) rfl (by decide) oneVisit (.branch (yes := false) (by decide) last rfl .nil .nil)

example : (initialTest bankExample).branch 0x46 none = none ∧
    (initialTest bankExample).branch 0x47 (some 3) = none ∧ (initialTest bankExample).branch 0x43 none = none := by
  decide +kernel

private def truncatedBank : ReleaseControl.Directory :=
  {bankExample with main := [0x50,4,4,0x53,0x46,0,0]}

example : preflightDecision ([1,0x88,0x10,3] ++ truncatedBank.main) ⟨0,20⟩ =
    .inr truncatedBank := by decide +kernel

private theorem emptyIf : BranchPrefix.Read ⟨0,0,[]⟩ [0,0] :=
  ⟨⟨[0], rfl, rfl⟩, by decide⟩

/-- Age three is missing. The witness stops before the fifth visit. -/
example : RejectedRange (initialTest truncatedBank) [] 0 truncatedBank.main := by
  refine .visit (x := ⟨4,4,[0x53,0x46,0,0]⟩) (bad := 3)
    (fees := fun _ => 1) (dispatches := fun _ => 1)
    (by decide) rfl (by decide) (by decide) ?_ (.invalid (by decide) emptyIf rfl)
  intro i bound
  refine .branch (yes := false) (by decide) emptyIf ?_ .nil .nil
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;> decide +kernel

private def afterLoop : ReleaseControl.Directory :=
  {bankExample with main := [0x50,0,2,0x52,0x11,0x53,0x46,0,0]}

example : preflightDecision ([1,0x88,0x10,3] ++ afterLoop.main) ⟨0,20⟩ =
    .inr afterLoop := by decide +kernel

/-- The last ordinal byte is still zero. The loop is inactive, so
    the mode-six read cannot resolve to the newest array element. -/
example : RejectedRange (initialTest afterLoop) [] 0 afterLoop.main := by
  exact .loopTail (x := ⟨0,2,[0x52,0x11,0x53,0x46,0,0]⟩)
    (fees := fun _ => 2) (dispatches := fun _ => 1) (by decide) rfl (by decide)
    (fun _ _ => .verify (fee := 1) rfl .nil) (.invalid (by decide) emptyIf rfl)

/-- A zero-width loop is framed, but execution rejects it. -/
example : RejectedRange (initialTest bankExample) [] 0 [0x50,255,0] :=
  .emptyLoop (x := ⟨255,0,[]⟩) rfl rfl

example : SourceRange (initialTest bankExample) [] 0 bankExample.main :=
  .ofBytes (by decide +kernel)

example : SourceRange (initialTest afterLoop) [] 0 afterLoop.main :=
  .ofBytes (by decide +kernel)

/-- Four 256-visit loops would execute VERIFY 2^32
    times given unlimited work. Check the fourteen bytes directly. -/
private def nested : ReleaseControl.Directory :=
  {bankExample with main :=
    [0x50,255,11, 0x50,255,8, 0x50,255,5, 0x50,255,2, 0x52,0x11]}

example : preflightDecision ([1,0x88,0x10,3] ++ nested.main) ⟨0,20⟩ =
    .inr nested := by decide +kernel

example : SourceRange (initialTest nested) [] 0 nested.main :=
  .ofBytes (by decide +kernel)

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
