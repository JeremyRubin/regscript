import WalkExecMeteredReplay

/-! Concrete range witnesses for the work and dispatch totals.
  These are main bytes, after parsing and admission. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

example : MeteredRange (Tests.sources (fun _ => []) []) [] 0 [0x50,2,5,0x50,1,2,0x52,0x11,0x52,0x11] 22 11 :=
  .loop (x := ⟨2,5,[0x50,1,2,0x52,0x11,0x52,0x11]⟩) (fees := fun _ => 6) (dispatches := fun _ => 3)
    (by decide) rfl (by decide)
    (fun _ _ => .loop (x := ⟨1,2,[0x52,0x11]⟩) (fees := fun _ => 2) (dispatches := fun _ => 1)
      (by simp) rfl (by decide) (fun _ _ => .verify (fee := 1) rfl .nil) .nil) (.verify (fee := 1) rfl .nil)

private def steps (i : Nat) := if i = 0 then 1 else 2
private def fee (i : Nat) := if i = 0 then 1 else 3

/-- REPEAT visits ordinal zero, one and two. The empty false arm
  costs just the IF. The other two visits each execute VERIFY. The
  final VERIFY is outside the loop. -/
example : MeteredRange (Tests.sources (fun _ => []) []) [] 0 [0x50,2,6,0x53,0x30,2,0,0x52,0x11,0x52,0x11] 11 7 := by
  refine .loop (x := ⟨2,6,[0x53,0x30,2,0,0x52,0x11,0x52,0x11]⟩)
    (fees := fee) (dispatches := steps) (by decide) rfl (by decide) ?_
    (.verify (fee := 1) rfl .nil)
  intro i bound
  change i ≤ 2 at bound
  have parsed : BranchPrefix.Read ⟨2,0,[0x52,0x11]⟩ [2,0,0x52,0x11] :=
    ⟨⟨[0,0x52,0x11], rfl, rfl⟩, by decide⟩
  have cases_ : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases cases_ with rfl | rfl | rfl
  · exact .branch (yes := false) (by decide) parsed rfl .nil .nil
  all_goals
    exact .branch (yes := true) (by decide) parsed rfl (.verify (fee := 1) rfl .nil) .nil

/-- An outer zero span skips VERIFY. The inner literal selects an
  empty arm and skips VERIFY. Return across both frames to VERIFY. -/
example : MeteredRange (Tests.sources (fun _ => []) []) [] 0
    [0x53,0x20,2,6,0x52,0x11,0x53,0x11,0,2,0x52,0x11,0x52,0x11] 4 3 := by
  have outer : BranchPrefix.Read ⟨2,6,[0x52,0x11,0x53,0x11,0,2,0x52,0x11,0x52,0x11]⟩
      [2,6,0x52,0x11,0x53,0x11,0,2,0x52,0x11,0x52,0x11] :=
    ⟨⟨[6,0x52,0x11,0x53,0x11,0,2,0x52,0x11,0x52,0x11], rfl, rfl⟩, by decide⟩
  have inner : BranchPrefix.Read ⟨0,2,[0x52,0x11]⟩ [0,2,0x52,0x11] :=
    ⟨⟨[2,0x52,0x11], rfl, rfl⟩, by decide⟩
  exact .branch (yes := false) (by decide) outer rfl
    (.branch (yes := true) (by decide) inner rfl .nil .nil)
    (.verify (fee := 1) rfl .nil)

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
