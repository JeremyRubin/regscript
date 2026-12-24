import WalkExecMeteredReplay

/-! Concrete range witnesses for the work and dispatch totals.
  These are main bytes, after parsing and admission. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

example : MeteredRange [] 0 [0x50,2,5,0x50,1,2,0x5a,0,0x5b,0] 15 11 :=
  .loop (x := ⟨2,5,[0x50,1,2,0x5a,0,0x5b,0]⟩) (fees := fun _ => 4) (dispatches := fun _ => 3)
    (by decide) rfl (by decide)
    (fun _ _ => .loop (x := ⟨1,2,[0x5a,0]⟩) (fees := fun _ => 1) (dispatches := fun _ => 1)
      (by simp) rfl (by decide) (fun _ _ => .pair (.inl rfl) .nil) .nil) (.pair (.inr rfl) .nil)

private def perVisit (i : Nat) := if i = 0 then 1 else 2

/-- REPEAT visits ordinal zero, one and two. The empty false arm
  costs just the IF. The other two visits each execute RES1. The
  final RES2 is outside the loop. -/
example : MeteredRange [] 0 [0x50,2,6,0x53,0x30,2,0,0x5a,0,0x5b,0] 8 7 := by
  refine .loop (x := ⟨2,6,[0x53,0x30,2,0,0x5a,0,0x5b,0]⟩)
    (fees := perVisit) (dispatches := perVisit) (by decide) rfl (by decide) ?_
    (.pair (.inr rfl) .nil)
  intro i bound
  change i ≤ 2 at bound
  have parsed : BranchPrefix.Read ⟨2,0,[0x5a,0]⟩ [2,0,0x5a,0] :=
    ⟨⟨[0,0x5a,0], rfl, rfl⟩, by decide⟩
  have immediate : SourceOp.Immediate 0x30 := by unfold SourceOp.Immediate; decide
  have cases_ : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases cases_ with rfl | rfl | rfl
  · exact .branch (yes := false) (by decide) parsed immediate rfl .nil .nil
  all_goals
    exact .branch (yes := true) (by decide) parsed immediate rfl (.pair (.inl rfl) .nil) .nil

/-- An outer zero span skips RES1. The inner literal selects an
  empty arm and skips RES2. Return across both frames to RES1. -/
example : MeteredRange [] 0
    [0x53,0x20,2,6,0x5a,0,0x53,0x11,0,2,0x5b,0,0x5a,1] 3 3 := by
  have outer : BranchPrefix.Read ⟨2,6,[0x5a,0,0x53,0x11,0,2,0x5b,0,0x5a,1]⟩
      [2,6,0x5a,0,0x53,0x11,0,2,0x5b,0,0x5a,1] :=
    ⟨⟨[6,0x5a,0,0x53,0x11,0,2,0x5b,0,0x5a,1], rfl, rfl⟩, by decide⟩
  have inner : BranchPrefix.Read ⟨0,2,[0x5b,0]⟩ [0,2,0x5b,0] :=
    ⟨⟨[2,0x5b,0], rfl, rfl⟩, by decide⟩
  exact .branch (yes := false) (by decide) outer (by unfold SourceOp.Immediate; decide) rfl
    (.branch (yes := true) (by decide) inner (by unfold SourceOp.Immediate; decide) rfl .nil .nil)
    (.pair (.inl rfl) .nil)

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
