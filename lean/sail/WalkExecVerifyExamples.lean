import WalkExecControlBytes

/-! Full wire examples for successful and rejected VERIFY instructions.
  The first visit verifies literal one. All later visits verify the ordinal. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

private def verifyBody : List UInt8 := [0x53,0x30,2,2, 0x52,0x30, 0x52,0x11]

private def verifyLoop : ReleaseControl.Directory :=
  ⟨⟨0,0,none⟩, [], 0, [], [0x50,255,8] ++ verifyBody, (1,[]), [], []⟩

example : preflightDecision (0::verifyLoop.main) ⟨0,770⟩ = .inr verifyLoop := by decide +kernel

example : SourceRange (initialTest verifyLoop) [] 0 verifyLoop.main :=
  .ofBytes (by decide +kernel)

private theorem verifyVisit (i : Nat) (le : i ≤ 255) :
    MeteredRange (initialTest verifyLoop) [i] 0 verifyBody 3 2 := by
  have read : BranchPrefix.Read ⟨2,2,[0x52,0x30,0x52,0x11]⟩ [2,2,0x52,0x30,0x52,0x11] :=
    ⟨⟨[2,0x52,0x30,0x52,0x11], rfl, rfl⟩, by decide⟩
  by_cases zero : i = 0
  · subst i
    exact .branch (yes := false) (by decide) read rfl (.verify (fee := 1) rfl .nil) .nil
  have diff : (i.toUInt8 == 0) = false := by
    apply beq_eq_false_iff_ne.mpr
    intro eq
    have h := congrArg UInt8.toNat eq
    change i % 256 = 0 at h
    omega
  have yes : (initialTest verifyLoop).branch 0x30 (some i) = some true := by
    change some ([i.toUInt8].any (· != 0)) = _
    simp [bne, diff]
  have good : (initialTest verifyLoop).verify 0x30 (some i) = some 1 := by
    change verifyCost (some [i.toUInt8]) = _
    simp only [verifyCost, bind, Option.bind_some, ReleaseWords.truth, List.all_cons, diff]
    simp [VM.units]
  exact .branch (yes := true) (by decide) read yes (.verify (fee := 1) good .nil) .nil

example : MeteredRange (initialTest verifyLoop) [] 0 verifyLoop.main 770 513 :=
  .loop (x := ⟨255,8,verifyBody⟩) (fees := fun _ => 3) (dispatches := fun _ => 2)
    (by decide) rfl (by decide) verifyVisit .nil

/-- Literal one continues, but zero does not. The suffix needs no
    execution witness. -/
example : RejectedRange (initialTest verifyLoop) [] 0 [0x52,0x11,0x52,0x10,0x52,0x11] :=
  .verifyTail (fee := 1) rfl (.verifyFailed rfl)

example : RejectedRange (initialTest verifyLoop) [] 0 [0x52,0x30] := .verifyFailed rfl

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
