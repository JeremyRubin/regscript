import WalkExecSourceRange

/-! Construct range witnesses from the structure of the program.
  A loop either completes all visits or has a first failing visit. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

variable {answers : Tests} {ids : List Nat} {depth : Nat}
  {bs : List UInt8} {op arg sel : UInt8}

theorem SourceRange.pair (kind : IsReserved op) (tail : SourceRange answers ids depth bs) :
    SourceRange answers ids depth (op::arg::bs) := by
  cases tail with
  | metered paid => exact .metered (.pair kind paid)
  | rejected bad => exact .rejected (.pair kind bad)

theorem SourceRange.verify (tail : SourceRange answers ids depth bs) :
    SourceRange answers ids depth (0x52::sel::bs) := by
  cases paid : answers.verify sel ids.head? with
  | none => exact .rejected (.verifyFailed paid)
  | some fee =>
    cases tail with
    | rejected bad => exact .rejected (.verifyTail paid bad)
    | metered rest => exact .metered (.verify paid rest)

theorem SourceRange.branch {x : BranchPrefix} (room : depth < 32) (read : x.Read bs)
    (arms : ∀ yes, SourceRange answers ids (depth+1) (x.arm yes))
    (tail : SourceRange answers ids depth x.tail) :
    SourceRange answers ids depth (0x53::sel::bs) := by
  cases selected : answers.branch sel ids.head? with
  | none => exact .rejected (.invalid room read selected)
  | some yes =>
    cases arms yes with
    | rejected bad => exact .rejected (.arm room read selected bad)
    | metered body =>
      cases tail with
      | rejected bad => exact .rejected (.branchTail room read selected body bad)
      | metered rest => exact .metered (.branch room read selected body rest)

theorem SourceRange.loop {x : Prefix} (room : ids.length < 4) (parsed : readLoop bs = some x)
    (body : ∀ i, i ≤ x.last.toNat →
      SourceRange answers (i::ids) depth (x.rest.take x.width.toNat))
    (tail : SourceRange answers ids depth (x.rest.drop x.width.toNat)) :
    SourceRange answers ids depth (0x50::bs) := by
  by_cases empty : x.width.toNat = 0
  · exact .rejected (.emptyLoop parsed empty)
  have visits (n : Nat) (bound : n ≤ x.last.toNat+1) :
      RejectedRange answers ids depth (0x50::bs) ∨
      ∃ fees dispatches : Nat → Nat, ∀ i, i < n →
        MeteredRange answers (i::ids) depth (x.rest.take x.width.toNat) (fees i) (dispatches i) := by
    induction n with
    | zero => exact .inr ⟨fun _ => 0, fun _ => 0, fun i lt => by omega⟩
    | succ n ih =>
      rcases ih (by omega) with bad | ⟨fees, dispatches, earlier⟩
      · exact .inl bad
      have le : n ≤ x.last.toNat := by omega
      cases body n le with
      | rejected bad => exact .inl (.visit room parsed empty le earlier bad)
      | @metered cost ticks paid =>
        refine .inr ⟨fun i => if i = n then cost else fees i,
          fun i => if i = n then ticks else dispatches i, ?_⟩
        intro i lt
        by_cases eq : i = n
        · simpa only [eq, ↓reduceIte] using paid
        simpa only [if_neg eq] using earlier i (by omega)
  rcases visits _ (Nat.le_refl _) with bad | ⟨fees, dispatches, valid⟩
  · exact .rejected bad
  have each := fun i (le : i ≤ x.last.toNat) => valid i (Nat.lt_succ_of_le le)
  cases tail with
  | metered rest => exact .metered (.loop room parsed empty each rest)
  | rejected bad => exact .rejected (.loopTail room parsed empty each bad)

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
