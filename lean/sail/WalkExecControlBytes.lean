import WalkExecSourceCompose

/-! Recognize control instructions and VERIFY by checking each
  encoded body once. No execution trace or selector results are input. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

variable {answers : Tests} {ids : List Nat} {depth : Nat}
  {bs : List UInt8} {op arg sel : UInt8}

def branchPrefix (sizes : List UInt8) : Option BranchPrefix := do
  let (left, rest) ← VM.readCompact sizes
  let (right, body) ← VM.readCompact rest
  guard (left+right ≤ body.length)
  return ⟨left, right, body⟩

theorem branchPrefix.read {x : BranchPrefix} (parsed : branchPrefix bs = some x) :
    x.Read bs := by
  unfold branchPrefix at parsed
  simp only [bind, Option.bind_eq_some_iff, Prod.exists, guard, pure] at parsed
  obtain ⟨left, rest, first, right, body, second, _, ok, result⟩ := parsed
  split at ok
  · cases result
    exact ⟨⟨rest, first, second⟩, by assumption⟩
  contradiction

def controlBytes : Nat → Nat → Nat → List UInt8 → Bool
  | _, _, _, [] => true
  | 0, _, _, _::_ => false
  | _+1, _, _, [_] => false
  | fuel+1, loops, depth, op::arg::rest =>
    if op = 0x50 then
      match readLoop (arg::rest) with
      | none => false
      | some x => decide (loops < 4) &&
          controlBytes fuel (loops+1) depth (x.rest.take x.width.toNat) &&
          controlBytes fuel loops depth (x.rest.drop x.width.toNat)
    else if op = 0x53 then
      match branchPrefix rest with
      | none => false
      | some x => decide (depth < 32) &&
          controlBytes fuel loops (depth+1) (x.arm true) &&
          controlBytes fuel loops (depth+1) (x.arm false) &&
          controlBytes fuel loops depth x.tail
    else if op = 0x52 then controlBytes fuel loops depth rest
    else false

/-- SUCCESS terminates the scan before a paid control range starts. -/
theorem controlBytes.marker (fuel loops depth : Nat) (op : UInt8)
    (marker : op = 0x5a ∨ op = 0x5b) (rest : Bytes) :
    controlBytes fuel loops depth (op::rest) = false := by
  rcases marker with rfl | rfl <;> cases fuel <;> cases rest <;> rfl

theorem controlBytes.sound {fuel : Nat}
    (ok : controlBytes fuel ids.length depth bs = true) :
    SourceRange answers ids depth bs := by
  induction fuel generalizing ids depth bs with
  | zero =>
    cases bs with
    | nil => exact .metered .nil
    | cons => contradiction
  | succ fuel ih =>
    match bs with
    | [] => exact .metered .nil
    | [_] => contradiction
    | op::arg::rest =>
      rw [controlBytes] at ok
      split at ok
      · subst op
        cases parsed : readLoop (arg::rest) with
        | none => rw [parsed] at ok; contradiction
        | some x =>
          simp only [parsed, Bool.and_eq_true, decide_eq_true_eq] at ok
          exact .loop ok.1.1 parsed (fun _ _ => ih ok.1.2) (ih ok.2)
      split at ok
      · subst op
        cases parsed : branchPrefix rest with
        | none => rw [parsed] at ok; contradiction
        | some x =>
          simp only [parsed, Bool.and_eq_true, decide_eq_true_eq] at ok
          exact .branch ok.1.1.1 (branchPrefix.read parsed)
            (fun yes => by cases yes; exact ih ok.1.2; exact ih ok.1.1.2) (ih ok.2)
      split at ok
      · subst op
        exact .verify (ih ok)
      contradiction

theorem SourceRange.ofBytes (ok : controlBytes bs.length 0 0 bs = true) :
    SourceRange answers [] 0 bs :=
  controlBytes.sound ok

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
