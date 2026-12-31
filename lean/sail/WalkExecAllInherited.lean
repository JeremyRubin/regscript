import RegScript.CSource.Physical.ActiveHeader
import RegScript.ReleaseRoutineDepth
import BatchInvokeGuard

/-! Inherited loop and IF depths affect admission, but cannot
  change any instruction of a successfully scanned routine. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseControl

private theorem scanSame {dir : ReleaseControl.Directory} {first fuel pos : Nat}
    {base other : Depth} {bs : ReleaseBatch.Bytes} {rev left right : List Instr}
    (a : scanRange dir (some first) fuel pos base bs rev Extensions.reader = .code left)
    (b : scanRange dir (some first) fuel pos other bs rev Extensions.reader = .code right) : left = right := by
  induction fuel generalizing pos base other bs rev left right with
  | zero =>
    cases bs with
    | nil => cases a; cases b; rfl
    | cons => cases a
  | succ fuel ih =>
    cases bs with
    | nil => cases a; cases b; rfl
    | cons h tail =>
      simp only [scanRange, FrameGrammar.inherited (read := Extensions.reader) dir first other.loops base.loops] at a b
      cases read : Extensions.reader dir (some first) base.loops h tail with
      | none => rw [read] at a; cases a
      | some f =>
        rw [read] at a b
        cases f with
        | special => exact ih a b
        | ordinary f =>
          cases f with
          | success => cases a
          | op => exact ih a b
          | loop last body rest =>
            dsimp only at a b
            split at a
            · cases a
            split at b
            · cases b
            split at a
            case h_2 => rename_i bad; exact False.elim (bad _ a)
            rename_i l
            split at b
            case h_2 => rename_i bad; exact False.elim (bad _ b)
            rename_i r
            cases ih l r
            exact ih a b
          | branch cond size yes no rest =>
            dsimp only at a b
            split at a
            · cases a
            split at b
            · cases b
            split at a
            case h_2 => rename_i bad; exact False.elim (bad _ a)
            rename_i l
            split at b
            case h_2 => rename_i bad; exact False.elim (bad _ b)
            rename_i r
            cases ih l r
            split at a
            case h_2 => rename_i bad; exact False.elim (bad _ a)
            rename_i l
            split at b
            case h_2 => rename_i bad; exact False.elim (bad _ b)
            rename_i r
            cases ih l r
            exact ih a b

theorem inheritedCode {dir : ReleaseControl.Directory} {first : Nat} {wire : ReleaseBatch.Bytes}
    {code : List Instr} {base : Depth}
    (parsed : ReleaseControl.scan dir (some first) wire Extensions.reader = .code code)
    (room : let peak := RoutineDepth.bounds (traceList ⟨0,0⟩ code)
            peak.loops+base.loops ≤ RoutineDepth.repeatLimit ∧
            peak.branches+base.branches ≤ RoutineDepth.conditionalLimit) :
    scanRange dir (some first) wire.length 0 base wire [] Extensions.reader = .code code := by
  dsimp only at room
  have checked := (inherited_scan dir first wire code parsed base (by omega) (by omega)).mp room
  rw [scanBytes_eq _ _ _ _ 0 _ [] Extensions.reader] at checked
  cases res : scanRange dir (some first) wire.length 0 base wire [] Extensions.reader with
  | invalid | success => rw [res] at checked; cases checked
  | code other => exact congrArg Parsed.code (scanSame res parsed)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
