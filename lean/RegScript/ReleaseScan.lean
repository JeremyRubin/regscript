import RegScript.ReleaseControl

namespace RegScript.ReleaseControl

inductive Status where
  | invalid | marker | complete
deriving DecidableEq, Repr

def Parsed.status : Parsed → Status
  | .invalid => .invalid
  | .success => .marker
  | .code _ => .complete

/-- Preflight directly over bounded reader ranges. An ordinary instruction
only advances its cursor. At a framed body the terminal status decides whether
to resume the enclosing range, independent of the unexecuted branch or count. -/
def scanBytes (d : Directory) (definition : Bool) : Nat → Depth → Bytes → Status
  | _, _, [] => .complete
  | 0, _, _::_ => .invalid
  | fuel+1, depth, header::tail =>
    match frame d definition depth.loops header tail with
    | none => .invalid
    | some (.ordinary .success) => if definition then .invalid else .marker
    | some (.special _ rest) | some (.ordinary (.op _ rest)) =>
      scanBytes d definition fuel depth rest
    | some (.ordinary (.loop _ body rest)) =>
      if depth.loops ≥ RoutineDepth.repeatLimit then .invalid else
      match scanBytes d definition fuel {depth with loops := depth.loops+1} body with
      | .complete => scanBytes d definition fuel depth rest
      | other => other
    | some (.ordinary (.branch _ _ yes no rest)) =>
      if depth.branches ≥ RoutineDepth.conditionalLimit then .invalid else
      let inner := {depth with branches := depth.branches+1}
      match scanBytes d definition fuel inner yes with
      | .complete => match scanBytes d definition fuel inner no with
        | .complete => scanBytes d definition fuel depth rest
        | other => other
      | other => other

/-- Discarding decoded instructions and offsets during preflight preserves
all three outcomes, including malformed bytes after a marker. -/
theorem scanBytes_eq (d : Directory) (definition : Bool) (fuel : Nat) (depth : Depth)
    (off : Nat) (wire : Bytes) (rev : List Instr) :
    scanBytes d definition fuel depth wire = (scanRange d definition fuel off depth wire rev).status := by
  induction fuel generalizing off depth wire rev with
  | zero => cases wire <;> rfl
  | succ fuel ih =>
    cases wire with
    | nil => rfl
    | cons h bs =>
      simp only [scanBytes, scanRange]
      cases head : frame d definition depth.loops h bs with
      | none => rfl
      | some f =>
        cases f with
        | special a rest => apply ih
        | ordinary f =>
          cases f with
          | success => cases definition <;> rfl
          | op args rest => apply ih
          | loop last body rest =>
            by_cases limit : depth.loops ≥ RoutineDepth.repeatLimit
            · simp [limit, Parsed.status]
            · simp only [limit, if_false]
              rw [ih _ (off+3) body []]
              cases scanRange d definition fuel (off+3) {depth with loops := depth.loops+1} body [] with
              | invalid | success => rfl
              | code body => apply ih
          | branch cond n yes no rest =>
            by_cases limit : depth.branches ≥ RoutineDepth.conditionalLimit
            · simp [limit, Parsed.status]
            · simp only [limit, if_false]
              let inner := {depth with branches := depth.branches+1}
              rw [ih inner (off+n) yes []]
              cases scanRange d definition fuel (off+n) inner yes [] with
              | invalid | success => rfl
              | code left =>
                simp only [Parsed.status]
                rw [ih inner (off+n+yes.length) no []]
                cases scanRange d definition fuel (off+n+yes.length) inner no [] with
                | invalid | success => rfl
                | code right => apply ih

end RegScript.ReleaseControl
