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
def scanBytes (d : Directory) (definition : Option Nat) : Nat → Depth → Bytes → optParam FrameReader frame → Status
  | _, _, [], _ => .complete
  | 0, _, _::_, _ => .invalid
  | fuel+1, depth, header::tail, reader =>
    match reader d definition depth.loops header tail with
    | none => .invalid
    | some (.ordinary .success) => .marker
    | some (.special _ rest) | some (.ordinary (.op _ rest)) =>
      scanBytes d definition fuel depth rest reader
    | some (.ordinary (.loop _ body rest)) =>
      if depth.loops ≥ RoutineDepth.repeatLimit then .invalid else
      match scanBytes d definition fuel {depth with loops := depth.loops+1} body reader with
      | .complete => scanBytes d definition fuel depth rest reader
      | other => other
    | some (.ordinary (.branch _ _ yes no rest)) =>
      if depth.branches ≥ RoutineDepth.conditionalLimit then .invalid else
      let inner := {depth with branches := depth.branches+1}
      match scanBytes d definition fuel inner yes reader with
      | .complete => match scanBytes d definition fuel inner no reader with
        | .complete => scanBytes d definition fuel depth rest reader
        | other => other
      | other => other

/-- Discarding decoded instructions and offsets during preflight preserves
all three outcomes, including malformed bytes after a marker. -/
theorem scanBytes_eq (d : Directory) (definition : Option Nat) (fuel : Nat) (depth : Depth)
    (off : Nat) (wire : Bytes) (rev : List Instr) (reader : FrameReader := frame) :
    scanBytes d definition fuel depth wire reader = (scanRange d definition fuel off depth wire rev reader).status := by
  induction fuel generalizing off depth wire rev with
  | zero => cases wire <;> rfl
  | succ fuel ih =>
    cases wire with
    | nil => rfl
    | cons h bs =>
      simp only [scanBytes, scanRange]
      cases head : reader d definition depth.loops h bs with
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
              cases scanRange d definition fuel (off+3) {depth with loops := depth.loops+1} body [] reader with
              | invalid | success => rfl
              | code body => apply ih
          | branch cond n yes no rest =>
            by_cases limit : depth.branches ≥ RoutineDepth.conditionalLimit
            · simp [limit, Parsed.status]
            · simp only [limit, if_false]
              let inner := {depth with branches := depth.branches+1}
              rw [ih inner (off+n) yes []]
              cases scanRange d definition fuel (off+n) inner yes [] reader with
              | invalid | success => rfl
              | code left =>
                simp only [Parsed.status]
                rw [ih inner (off+n+yes.length) no []]
                cases scanRange d definition fuel (off+n+yes.length) inner no [] reader with
                | invalid | success => rfl
                | code right => apply ih

end RegScript.ReleaseControl
