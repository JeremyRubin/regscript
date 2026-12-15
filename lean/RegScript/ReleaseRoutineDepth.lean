import RegScript.ReleaseRoutineScan

namespace RegScript.ReleaseControl

def Depth.shift (base localDepth : Depth) : Depth :=
  ⟨base.loops+localDepth.loops, base.branches+localDepth.branches⟩

def room (base loc : Depth) : Prop :=
  base.loops+loc.loops ≤ RoutineDepth.repeatLimit ∧
  base.branches+loc.branches ≤ RoutineDepth.conditionalLimit

def fits (base depth : Depth) (code : List Instr) : Prop :=
  ∀ p ∈ traceList depth code, room base p

theorem trace_append (depth : Depth) (a b : List Instr) :
    traceList depth (a++b) = traceList depth a ++ traceList depth b := by
  induction a with
  | nil => rfl
  | cons i rest ih => simp [traceList, ih, List.append_assoc]

private theorem fits_append (base depth : Depth) (a b : List Instr) :
    fits base depth (a++b) ↔ fits base depth a ∧ fits base depth b := by
  unfold fits
  rw [trace_append]
  simp [or_imp, forall_and]

theorem frame_definition_depth (d : Directory) (a b : Nat) (h : UInt8) (bs : Bytes) :
    frame d true a h bs = frame d true b h bs := by
  unfold frame
  by_cases family : h.toNat / 16 != 11
  · simp [family]
  · cases bs with
    | nil => simp [family]
    | cons k tail =>
      by_cases batch : k.toNat = 0x3e <;> simp [family, batch, guard, failure]

private theorem fits_atom (base depth : Depth) (rev : List Instr) (off : Nat) (a : Atom) :
    fits base depth (.atom off a::rev).reverse ↔ fits base depth rev.reverse := by
  rw [List.reverse_cons, fits_append]
  simp [fits, traceList, traceInstr]

private theorem fits_loop (base depth : Depth) (rev body : List Instr) (last : UInt8) (size : Nat) :
    let inner := {depth with loops := depth.loops+1}
    fits base depth (.loop last size body::rev).reverse ↔
      fits base depth rev.reverse ∧ room base inner ∧ fits base inner body := by
  rw [List.reverse_cons, fits_append]
  simp [fits, traceList, traceInstr, or_imp, forall_and]

private theorem fits_branch (base depth : Depth) (rev yes no : List Instr) (cond : UInt8) :
    let inner := {depth with branches := depth.branches+1}
    fits base depth (.branch cond yes no::rev).reverse ↔
      fits base depth rev.reverse ∧ room base inner ∧ fits base inner yes ∧ fits base inner no := by
  rw [List.reverse_cons, fits_append]
  simp [fits, traceList, traceInstr, or_imp, forall_and]

private theorem fits_nil (base depth : Depth) : fits base depth [] := by simp [fits, traceList]

/-- A callee's lexical peaks accept an inherited caller depth exactly when a
fresh preflight at that depth can enter every frame of the definition. -/
theorem shifted_scan (d : Directory) (base : Depth) (fuel pos : Nat) (depth : Depth)
    (wire : Bytes) (rev code : List Instr)
    (parsed : scanRange d true fuel pos depth wire rev = .code code) (live : room base depth) :
    fits base depth code ↔ fits base depth rev.reverse ∧
      scanBytes d true fuel (Depth.shift base depth) wire = .complete := by
  induction fuel generalizing pos depth wire rev code with
  | zero =>
    cases wire with
    | nil => cases parsed; simp [scanBytes]
    | cons => cases parsed
  | succ fuel ih =>
    cases wire with
    | nil => cases parsed; simp [scanBytes]
    | cons h tail =>
      simp only [scanRange] at parsed
      simp only [scanBytes, frame_definition_depth d (Depth.shift base depth).loops depth.loops]
      cases read : frame d true depth.loops h tail with
      | none => rw [read] at parsed; cases parsed
      | some f =>
        rw [read] at parsed
        cases f with
        | special a rest =>
          rw [ih _ _ _ _ _ parsed live, fits_atom]
        | ordinary f =>
          cases f with
          | success => cases parsed
          | op args rest => rw [ih _ _ _ _ _ parsed live, fits_atom]
          | loop last body rest =>
            dsimp only at parsed
            split at parsed
            · cases parsed
            · let inner := {depth with loops := depth.loops+1}
              cases sub : scanRange d true fuel (pos+3) inner body [] with
              | invalid | success => rw [show {depth with loops := depth.loops+1} = inner from rfl, sub] at parsed; cases parsed
              | code subcode =>
                rw [show {depth with loops := depth.loops+1} = inner from rfl, sub] at parsed
                have entry := fits_loop base depth rev subcode last body.length
                dsimp only at entry
                rw [ih _ _ _ _ _ parsed live, entry]
                dsimp only
                by_cases entered : (Depth.shift base depth).loops ≥ RoutineDepth.repeatLimit
                · have full : ¬room base inner := by
                    dsimp [room, inner, Depth.shift] at *; omega
                  simp only [entered, if_true, show ¬room base {depth with loops := depth.loops+1} from full,
                    false_and, and_false, reduceCtorEq]
                · have space : room base inner := by
                    dsimp [room, inner, Depth.shift] at *; omega
                  have subEq := ih _ _ _ _ _ sub space
                  simp only [List.reverse_nil, fits_nil, true_and] at subEq
                  have shiftInner : ({Depth.shift base depth with loops := (Depth.shift base depth).loops + 1}) =
                      Depth.shift base inner := by simp [Depth.shift, inner, Nat.add_assoc]
                  rw [if_neg entered, shiftInner]
                  change ((fits base depth rev.reverse ∧ room base inner ∧ fits base inner subcode) ∧ _) ↔ _
                  simp only [space, true_and, subEq]
                  cases scanBytes d true fuel (Depth.shift base inner) body <;> simp
          | branch cond n yes no rest =>
            dsimp only at parsed
            split at parsed
            · cases parsed
            · let inner := {depth with branches := depth.branches+1}
              cases left : scanRange d true fuel (pos+n) inner yes [] with
              | invalid | success => rw [show {depth with branches := depth.branches+1} = inner from rfl, left] at parsed; cases parsed
              | code leftCode =>
                rw [show {depth with branches := depth.branches+1} = inner from rfl, left] at parsed
                cases right : scanRange d true fuel (pos+n+yes.length) inner no [] with
                | invalid | success => rw [right] at parsed; cases parsed
                | code rightCode =>
                  rw [right] at parsed
                  have entry := fits_branch base depth rev leftCode rightCode cond
                  dsimp only at entry
                  rw [ih _ _ _ _ _ parsed live, entry]
                  dsimp only
                  by_cases entered : (Depth.shift base depth).branches ≥ RoutineDepth.conditionalLimit
                  · have full : ¬room base inner := by
                      dsimp [room, inner, Depth.shift] at *; omega
                    simp only [entered, if_true, show ¬room base {depth with branches := depth.branches+1} from full,
                      false_and, and_false, reduceCtorEq]
                  · have space : room base inner := by
                      dsimp [room, inner, Depth.shift] at *; omega
                    have yesOK := ih _ _ _ _ _ left space
                    have noOK := ih _ _ _ _ _ right space
                    simp only [List.reverse_nil, fits_nil, true_and] at yesOK noOK
                    have shiftInner : ({Depth.shift base depth with branches := (Depth.shift base depth).branches+1}) =
                        Depth.shift base inner := by simp [Depth.shift, inner, Nat.add_assoc]
                    rw [if_neg entered, shiftInner]
                    change ((fits base depth rev.reverse ∧ room base inner ∧ fits base inner leftCode ∧
                      fits base inner rightCode) ∧ _) ↔ _
                    simp only [space, true_and, yesOK, noOK]
                    cases scanBytes d true fuel (Depth.shift base inner) yes <;>
                      cases scanBytes d true fuel (Depth.shift base inner) no <;> simp

theorem inherited_scan (d : Directory) (body : Bytes) (code : List Instr)
    (checked : scan d true body = .code code) (base : Depth)
    (hl : base.loops ≤ RoutineDepth.repeatLimit) (hb : base.branches ≤ RoutineDepth.conditionalLimit) :
    let peak := RoutineDepth.bounds (traceList ⟨0,0⟩ code)
    peak.loops+base.loops ≤ RoutineDepth.repeatLimit ∧ peak.branches+base.branches ≤ RoutineDepth.conditionalLimit ↔
      scanBytes d true body.length base body = .complete := by
  have root := shifted_scan d base body.length 0 ⟨0,0⟩ body [] code checked (by simpa [room] using And.intro hl hb)
  have zero : Depth.shift base ⟨0,0⟩ = base := by cases base; simp [Depth.shift]
  simp only [List.reverse_nil, fits_nil, true_and, zero] at root
  exact (call_depth_iff code base hl hb).trans root

end RegScript.ReleaseControl
