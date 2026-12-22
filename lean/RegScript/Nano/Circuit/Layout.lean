import RegScript.Nano.Arithmetic
import RegScript.ReleaseControl

namespace RegScript.NanoBase.Layout

open Arithmetic ReleaseControl

private def maxDepth (a b : Nat) := if lt a b then b else a

private theorem maxDepth_eq (a b : Nat) : maxDepth a b = max a b := by
  by_cases h : a < b
  · simp [maxDepth, h, Nat.max_eq_right (Nat.le_of_lt h)]
  · simp [maxDepth, h, Nat.max_eq_left (Nat.le_of_not_gt h)]

private def enter (acc d : Depth) : Depth :=
  ⟨maxDepth acc.loops d.loops, maxDepth acc.branches d.branches⟩

/- Fold lexical peaks while visiting the parsed tree. The accumulator
includes the frame of an empty branch or loop body. -/
mutual
  def peakInstr (outer acc : Depth) : Instr → Depth
    | .atom _ _ => acc
    | .loop _ _ body =>
      let d := {outer with loops := add outer.loops 1}
      peaks d (enter acc d) body
    | .branch _ yes no =>
      let d := {outer with branches := add outer.branches 1}
      peaks d (peaks d (enter acc d) yes) no
  def peaks (outer acc : Depth) : List Instr → Depth
    | [] => acc
    | i :: rest => peaks outer (peakInstr outer acc i) rest
end

private theorem bounds_append (a b : List Depth) (acc : Depth) :
    RoutineDepth.bounds (a++b) acc = RoutineDepth.bounds b (RoutineDepth.bounds a acc) := by
  induction a generalizing acc with
  | nil => rfl
  | cons d ds ih => simp only [List.cons_append,RoutineDepth.bounds,ih]

mutual
  private theorem peakInstr_eq (outer acc : Depth) (i : Instr) :
      peakInstr outer acc i = RoutineDepth.bounds (traceInstr outer i) acc := by
    cases i with
    | atom _ _ => rfl
    | loop _ _ body =>
      simp only [peakInstr,traceInstr,add_eq,peaks_eq _ _ body,RoutineDepth.bounds,enter,maxDepth_eq]
    | branch _ yes no =>
      simp only [peakInstr,traceInstr,add_eq,peaks_eq _ _ yes,peaks_eq _ _ no,
        RoutineDepth.bounds,bounds_append,enter,maxDepth_eq]
  theorem peaks_eq (outer acc : Depth) (code : List Instr) :
      peaks outer acc code = RoutineDepth.bounds (traceList outer code) acc := by
    cases code with
    | nil => rfl
    | cons i rest =>
      simp only [peaks,traceList,peaks_eq _ _ rest,peakInstr_eq _ _ i,bounds_append]
end

end RegScript.NanoBase.Layout
