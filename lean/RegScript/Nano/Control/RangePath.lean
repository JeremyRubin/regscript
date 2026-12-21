import RegScript.Nano.Control.AtomPath

namespace RegScript.NanoBase.AtomPath
open ReleaseControl ProgramTokens

theorem atom {rd : Reader} {mode fuel pc k d xs w op}
    (scan : range rd mode (fuel+1) pc (k+1) d []=.code xs) (tok : rd pc (k+1) d.loops=.atom w op) :
    ∃ tail,range rd mode fuel (pc+w) (k+1-w) d []=.code tail ∧ xs=.atom pc op::tail := by
  simp only [range,tok] at scan;exact tailCode _ _ _ _ _ _ _ _ scan

theorem loop {rd : Reader} {mode fuel pc k d xs last w}
    (scan : range rd mode (fuel+1) pc (k+1) d []=.code xs) (tok : rd pc (k+1) d.loops=.loop last w) :
    ∃ body tail,range rd mode fuel (pc+3) w {d with loops:=d.loops+1} []=.code body ∧
      range rd mode fuel (pc+3+w) (k+1-3-w) d []=.code tail ∧ xs=.loop last w body::tail := by
  simp only [range,tok] at scan
  by_cases room : d.loops≥RoutineDepth.repeatLimit
  · simp [room] at scan
  · simp only [if_neg room] at scan
    cases child : range rd mode fuel (pc+3) w {d with loops:=d.loops+1} [] with
    | invalid | success => simp [child] at scan
    | code body =>
      simp only [child] at scan
      obtain ⟨tail,got,eq⟩ := tailCode _ _ _ _ _ _ _ _ scan
      exact ⟨body,tail,rfl,got,eq⟩

theorem branch {rd : Reader} {mode fuel pc k d xs c h y z}
    (scan : range rd mode (fuel+1) pc (k+1) d []=.code xs) (tok : rd pc (k+1) d.loops=.branch c h y z) :
    ∃ yes no tail,range rd mode fuel (pc+h) y {d with branches:=d.branches+1} []=.code yes ∧
      range rd mode fuel (pc+h+y) z {d with branches:=d.branches+1} []=.code no ∧
      range rd mode fuel (pc+h+y+z) (k+1-h-y-z) d []=.code tail ∧ xs=.branch c yes no::tail := by
  simp only [range,tok] at scan
  by_cases room : d.branches≥RoutineDepth.conditionalLimit
  · simp [room] at scan
  · simp only [if_neg room] at scan
    cases lhs : range rd mode fuel (pc+h) y {d with branches:=d.branches+1} [] with
    | invalid | success => simp [lhs] at scan
    | code yes =>
      cases rhs : range rd mode fuel (pc+h+y) z {d with branches:=d.branches+1} [] with
      | invalid | success => simp [lhs,rhs] at scan
      | code no =>
        simp only [lhs,rhs] at scan
        obtain ⟨tail,got,eq⟩ := tailCode _ _ _ _ _ _ _ _ scan
        exact ⟨yes,no,tail,rfl,rfl,got,eq⟩

end RegScript.NanoBase.AtomPath
