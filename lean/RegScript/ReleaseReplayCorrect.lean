import RegScript.ReleaseReplay

namespace RegScript.ReleaseReplay
open ReleaseControl

private theorem exec_append (e : Effects σ) (call : Invoke σ) (ords : List Nat) (ifs : Nat)
    (a b : List Instr) (s : σ) :
    execList e call ords ifs s (a++b) =
      (execList e call ords ifs s a).bind (fun u => execList e call ords ifs u b) := by
  induction a generalizing s with
  | nil => rfl
  | cons h t ih =>
    cases act : execInstr e call ords ifs s h <;> simp [execList, act, ih]

private theorem exec_snoc (e : Effects σ) (call : Invoke σ) (ords : List Nat) (ifs : Nat)
    (rev : List Instr) (i : Instr) (s : σ) :
    execList e call ords ifs s (i::rev).reverse =
      (execList e call ords ifs s rev.reverse).bind (fun u => execInstr e call ords ifs u i) := by
  rw [List.reverse_cons, exec_append]
  cases execList e call ords ifs s rev.reverse <;> simp [execList]

/-- Executing a successfully scanned range directly from bytes agrees with
executing the instruction tree, for every register/bank state and ordinal.
The reversed prefix is the caller's partial scan accumulator. -/
theorem range_eq (d : Directory) (definition : Bool) (e : Effects σ) (call : Invoke σ)
    (fuel pos : Nat) (depth : Depth) (wire : Bytes) (rev code : List Instr)
    (parsed : scanRange d definition fuel pos depth wire rev = .code code)
    (ords : List Nat) (ifs : Nat) (s : σ) :
    execList e call ords ifs s code =
      (execList e call ords ifs s rev.reverse).bind
        (range d definition e call fuel pos depth wire ords ifs) := by
  induction fuel generalizing pos depth wire rev code ords ifs s with
  | zero =>
    cases wire with
    | nil => cases parsed; simp [range]
    | cons => cases parsed
  | succ fuel ih =>
    cases wire with
    | nil => cases parsed; simp [range]
    | cons h tail =>
      simp only [scanRange] at parsed
      simp only [range]
      cases head : frame d definition depth.loops h tail with
      | none => rw [head] at parsed; cases parsed
      | some f =>
        rw [head] at parsed
        simp only [bind, Option.bind_some]
        cases f with
        | special a rest =>
          rw [ih _ _ _ _ _ parsed ords ifs s, exec_snoc, Option.bind_assoc]
          cases execList e call ords ifs s rev.reverse <;> simp [enter, execInstr, Option.bind_assoc]
        | ordinary f =>
          cases f with
          | success => cases definition <;> cases parsed
          | op args rest =>
            rw [ih _ _ _ _ _ parsed ords ifs s, exec_snoc, Option.bind_assoc]
            cases execList e call ords ifs s rev.reverse <;> simp [enter, execInstr, runAtom, Option.bind_assoc]
          | loop last body rest =>
            dsimp only at parsed
            split at parsed
            · cases parsed
            · cases sub : scanRange d definition fuel (pos+3) {depth with loops := depth.loops+1} body [] with
              | invalid | success => rw [sub] at parsed; cases parsed
              | code inner =>
                rw [sub] at parsed
                rw [ih _ _ _ _ _ parsed ords ifs s, exec_snoc, Option.bind_assoc]
                have bodyEq (st : σ) (ord : Nat) :
                    execList e call (ord::ords) ifs st inner =
                      range d definition e call fuel (pos+3) {depth with loops := depth.loops+1} body (ord::ords) ifs st :=
                  ih _ _ _ _ _ sub _ _ _
                cases execList e call ords ifs s rev.reverse <;>
                  simp [enter, execInstr, bodyEq, Option.bind_assoc]
          | branch cond n yes no rest =>
            dsimp only at parsed
            split at parsed
            · cases parsed
            · let inner := {depth with branches := depth.branches+1}
              cases left : scanRange d definition fuel (pos+n) inner yes [] with
              | invalid | success => rw [show {depth with branches := depth.branches+1} = inner from rfl, left] at parsed; cases parsed
              | code lc =>
                rw [show {depth with branches := depth.branches+1} = inner from rfl, left] at parsed
                cases right : scanRange d definition fuel (pos+n+yes.length) inner no [] with
                | invalid | success => rw [right] at parsed; cases parsed
                | code rc =>
                  rw [right] at parsed
                  rw [ih _ _ _ _ _ parsed ords ifs s, exec_snoc, Option.bind_assoc]
                  have lEq (u : σ) : execList e call ords (ifs+1) u lc =
                      range d definition e call fuel (pos+n) inner yes ords (ifs+1) u := ih _ _ _ _ _ left _ _ _
                  have rEq (u : σ) : execList e call ords (ifs+1) u rc =
                      range d definition e call fuel (pos+n+yes.length) inner no ords (ifs+1) u := ih _ _ _ _ _ right _ _ _
                  cases pre : execList e call ords ifs s rev.reverse with
                  | none => rfl
                  | some st =>
                    cases cost : e.debit 1 st with
                    | none => simp [enter, execInstr, cost]
                    | some u =>
                      cases read : e.source ords cond (e.dispatch u) with
                      | none => simp [enter, execInstr, cost, read]
                      | some pair =>
                        obtain ⟨value, t⟩ := pair
                        cases value with
                        | nil => simp [enter, execInstr, cost, read, rEq, inner]
                        | cons b bs =>
                          cases bs with
                          | cons hd tail => cases b <;> simp [enter, execInstr, cost, read]
                          | nil =>
                            by_cases one : b = 1 <;> simp [enter, execInstr, cost, read, one, lEq, inner]

end RegScript.ReleaseReplay
