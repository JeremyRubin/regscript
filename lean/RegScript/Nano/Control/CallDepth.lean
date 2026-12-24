import RegScript.Nano.Control.RoutineTape
import RegScript.Nano.Program.Frame

namespace RegScript.NanoBase.CallDepth
open ReleaseControl ProgramTokens

private def fits (d : Depth) := decide (d.loops≤RoutineDepth.repeatLimit ∧ d.branches≤RoutineDepth.conditionalLimit)
private def valid (d : Depth) (cs : List Instr) := (traceList d cs).all fits
private def result (d : Depth) (cs rev : List Instr) : Parsed :=
  if valid d cs then .code (rev.reverse++cs) else .invalid

private theorem atom (d : Depth) (off : Nat) (a : Atom) (cs rev : List Instr) :
    result d cs (.atom off a::rev) = result d (.atom off a::cs) rev := by
  simp [result,valid,traceList,traceInstr]

private theorem loop (d : Depth) (last : UInt8) (w : Nat) (body cs rev : List Instr) :
    result d (.loop last w body::cs) rev =
      if fits {d with loops:=d.loops+1} && valid {d with loops:=d.loops+1} body then
        result d cs (.loop last w body::rev) else .invalid := by
  simp only [result,valid,traceList,traceInstr,List.cons_append,List.all_cons,List.all_append,List.reverse_cons,
    List.append_assoc]
  split <;> rename_i h <;> simp_all [Bool.and_eq_true]

private theorem branch (d : Depth) (cond : UInt8) (yes no cs rev : List Instr) :
    result d (.branch cond yes no::cs) rev =
      if fits {d with branches:=d.branches+1} && valid {d with branches:=d.branches+1} yes &&
          valid {d with branches:=d.branches+1} no then
        result d cs (.branch cond yes no::rev) else .invalid := by
  simp only [result,valid,traceList,traceInstr,List.cons_append,List.all_cons,List.all_append,List.reverse_cons,
    List.append_assoc]
  by_cases h : fits {d with branches:=d.branches+1}=true <;>
    by_cases y : (traceList {d with branches:=d.branches+1} yes).all fits=true <;>
      by_cases n : (traceList {d with branches:=d.branches+1} no).all fits=true <;> simp [h,y,n]

/-- For every admitted definition, re-scanning at the caller's physical
depth visits exactly the original tree or rejects at a lexical boundary.
This includes untaken IF arms and the frame of an empty child interval. -/
private theorem scan (rd shared : Reader)
    (same : ∀ pc len i j, rd pc len i ≠ .invalid → rd pc len i ≠ .marker → shared pc len j=rd pc len i)
    (fuel pc len : Nat) (inner : Depth) (rev code : List Instr)
    (admitted : range rd true fuel pc len inner rev = .code code) :
    ∃ cs, code=rev.reverse++cs ∧ ∀ (outer : Depth), fits outer → ∀ prior,
      range shared false fuel pc len outer prior = result outer cs prior := by
  induction fuel generalizing pc len inner rev code with
  | zero =>
    cases len with
    | zero => cases admitted; exact ⟨[],by simp,fun _ _ _ => by simp [range,result,valid,traceList]⟩
    | succ n => contradiction
  | succ fuel ih =>
    cases len with
    | zero => cases admitted; exact ⟨[],by simp,fun _ _ _ => by simp [range,result,valid,traceList]⟩
    | succ n =>
      rw [range] at admitted
      cases tok : rd pc (n+1) inner.loops with
      | invalid => simp [tok] at admitted
      | marker => simp [tok] at admitted
      | atom w a =>
        simp only [tok] at admitted
        obtain ⟨cs,parts,rest⟩ := ih _ _ _ _ _ admitted
        refine ⟨.atom pc a::cs,by simpa using parts,?_⟩
        intro outer fit prior
        rw [range,same pc (n+1) inner.loops outer.loops (by simp [tok]) (by simp [tok]),tok]
        exact (rest outer fit _).trans (atom ..)
      | loop last w =>
        simp only [tok] at admitted
        split at admitted
        · contradiction
        · cases child : range rd true fuel (pc+3) w {inner with loops:=inner.loops+1} [] with
          | invalid => simp [child] at admitted
          | success => simp [child] at admitted
          | code xs =>
            rw [child] at admitted
            obtain ⟨ys,x,body⟩ := ih _ _ _ _ _ child
            simp only [List.reverse_nil,List.nil_append] at x; subst ys
            obtain ⟨cs,parts,rest⟩ := ih _ _ _ _ _ admitted
            refine ⟨.loop last w xs::cs,by simpa using parts,?_⟩
            intro outer fit prior
            rw [range,same pc (n+1) inner.loops outer.loops (by simp [tok]) (by simp [tok]),tok,loop]
            dsimp only
            by_cases room : outer.loops<RoutineDepth.repeatLimit
            · have ok : fits {outer with loops:=outer.loops+1} := by exact decide_eq_true (And.intro (Nat.succ_le_of_lt room) ((of_decide_eq_true fit).2))
              rw [if_neg (by omega),body _ ok]
              by_cases yes : valid {outer with loops:=outer.loops+1} xs
              · simpa [result,yes,ok] using rest outer fit (.loop last w xs::prior)
              · simp [result,yes,ok]
            · have no : fits {outer with loops:=outer.loops+1}=false := by simp [fits,show ¬outer.loops+1≤RoutineDepth.repeatLimit by omega]
              simp [Nat.le_of_not_gt room,no]
      | branch cond h y nlen =>
        simp only [tok] at admitted
        split at admitted
        · contradiction
        · cases left : range rd true fuel (pc+h) y {inner with branches:=inner.branches+1} [] with
          | invalid => simp [left] at admitted
          | success => simp [left] at admitted
          | code ys =>
            rw [left] at admitted
            cases right : range rd true fuel (pc+h+y) nlen {inner with branches:=inner.branches+1} [] with
            | invalid => simp [right] at admitted
            | success => simp [right] at admitted
            | code ns =>
              rw [right] at admitted
              obtain ⟨ys',yl,yesTree⟩ := ih _ _ _ _ _ left
              obtain ⟨ns',nr,noTree⟩ := ih _ _ _ _ _ right
              simp only [List.reverse_nil,List.nil_append] at yl nr; subst ys'; subst ns'
              obtain ⟨cs,parts,rest⟩ := ih _ _ _ _ _ admitted
              refine ⟨.branch cond ys ns::cs,by simpa using parts,?_⟩
              intro outer fit prior
              rw [range,same pc (n+1) inner.loops outer.loops (by simp [tok]) (by simp [tok]),tok,branch]
              dsimp only
              by_cases room : outer.branches<RoutineDepth.conditionalLimit
              · have ok : fits {outer with branches:=outer.branches+1} := by exact decide_eq_true (And.intro ((of_decide_eq_true fit).1) (Nat.succ_le_of_lt room))
                rw [if_neg (by omega),yesTree _ ok]
                by_cases ya : valid {outer with branches:=outer.branches+1} ys
                · simp only [result,ya,if_true,List.reverse_nil,List.nil_append,noTree _ ok]
                  by_cases na : valid {outer with branches:=outer.branches+1} ns <;> simp [result,na,ok,rest outer fit]
                · simp [result,ya,ok]
              · have no : fits {outer with branches:=outer.branches+1}=false :=
                  by simp [fits,show ¬outer.branches+1≤RoutineDepth.conditionalLimit by omega]
                simp [Nat.le_of_not_gt room,no]

private def offset (a b : Depth) : Depth := ⟨a.loops+b.loops,a.branches+b.branches⟩

mutual
  private theorem traceI (a b : Depth) (i : Instr) :
      traceInstr (offset a b) i = (traceInstr b i).map (offset a) := by
    cases i with
    | atom _ _ => rfl
    | loop last w body =>
      simp only [traceInstr,List.map_cons]
      exact congrArg (List.cons _) (traceCs a {b with loops:=b.loops+1} body)
    | branch cond yes no =>
      simp only [traceInstr,List.map_cons,List.map_append]
      change _ :: (traceList (offset a {b with branches:=b.branches+1}) yes ++ traceList (offset a {b with branches:=b.branches+1}) no) = _
      rw [traceCs a {b with branches:=b.branches+1} yes,traceCs a {b with branches:=b.branches+1} no]; rfl
  private theorem traceCs (a b : Depth) (cs : List Instr) :
      traceList (offset a b) cs = (traceList b cs).map (offset a) := by
    cases cs with
    | nil => rfl
    | cons i is => simp only [traceList,List.map_append,traceI a b i,traceCs a b is]
end

private theorem valid_iff (outer : Depth) (cs : List Instr) (ok : fits outer) :
    valid outer cs ↔
      (RoutineDepth.bounds (traceList ⟨0,0⟩ cs)).loops + outer.loops ≤ RoutineDepth.repeatLimit ∧
      (RoutineDepth.bounds (traceList ⟨0,0⟩ cs)).branches + outer.branches ≤ RoutineDepth.conditionalLimit := by
  change (traceList outer cs).all fits = true ↔ _
  have tr : traceList outer cs = (traceList ⟨0,0⟩ cs).map (offset outer) := traceCs outer ⟨0,0⟩ cs
  rw [tr]
  have eqn := call_depth_iff cs outer (of_decide_eq_true ok).1 (of_decide_eq_true ok).2
  dsimp only at eqn
  rw [eqn,List.all_eq_true]
  simp [fits,offset]

/-- The shared main-mode table returns the admitted definition at the
caller's lexical depth exactly when the release peak fits. -/
theorem shared (d : Directory) (program : Bytes) (pc len : Nat) (depth : Depth) (code : List Instr)
    (admitted : range (source d (some pc) program) true len pc len ⟨0,0⟩ []=.code code)
    (cap : depth.loops≤RoutineDepth.repeatLimit ∧ depth.branches≤RoutineDepth.conditionalLimit) :
    range (source d none program) false len pc len depth [] =
      let peak := RoutineDepth.bounds (traceList ⟨0,0⟩ code)
      if peak.loops+depth.loops≤RoutineDepth.repeatLimit ∧ peak.branches+depth.branches≤RoutineDepth.conditionalLimit
        then .code code else .invalid := by
  have ok : fits depth := decide_eq_true cap
  obtain ⟨cs,parts,forward⟩ := scan _ _ (RoutineTape.token_eq d program pc) _ _ _ _ _ _ admitted
  simp only [List.reverse_nil,List.nil_append] at parts
  subst cs
  rw [forward depth ok]
  simp only [result,List.reverse_nil,List.nil_append]
  by_cases h : valid depth code
  · rw [if_pos h,if_pos ((valid_iff depth code ok).mp h)]
  · rw [if_neg h,if_neg (mt (valid_iff depth code ok).mpr h)]

theorem check_eq (d : Directory) (program : Bytes) (pc len : Nat) (depth : Depth)
    (dst : Layout (ProgramFrame.size n) m) (f : Frame m) (code : List Instr)
    (admitted : range (source d (some pc) program) true len pc len ⟨0,0⟩ [] = .code code)
    (inside : pc+len≤n) (cap : depth.loops≤RoutineDepth.repeatLimit ∧ depth.branches≤RoutineDepth.conditionalLimit)
    (table : dst.get f = ProgramFrame.inputFrame n (source d none program) false) :
    run (ProgramFrame.checkDepth n pc len depth dst) f =
      let peak := RoutineDepth.bounds (traceList ⟨0,0⟩ code)
      if peak.loops+depth.loops≤RoutineDepth.repeatLimit ∧ peak.branches+depth.branches≤RoutineDepth.conditionalLimit
        then some f else none := by
  rw [ProgramFrame.checkDepth_eq _ _ _ _ _ _ _ _ (source_fits d none program) table,
    if_pos (And.intro inside cap),shared d program pc len depth code admitted cap]
  dsimp only
  by_cases h : (RoutineDepth.bounds (traceList ⟨0,0⟩ code)).loops+depth.loops≤RoutineDepth.repeatLimit ∧
      (RoutineDepth.bounds (traceList ⟨0,0⟩ code)).branches+depth.branches≤RoutineDepth.conditionalLimit <;> simp [h]

end RegScript.NanoBase.CallDepth
