import RegScript.Nano.Control.TapeRefinement
import RegScript.Nano.Scan.Offsets

namespace RegScript.NanoBase.TapeInvocation
open ReleaseControl ProgramTokens ControlBranch TapeWalk TapeRefinement

/-- The raw walker addresses the complete program. The
ordinary release callbacks address bytes relative to the active body. -/
def relative (base : Nat) (e : Effects σ) : Effects σ :=
  {e with ordinary := fun os pc => e.ordinary os (pc-base)}

private theorem atomOffset (base : Nat) (e : Effects σ) (call : Invoke σ) (os : List Nat) (ifs pc : Nat)
    (s : σ) (op : Atom) :
    runAtom (relative base e) call os ifs pc s op=runAtom e call os ifs (pc-base) s op := by
  cases op <;> rfl

mutual
  theorem instructionOffset (base : Nat) (e : Effects σ) (call : Invoke σ) (os : List Nat) (ifs : Nat)
      (s : σ) (op : Instr) :
      execInstr (relative base e) call os ifs s op=execInstr e call os ifs s (ScanOffsets.instr base op) := by
    cases op with
    | atom off a => simp only [execInstr,ScanOffsets.instr,atomOffset];rfl
    | loop last len body =>
      simp only [execInstr,ScanOffsets.instr,codeOffset base e call _ _ _ body];rfl
    | branch cond yes no =>
      simp only [execInstr,ScanOffsets.instr,codeOffset base e call _ _ _ yes,codeOffset base e call _ _ _ no];rfl
  theorem codeOffset (base : Nat) (e : Effects σ) (call : Invoke σ) (os : List Nat) (ifs : Nat)
      (s : σ) (code : List Instr) :
      execList (relative base e) call os ifs s code=execList e call os ifs s (ScanOffsets.code base code) := by
    cases code with
    | nil => rfl
    | cons i is => simp only [execList,ScanOffsets.code,instructionOffset base e call _ _ _ i,codeOffset base e call _ _ _ is]
end

mutual
  private theorem traceIOffset (base : Nat) (d : Depth) (i : Instr) :
      traceInstr d (ScanOffsets.instr base i)=traceInstr d i := by
    cases i with
    | atom off a => rfl
    | loop last w xs => simp only [ScanOffsets.instr,traceInstr,traceOffset base _ xs]
    | branch cond yes no => simp only [ScanOffsets.instr,traceInstr,traceOffset base _ yes,traceOffset base _ no]
  theorem traceOffset (base : Nat) (d : Depth) (code : List Instr) :
      traceList d (ScanOffsets.code base code)=traceList d code := by
    cases code with
    | nil => rfl
    | cons i is => simp only [ScanOffsets.code,traceList,traceIOffset base _ i,traceOffset base _ is]
end

/-- The directory interval denotes exactly the routine the release
scanner builds in isolation, including every local opcode site. -/
theorem routine (d : Directory) (program : Bytes) (pc len : Nat) (code : List Instr)
    (room : pc+len≤program.length)
    (ok : ProgramTokens.range (source d (some pc) program) true len pc len ⟨0,0⟩ []=.code code) :
    ReleaseControl.routine d (pc,(program.drop pc).take len)=
      some ⟨ScanOffsets.code pc code,RoutineDepth.bounds (traceList ⟨0,0⟩ code)⟩ := by
  erw [ProgramTokens.window_eq d (some pc) program pc len room] at ok
  have parsed := ScanOffsets.window_eq d (some pc) program pc len room
  rw [ok] at parsed
  simp only [ScanOffsets.parsed,Scanner.frame_eq] at parsed
  simp only [ReleaseControl.routine,ReleaseControl.routineUsing,←parsed,pure,traceOffset]

def readWord (f : Frame m) (pins : Fin w → Fin m) := (CandidateProbe.bits (fun i => f (pins i))).toNat

theorem selectWord (pins : Fin w → Fin m) (cap value : Nat) (k : Nat → Plan m) (f : Frame m)
    (val : readWord f pins=value) (fits : value≤cap) :
    eval (.word pins cap k) f = eval (k value) f := by
  change (if readWord f pins≤cap then eval (k (readWord f pins)) f else none)=_
  rw [val,if_pos fits]

/-- A decoded CALL and each BATCH record enter the same directory window
on the shared frame. The active depth check includes untaken arms.
The release routine reads local opcode offsets while nested calls start in their own body. -/
theorem invoke (d : Directory) (program : Bytes) (p : Pins n m) (a : Arms m)
    (e : Effects σ) (defs : List Routine) (fuel : Nat) (rel : Relation m σ) (id : Fin 255)
    (pc len : Nat) (code : List Instr) (refs : Ordinals m) (os : List Nat) (ifs : Nat)
    (f : Frame m) (s : σ) (rep : rel refs os f s)
    (start : readWord f (p.routineStart id)=pc) (size : readWord f (p.routineLength id)=len)
    (inside : pc+len≤program.length) (physical : pc+len≤n) (cap : refs.length≤RoutineDepth.repeatLimit ∧ ifs≤RoutineDepth.conditionalLimit)
    (selected : defs[id.val]?=ReleaseControl.routine d (pc,(program.drop pc).take len))
    (admitted : ProgramTokens.range (source d (some pc) program) true len pc len ⟨0,0⟩ []=.code code)
    (effects : EffectsAt p a true false (source d none program) pc (TapeWalk.invoke p a fuel)
      (relative pc (e.callee id.val)) (ReleaseControl.invokeFuel e defs fuel) rel allow)
    (scope : AtomPath.Covers allow os code) :
    Option.Rel (rel refs os) (run (lower (TapeWalk.invoke p a (fuel+1) refs ifs id)) f)
      (ReleaseControl.invokeFuel e defs (fuel+1) os ifs id s) := by
  have lens := effects.length _ _ _ _ rep
  have table := effects.loaded _ _ _ _ rep
  change p.definition.get f=_ at table
  rw [correct,TapeWalk.invoke,dif_pos id.isLt,selectWord _ _ _ _ _ start (by omega),
    selectWord _ _ _ _ _ size (by omega),eval,eval]
  dsimp only [ProgramFrame.checkDepthRun]
  rw [CallDepth.check_eq _ _ _ _ _ _ _ _ admitted physical cap table]
  rw [ReleaseControl.invokeFuel,selected,routine d program pc len code inside admitted]
  simp only [Option.bind_some,bind]
  let peak := RoutineDepth.bounds (traceList ⟨0,0⟩ code)
  by_cases fit : peak.loops+refs.length≤RoutineDepth.repeatLimit ∧ peak.branches+ifs≤RoutineDepth.conditionalLimit
  · have shared := CallDepth.shared d program pc len ⟨refs.length,ifs⟩ code admitted cap
    dsimp only at shared ⊢
    rw [if_pos fit] at shared ⊢
    rw [lens] at shared fit
    dsimp only [peak] at fit
    simp only [Option.bind_some,guard,fit,pure]
    have result := TapeRefinement.release _ _ _ _ _ _ _ _ _ _ effects len pc len refs os ifs f s physical cap.1 cap.2 rep code shared (Nat.le_refl _) (by intro h;cases h) scope
    rwa [correct,codeOffset] at result
  · rw [if_neg fit]
    rw [lens] at fit
    dsimp only [peak] at fit
    simp only [guard,if_neg fit,failure,Option.bind_none]
    exact .none

end RegScript.NanoBase.TapeInvocation
