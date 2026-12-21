import RegScript.Nano.Walk.Site

namespace RegScript.NanoBase.WalkSite
open ControlBranch CandidateProbe TapeWalk ProgramTokens

/-- Steps selected by the scanner on the original main bytes. A whole
range contributes a width. The searched range stops at its atom. -/
def record (p : Pins n m) (out : Layout 32 m) (prev : Range m) (pc len depth factor : Nat) (target : Option Nat) : Token → Plan m
  | .invalid | .marker => reject
  | .atom w _ => atom prev out pc len w depth factor target
  | .loop _ size => loop p prev pc len size depth factor target
  | .branch _ h y no => arms prev out pc len h y no depth factor target

/-- Decode the physical tag and all live geometry widths. The scanner
need only have validated the input window at the current loop depth. -/
theorem record_eq (p : Pins n m) (out : Layout 32 m) (fuel pc len depth factor : Nat) (target : Option Nat)
    (f : Frame m) (rd : Reader) (mode : Bool) (safe : ∀ a b c,(rd a b c).fits b)
    (loaded : p.main.get f=ProgramFrame.inputFrame n rd mode) (deep : depth≤RoutineDepth.repeatLimit)
    (room : pc+len≤n) (used : ¬(factor=0 ∧ target.isNone)) (nonempty : len≠0) :
    eval (range p out (fuel+1) pc len depth factor target) f=
      eval (record p out (range p out fuel) pc len depth factor target (rd pc len depth)) f := by
  simp only [range,if_neg used,if_neg nonempty,if_neg (show ¬pc+len>n by omega)]
  have read (r : Fin 4) : (bits (fun i => f (ProgramFrame.fieldPins n pc len depth p.main r i))).toNat=
      RecordPorts.field (LocalRecord.geometry (rd pc len depth)) r := by
    simpa only [bits,BitVec.toNat_cast] using ProgramFrame.fieldPins_eq n pc len depth rd mode p.main f room deep safe loaded r
  have fits := safe pc len depth
  cases got : rd pc len depth with
  | invalid => simp only [got,LocalRecord.geometry,RecordPorts.field] at read;simp [eval,read,record,reject]
  | marker => simp only [got,LocalRecord.geometry,RecordPorts.field] at read;simp [eval,read,record,reject]
  | atom w v =>
    rw [got] at fits;change 0<w ∧ w≤len at fits
    simp only [got,LocalRecord.geometry,RecordPorts.field] at read
    simp [eval,read,record,fits.2]
  | loop last size =>
    rw [got] at fits;change 3+size≤len at fits
    simp only [got,LocalRecord.geometry,RecordPorts.field] at read
    simp [eval,read,record,show ¬len<3 by omega,show size≤len-3 by omega]
  | branch cond h y z =>
    rw [got] at fits;change 0<h ∧ h+y+z≤len at fits
    simp only [got,LocalRecord.geometry,RecordPorts.field] at read
    simp [eval,read,record,show h≤len by omega,show y≤len-h by omega,show z≤len-h-y by omega]

end RegScript.NanoBase.WalkSite
