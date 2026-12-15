import RegScript.NanoTapeWalk
import RegScript.NanoTokenWalk

namespace RegScript.NanoBase.TapeStep
open ReleaseControl ProgramTokens ControlBranch TapeWalk

/-- Instruction boundaries come from a release token. Operand loads,
charges and callee execution continue to use the underlying bit frame. -/
def decoded (p : Pins n m) (a : Arms m) (defs : Bool) (call : Call m) (next : Range m)
    (origin pc len : Nat) (ords : List (Ordinal m)) (ifs : Nat) : Token → Plan m
  | .invalid | .marker => reject
  | .atom w _ => series [.action a.dispatch,atom p a defs call pc w ords ifs,
      next origin (pc+w) (len-w) ords ifs]
  | .loop _ size =>
    if room : ords.length<RoutineDepth.repeatLimit then if size=0 then reject else
      let slot := p.loopIndex ⟨ords.length,room⟩
      let iteration := (next origin (pc+3) size (.index slot::ords) ifs).seq (.action (LoopOrdinal.bump slot))
      series [.action a.dispatch,.action (a.repeatDebit ((size+7)/8)),.action (setWord slot 0),
        .counted (p.bytes (pc+1)) iteration,next origin (pc+3+size) (len-3-size) ords ifs]
    else reject
  | .branch _ h y z =>
    if ifs≥RoutineDepth.conditionalLimit then reject else series [.action a.dispatch,.action (a.loadCondition (pc+2)),
      .branch p.condition (next origin (pc+h) y ords (ifs+1)) (next origin (pc+h+y) z ords (ifs+1)),
      next origin (pc+h+y+z) (len-h-y-z) ords ifs]

def table (p : Pins n m) (defs : Bool) := if defs then p.definition else p.main

theorem one_eq (p : Pins n m) (a : Arms m) (defs : Bool) (call : Call m) (next : Range m)
    (origin pc len : Nat) (ords : List (Ordinal m)) (ifs : Nat) (f : Frame m)
    (rd : Reader) (mode : Bool) (room : pc+len≤n) (depth : ords.length≤RoutineDepth.repeatLimit)
    (safe : ∀ s l d, (rd s l d).fits l)
    (loaded : ∀ g, eval (seek p origin pc len ords) f=some g → (table p defs).get g=ProgramFrame.inputFrame n rd mode) :
    eval (one p a defs call next origin pc len ords ifs) f =
      (eval (seek p origin pc len ords) f).bind
        (eval (decoded p a defs call next origin pc len ords ifs (rd pc len ords.length))) := by
  unfold one
  rw [eval]
  cases runSeek : eval (seek p origin pc len ords) f with
  | none => rfl
  | some g =>
    simp only [Option.bind_some]
    have val (r : Fin 4) : (CandidateProbe.bits (fun i => g (ProgramFrame.fieldPins n pc len ords.length
        (if defs then p.definition else p.main) r i))).toNat = RecordPorts.field (LocalRecord.geometry (rd pc len ords.length)) r := by
      simpa only [CandidateProbe.bits,BitVec.toNat_cast,table] using
        ProgramFrame.fieldPins_eq n pc len ords.length rd mode (table p defs) g room depth safe (loaded g runSeek) r
    have size := safe pc len ords.length
    cases tok : rd pc len ords.length with
    | invalid => simp only [tok,LocalRecord.geometry,RecordPorts.field] at val; simp [eval,val,decoded,reject,run]
    | marker => simp only [tok,LocalRecord.geometry,RecordPorts.field] at val; simp [eval,val,decoded,reject,run]
    | atom w data =>
      rw [tok] at size; change 0<w ∧ w≤len at size
      simp only [tok,LocalRecord.geometry,RecordPorts.field] at val
      simp [eval,val,decoded,size.2,Nat.ne_of_gt size.1]
    | loop last w =>
      rw [tok] at size; change 3+w≤len at size
      simp only [tok,LocalRecord.geometry,RecordPorts.field] at val
      by_cases place : ords.length<RoutineDepth.repeatLimit
      · by_cases nonempty : w=0 <;> simp [eval,val,decoded,place,nonempty,show ¬len<3 by omega,show w≤len-3 by omega]
      · simp [eval,val,decoded,place]
    | branch cond h y z =>
      rw [tok] at size; change 0<h ∧ h+y+z≤len at size
      simp only [tok,LocalRecord.geometry,RecordPorts.field] at val
      by_cases place : ifs≥RoutineDepth.conditionalLimit
      · simp [eval,val,decoded,place]
      · simp [eval,val,decoded,place,Nat.ne_of_gt size.1,show h≤len by omega,show y≤len-h by omega,show z≤len-h-y by omega]

end RegScript.NanoBase.TapeStep
