import RegScript.Nano.Storage.LiveWindow
import RegScript.Nano.Directory.Spans

namespace RegScript.NanoBase.ScanDefinitions
open ReleaseControl ProgramTokens DirectorySpans

private theorem noEarly (rd : Reader) (fuel pc len : Nat) (depth : Depth) (rev : List Instr) :
    ProgramTokens.range rd true fuel pc len depth rev≠.success := by
  induction fuel generalizing pc len depth rev with
  | zero => cases len <;> simp [ProgramTokens.range]
  | succ fuel ih =>
    cases len with
    | zero => simp [ProgramTokens.range]
    | succ n =>
      rw [ProgramTokens.range]
      cases rd pc (n+1) depth.loops with
      | invalid | marker => simp
      | atom w a => apply ih
      | loop last w =>
        dsimp only
        split
        · simp
        · have no := ih (pc+3) w {depth with loops:=depth.loops+1} []
          cases q : ProgramTokens.range rd true fuel (pc+3) w {depth with loops:=depth.loops+1} [] <;> first | exact (no q).elim | exact fun h => Parsed.noConfusion h | apply ih
      | branch c h y z =>
        dsimp only
        split
        · simp
        · let d := {depth with branches:=depth.branches+1}
          have lp := ih (pc+h) y d []
          cases q : ProgramTokens.range rd true fuel (pc+h) y d [] <;> first | exact (lp q).elim | exact fun h => Parsed.noConfusion h | skip
          have rp := ih (pc+h+y) z d []
          cases q : ProgramTokens.range rd true fuel (pc+h+y) z d [] <;> first | exact (rp q).elim | exact fun h => Parsed.noConfusion h | apply ih

theorem routine (d : Directory) (program : Bytes) :
    ProgramFrame.accepted (ReleaseControl.scan d true program)=(ReleaseControl.routine d program).map (fun _ => false) := by
  have no := noEarly (source d true program) program.length 0 program.length ⟨0,0⟩ []
  change ProgramTokens.scan d true program≠_ at no
  rw [ProgramTokens.scan_eq,Scanner.frame_eq] at no
  unfold ReleaseControl.routine ReleaseControl.routineUsing
  cases h : ReleaseControl.scan d true program <;> first | exact (no h).elim | rfl

theorem spanBytes (r : Span) (program : Bytes) :
    r.bytes (program.map UInt8.toFin)=(program.drop r.start).take r.size := by
  simp [Span.bytes,ReleaseDirectory.bytes,List.map_drop,List.map_take,List.map_map,Function.comp_def]

theorem active (xs : List α) (n : Nat) (enough : xs.length≤n) :
    (List.finRange n).filterMap (fun i => xs[i.val]?)=xs := by
  induction n generalizing xs with
  | zero => cases xs <;> simp_all
  | succ n ih =>
    cases xs with
    | nil => simp
    | cons x xs =>
      rw [List.finRange_succ,List.filterMap_cons,List.filterMap_map]
      change x::(List.finRange n).filterMap (fun i => xs[i.val]?)=x::xs
      rw [ih _ (by simpa using enough)]

end RegScript.NanoBase.ScanDefinitions
