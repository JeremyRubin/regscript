import RegScript.ReleaseDefinitions
import RegScript.Nano.Storage.LiveWindow
import RegScript.Nano.Directory.Spans

namespace RegScript.NanoBase.ScanDefinitions
open ReleaseControl DirectorySpans

def finish (pending : Option Bool) : Definitions → Option Bool
  | .success => some true
  | .ready _ => pending

def decision (d : Directory) :=
  (definitionsUsing frame d).bind (finish (ProgramFrame.accepted (scan d none d.main)))

theorem step (d : Directory) (pending : Option Bool) (body : Nat × Bytes) (xs : List (Nat × Bytes)) :
    let read := fun b : Nat × Bytes => scan d (some b.1) b.2
    (scanDefinitions summarize read (body::xs)).bind (finish pending) =
      (ProgramFrame.accepted (read body)).bind fun early =>
        if early then some true else (scanDefinitions summarize read xs).bind (finish pending) := by
  dsimp only
  rw [scanDefinitions]
  cases scan d (some body.1) body.2 with
  | invalid | success => rfl
  | code code =>
    cases scanDefinitions summarize (fun b : Nat × Bytes => scan d (some b.1) b.2) xs with
    | none => rfl
    | some out => cases out <;> rfl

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
