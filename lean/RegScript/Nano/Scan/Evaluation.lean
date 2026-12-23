import RegScript.Nano.Mounted.Directory

namespace RegScript.NanoBase.MountedDirectory
open CandidateProbe ReleaseControl DirectorySpans MountedScan PresentedScan

/-- A readable result region can be returned immediately. The other
pins retain their exact scalar values, including private scratch. -/
private def predicted (slow : Thunk (Option (Frame n))) (result : Option α) (read : α → Fin n → Option Bool) :
    Option (Frame n) :=
  result.map fun x j => match read x j with
    | some b => b
    | none => match slow.get with | some f => f j | none => false

private theorem predicted_eq (slow : Thunk (Option (Frame n))) (result : Option α) (read : α → Fin n → Option Bool)
    (ok : Option.Rel (fun g x => ∀ j b, read x j=some b → g j=b) slow.get result) :
    predicted slow result read=slow.get := by
  cases val : slow.get with
  | none =>
    rw [val] at ok
    cases ok; rfl
  | some f =>
    rw [val] at ok
    cases ok with
    | some rel =>
      apply congrArg some
      funext j
      rename_i x
      change (match read x j with | some b => b | none => _) = f j
      cases h : read x j with
      | none => simp [val]
      | some b => exact (rel j b h).symm

private def choose (layout : Layout k n) (f : Frame k) (j : Fin n) :=
  (layout.localPin j).map f

private theorem refineRel {x : Option α} {y : Option β} {P Q : α → β → Prop}
    (h : Option.Rel P x y) (step : ∀ a b, P a b → Q a b) : Option.Rel Q x y := by
  cases h with
  | none => exact .none
  | some h => exact .some (step _ _ h)

private theorem choose_eq (layout : Layout k n) (f : Frame k) (g : Frame n) (h : layout.get g=f)
    (j : Fin n) (b : Bool) (ok : choose layout f j=some b) : g j=b := by
  obtain ⟨i,found,rfl⟩ := Option.map_eq_some_iff.mp ok
  rw [←layout.pin_read j i found]
  exact congrFun h i

private def records (d : Directory) (live : Bytes) (backing : Thunk Bytes) : ProgramTokens.Reader := fun pc len loops =>
  if pc+len≤live.length then ProgramTokens.source d false live pc len loops
  else ProgramTokens.source d false backing.get pc len loops

private theorem records_eq (d : Directory) (live : Bytes) (backing : Thunk Bytes) (pref : backing.get.take live.length=live) :
    records d live backing=ProgramTokens.source d false backing.get := by
  funext pc len loops
  dsimp only [records]
  split
  · unfold ProgramTokens.source
    rw [LiveWindow.slice _ _ _ _ pref ‹_›]
  · rfl

private def pins (s : PresentedFrame.Shape) (a : Frame (PresentedAdmission.size s)) (live : Bytes) (d : Directory)
    (early : Bool) (j : Fin (PresentedScan.size s)) :=
  let reader := records d live (Thunk.mk fun _ => (registers s a).bytes.toList)
  match choose (retained s) a j with
  | some v => some v
  | none => if early then (if j=earlyPin s then some true else none) else choose (table s) (ProgramFrame.checkedFrame (PresentedDirectory.capacity s) reader false early) j

/-- The main scan and each definition are checked first. The physical
table is materialized per queried pin from these same admitted bytes. -/
def evaluate (s : PresentedFrame.Shape) (live : Bytes) (p : DirectorySpans.Plan) (f : Frame (PresentedScan.size s)) :=
  let d := p.materialize (live.map UInt8.toFin)
  let answer := ScanDefinitions.decision d
  let slow := Thunk.mk fun _ => run (intervals s (List.finRange (min (PresentedDirectory.capacity s) 255))) f
  predicted slow answer (pins s ((retained s).get f) live d)

theorem evaluate_eq (s : PresentedFrame.Shape) (live : Bytes) (p : DirectorySpans.Plan) (cost : Nat)
    (f : Frame (PresentedScan.size s))
    (report : DirectoryMachine.Reports (live.map UInt8.toFin) p.header (registers s ((retained s).get f)) (p,cost))
    (parsed : DirectoryPosition.parse (live.map UInt8.toFin)=some (p,cost)) :
    evaluate s live p f=run (intervals s (List.finRange (min (PresentedDirectory.capacity s) 255))) f := by
  let a := (retained s).get f
  let d := p.materialize (live.map UInt8.toFin)
  let st := registers s a
  have len : live.length=DirectoryMachine.val st DirectoryMachine.live := by simpa using report.input.size
  have pref : st.bytes.toList.take live.length=live := by
    have data := congrArg (List.map UInt8.ofFin) report.input.data
    change (DirectoryMachine.wire st).map UInt8.ofFin=(live.map UInt8.toFin).map UInt8.ofFin at data
    have id_ : UInt8.ofFin ∘ UInt8.toFin = id := by funext x; rfl
    rw [len]
    simpa [DirectoryMachine.wire,List.map_map,id_,DirectoryMachine.val] using data
  have whole := checked s a live p cost report parsed f rfl
  unfold evaluate
  apply predicted_eq
  apply refineRel whole
  intro g early h j b found
  unfold pins at found
  split at found
  · rename_i v chosen
    cases found
    exact choose_eq _ _ _ h.2 _ _ chosen
  · cases early with
    | true =>
      simp only [if_true] at found
      split at found
      · rename_i eq;cases found;rw [eq];exact h.stop
      · contradiction
    | false =>
      simp only [Bool.false_eq_true,if_false] at found
      rw [records_eq d live (Thunk.mk fun _ => st.bytes.toList) pref] at found
      exact choose_eq _ _ _ h.1 _ _ found

end RegScript.NanoBase.MountedDirectory
