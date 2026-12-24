import RegScript.Nano.Mounted.Directory
import RegScript.Nano.Control.TapeMain
import RegScript.Nano.Presented.Walk

namespace RegScript.NanoBase.MountedMain
open ReleaseControl DirectorySpans TapeWalk TapeRefinement MountedScan TapeInvocation

private abbrev cap := PresentedScan.cap
private abbrev M := PresentedWalk.size

section
attribute [local irreducible] PresentedAdmission.size DirectoryMachine.size PresentedDirectory.capacity
  ScanMachine.caller PresentedAdmission.directory DirectoryMachine.words DirectoryMachine.bytes

theorem onFrame (s : PresentedFrame.Shape) (bs cs extra : Nat) (f : Frame (M s bs cs extra)) (r : DirectoryMachine.Row) :
    readWord f (PresentedWalk.word s bs cs extra r).pin=
      DirectoryMachine.val (registers s ((PresentedScan.retained s).get ((PresentedWalk.scanned s bs cs extra).get f))) r := by
  let g := (PresentedWalk.scanned s bs cs extra).get f
  let port := (PresentedScan.word s r).get ((PresentedScan.host s).get g)
  have cells : readWord f (PresentedWalk.word s bs cs extra r).pin=(CandidateProbe.bits port).toNat := rfl
  rw [cells]
  exact congrArg (fun x => (CandidateProbe.bits x).toNat) (PresentedScan.portWord s g r)

private theorem marker (s : PresentedFrame.Shape) (bs cs extra : Nat) (f : Frame (M s bs cs extra))
    (a : Frame (PresentedAdmission.size s)) (d : Directory) (early : Bool)
    (ready : MountedDirectory.Result s a d ((PresentedWalk.scanned s bs cs extra).get f) early) :
    f ((PresentedWalk.pins s bs cs extra).main.pin (ProgramFrame.stopPin (cap s)))=early :=
  ready.stop
end

private theorem counted {xs : List α} {ys : List β} {f : α → Option β}
    (found : xs.mapM f=some ys) : ys.length=xs.length := by
  induction xs generalizing ys with
  | nil => cases found; rfl
  | cons x xs ih =>
    rw [List.mapM_cons] at found
    simp only [bind,Option.bind_eq_some_iff] at found
    obtain ⟨_,_,tail,ok,eq⟩ := found
    cases eq
    exact congrArg Nat.succ (ih ok)

/-- The mounted walker's initial cursor and marker come from the checked
directory and scan. Ordinary execution may read and mutate only the
effect state specified by its instruction contracts. -/
theorem execute (s : PresentedFrame.Shape) (bs cs extra : Nat) (short : 8≤bs)
    (arms : Handlers (M s bs cs extra)) (f : Frame (M s bs cs extra)) (a : Frame (PresentedAdmission.size s))
    (live : Bytes) (p : Plan) (cost : Nat) (defs : List Routine) (e : Effects σ) (finish : σ → Bool)
    (rel : Relation (M s bs cs extra) σ) (initial : σ) (rep : rel [] [] f initial)
    (report : DirectoryMachine.Reports (live.map UInt8.toFin) p.header (registers s a) (p,cost))
    (parsed : DirectoryPosition.parse (live.map UInt8.toFin)=some (p,cost))
    (early : Bool)
    (ready : MountedDirectory.Result s a (p.materialize (live.map UInt8.toFin)) ((PresentedWalk.scanned s bs cs extra).get f) early)
    (result : let d := p.materialize (live.map UInt8.toFin); ProgramFrame.accepted (ReleaseControl.scan d none d.main)=some early)
    (checks : ∀ f s', rel [] [] f s' →
      (readWord f (PresentedWalk.pins s bs cs extra).streamPosition.pin=(PresentedWalk.pins s bs cs extra).streamLength ↔ finish s'=true))
    (defined : let d := p.materialize (live.map UInt8.toFin)
      (d.starts.2.zip d.routines).mapM (ReleaseControl.routine d)=some defs)
    (effects : early=false → let d := p.materialize (live.map UInt8.toFin)
      let pins := PresentedWalk.pins s bs cs extra
      let ops := PresentedWalk.arms s bs cs extra short arms
      EffectsAt pins ops false false (ProgramTokens.source d none (registers s a).bytes.toList) p.main.start
        (TapeWalk.invoke pins ops defs.length) (relative p.main.start e) (ReleaseControl.invoke e defs) rel (AtomPath.Located d false p.main.start)) :
    let d := p.materialize (live.map UInt8.toFin)
    Option.Rel (rel [] []) (run (PresentedWalk.execute s bs cs extra short arms) f)
      (match ReleaseControl.scan d none d.main with
       | .invalid => none
       | .success => some initial
       | .code code => do
         let out ← execList e (ReleaseControl.invoke e defs) [] 0 initial code
         guard (finish out)
         return out) := by
  let d := p.materialize (live.map UInt8.toFin)
  let backing := (registers s a).bytes.toList
  let pins := PresentedWalk.pins s bs cs extra
  let ops := PresentedWalk.arms s bs cs extra short arms
  have status := marker s bs cs extra f a d early ready
  have pref : backing.take live.length=live := by
    have eq := congrArg (List.map UInt8.ofFin) report.input.data
    have size := report.input.size
    simp only [List.length_map] at size
    simpa [DirectoryMachine.wire,List.map_map,Function.comp_def,backing,size] using eq
  have fit := (ScanBounds.directory _ _ _ parsed).spans p.main List.mem_cons_self
  simp only [List.length_map] at fit
  have backingLen : backing.length=cap s := by simp [backing]
  have backingRoom : p.main.start+p.main.size≤backing.length := by
    have := congrArg List.length pref; simp only [List.length_take] at this; omega
  have actual : d.main=(live.drop p.main.start).take p.main.size := ScanDefinitions.spanBytes .. 
  have connected := LiveWindow.decoded d none backing live p.main.start p.main.size pref fit
  rw [←actual] at connected
  change ProgramFrame.accepted (ReleaseControl.scan d none d.main)=some early at result
  change Option.Rel _ _ (match ReleaseControl.scan d none d.main with | .invalid => _ | .success => _ | .code code => _)
  cases main : ReleaseControl.scan d none d.main with
  | invalid => simp [main,ProgramFrame.accepted] at result
  | success =>
    have yes : early=true := by simpa [main,ProgramFrame.accepted,eq_comm] using result
    rw [yes] at status
    rw [PresentedWalk.execute,TapeMain.marker _ _ _ _ _ status]
    exact .some rep
  | code code =>
    have no : early=false := by simpa [main,ProgramFrame.accepted,eq_comm] using result
    rw [no] at status
    have first := (onFrame s bs cs extra f DirectoryMachine.position).trans (congrArg (fun a => DirectoryMachine.val (registers s a) DirectoryMachine.position) ready.2)
    have size := (onFrame s bs cs extra f DirectoryMachine.mainSize).trans (congrArg (fun a => DirectoryMachine.val (registers s a) DirectoryMachine.mainSize) ready.2)
    rw [main] at connected
    simp only [Option.isSome_none] at connected
    cases raw : ProgramTokens.range (ProgramTokens.source d none backing) false p.main.size p.main.start p.main.size ⟨0,0⟩ [] with
    | invalid | success => simp [raw,ScanOffsets.parsed] at connected
    | code tree =>
      have scannedCode : ScanOffsets.code p.main.start tree=code := by
        rw [raw] at connected;exact Parsed.code.inj connected
      have coverage : AtomPath.Covers (AtomPath.Located d false p.main.start) [] tree := by
        intro inner target op leaf
        refine ⟨code,main,?_⟩
        simpa only [List.append_nil,←scannedCode] using leaf.localize p.main.start
      have length : defs.length=p.routines.length := by
        simpa [Plan.materialize] using counted defined
      have count : readWord f pins.routineCount=defs.length :=
        (onFrame s bs cs extra f DirectoryMachine.routines).trans
          ((congrArg (fun a => DirectoryMachine.val (registers s a) DirectoryMachine.routines) ready.2).trans
            (report.routines.symm.trans length.symm))
      have small : defs.length ≤ 255 := by
        rw [length]
        exact Nat.le_trans (ScanBounds.directory _ _ _ parsed).routines (Nat.min_le_right _ _)
      have result := TapeMain.regular d backing pins ops e defs rel finish
        (PresentedWalk.word s bs cs extra DirectoryMachine.position).pin (PresentedWalk.word s bs cs extra DirectoryMachine.mainSize).pin
        p.main.start p.main.size tree f initial rep status (first.trans report.start.symm) (size.trans report.extent.symm)
        backingRoom (by change _≤cap s;rw [←backingLen];exact backingRoom) count small raw checks (effects no) coverage
      have source := LiveWindow.slice backing live p.main.start p.main.size pref fit
      rw [source,←actual,main] at result
      exact result

end RegScript.NanoBase.MountedMain
