import RegScript.Nano.Mounted.Main
import RegScript.Nano.Control.TapeCall

namespace RegScript.NanoBase.MountedRoutine
open ReleaseControl DirectorySpans TapeWalk TapeRefinement MountedScan TapeInvocation

private theorem pick (bind : α → Option β) (xs : List α) (ys : List β) (ok : xs.mapM bind=some ys)
    (n : Nat) (present : n<xs.length) : ∃ y, ys[n]?=some y ∧ bind xs[n]=some y := by
  induction xs generalizing ys n with
  | nil => contradiction
  | cons x xs ih =>
    rw [List.mapM_cons] at ok
    cases head : bind x with
    | none => simp [head] at ok
    | some y =>
      cases tail : xs.mapM bind with
      | none => simp [head,tail] at ok
      | some rest =>
        simp only [head,tail,Bind.bind,Option.bind_some,pure,Option.some.injEq] at ok
        subst ys
        cases n with
        | zero => exact ⟨y,rfl,head⟩
        | succ n => exact ih rest tail n (by simpa using present)

theorem admitted (d : Directory) (backing live : Bytes) (span : Span) (r : Routine)
    (prefix_ : backing.take live.length=live) (room : span.start+span.size≤live.length)
    (decoded : ReleaseControl.routine d (span.start,(live.drop span.start).take span.size)=some r) :
    ∃ code, ProgramTokens.range (ProgramTokens.source d (some span.start) backing) true span.size span.start span.size ⟨0,0⟩ []=.code code := by
  have source := LiveWindow.decoded d (some span.start) backing live span.start span.size prefix_ room
  unfold ReleaseControl.routine ReleaseControl.routineUsing at decoded
  dsimp only at decoded
  rw [←source] at decoded
  simp only [Option.isSome_some] at decoded
  cases raw : ProgramTokens.range (ProgramTokens.source d (some span.start) backing) true span.size span.start span.size ⟨0,0⟩ [] with
  | invalid | success => simp [raw,ScanOffsets.parsed] at decoded
  | code tree => exact ⟨tree,rfl⟩

/-- Select a release routine from the very directory and admitted
definition list used by the outer walker. All raw CALLs and BATCH
visits share this dispatcher and keep the caller's mutable state. -/
theorem invoke (s : PresentedFrame.Shape) (bs cs extra : Nat) (short : 8≤bs)
    (handlers : Handlers (PresentedWalk.size s bs cs extra)) (f : Frame (PresentedWalk.size s bs cs extra))
    (a : Frame (PresentedAdmission.size s)) (live : Bytes) (p : Plan) (cost : Nat) (defs : List Routine) (fuel : Nat) (e : Effects σ)
    (rel : Relation (PresentedWalk.size s bs cs extra) σ) (id : Fin 255) (active : id.val<p.routines.length)
    (refs : Ordinals (PresentedWalk.size s bs cs extra)) (os : List Nat) (ifs : Nat) (initial : σ)
    (held : rel refs os f initial)
    (retained : (PresentedScan.retained s).get ((PresentedWalk.scanned s bs cs extra).get f)=a)
    (report : DirectoryMachine.Reports (live.map UInt8.toFin) p.header (registers s a) (p,cost))
    (parsed : DirectoryPosition.parse (live.map UInt8.toFin)=some (p,cost))
    (deep : refs.length≤RoutineDepth.repeatLimit ∧ ifs≤RoutineDepth.conditionalLimit)
    (defined : let d := p.materialize (live.map UInt8.toFin); (d.starts.2.zip d.routines).mapM (ReleaseControl.routine d)=some defs)
    (effects : let d := p.materialize (live.map UInt8.toFin)
      let pins := PresentedWalk.pins s bs cs extra
      let ops := PresentedWalk.arms s bs cs extra short handlers
      let base := p.routines[id.val].start
      EffectsAt pins ops true false (ProgramTokens.source d none (registers s a).bytes.toList) base
        (TapeWalk.invoke pins ops fuel) (relative base (e.callee id.val)) (ReleaseControl.invokeFuel e defs fuel) rel (AtomPath.Located d true base)) :
    Option.Rel (rel refs os) (run (ControlBranch.lower (TapeWalk.invoke (PresentedWalk.pins s bs cs extra)
      (PresentedWalk.arms s bs cs extra short handlers) (fuel+1) refs ifs id)) f) (ReleaseControl.invokeFuel e defs (fuel+1) os ifs id initial) := by
  let d := p.materialize (live.map UInt8.toFin)
  let backing := (registers s a).bytes.toList
  let span := p.routines[id.val]
  have drop : backing.take live.length=live := by
    have eq := congrArg (List.map UInt8.ofFin) report.input.data
    have size := report.input.size
    simp only [List.length_map] at size
    simpa [DirectoryMachine.wire,List.map_map,Function.comp_def,backing,size] using eq
  have spanEnd := (ScanBounds.directory _ _ _ parsed).spans span (List.mem_cons_of_mem _ (List.getElem_mem ..))
  simp only [List.length_map] at spanEnd
  have cap : span.start+span.size≤backing.length := by have q := congrArg List.length drop; simp only [List.length_take] at q;omega
  have selected := report.spans id active
  change p.routines[id.val]?=_ at selected
  rw [List.getElem?_eq_getElem active] at selected
  have eq := Option.some.inj selected
  have inDefs : id.val<(d.starts.2.zip d.routines).length := by simpa [d,Plan.materialize] using active
  obtain ⟨r,found,ok⟩ := pick (ReleaseControl.routine d) _ defs defined id.val inDefs
  have body : (d.starts.2.zip d.routines)[id.val] = (span.start,(live.drop span.start).take span.size) := by
    simp [d,Plan.materialize,List.zip_map',span,ScanDefinitions.spanBytes]
  rw [body] at ok
  obtain ⟨code,checked⟩ := admitted d backing live span r drop spanEnd ok
  have slice := LiveWindow.slice backing live span.start span.size drop spanEnd
  have physical (row : DirectoryMachine.Row) :
      readWord f (PresentedWalk.word s bs cs extra row).pin=DirectoryMachine.val (registers s a) row :=
    (MountedMain.onFrame s bs cs extra f row).trans (congrArg (fun a => DirectoryMachine.val (registers s a) row) retained)
  apply TapeInvocation.invoke d backing _ _ e defs fuel rel id span.start span.size code refs os ifs f initial held
  · exact (physical (DirectoryMachine.routineRow id 0)).trans (congrArg Span.start eq).symm
  · exact (physical (DirectoryMachine.routineRow id 1)).trans (congrArg Span.size eq).symm
  · exact cap
  · change span.start+span.size≤PresentedScan.cap s
    have n : backing.length=PresentedScan.cap s := by simp [backing]
    rw [←n];exact cap
  · exact deep
  · rw [slice,ok]; exact found
  · exact checked
  · exact effects
  · intro inner target op leaf
    have inRoot : (span.start,(live.drop span.start).take span.size)∈d.starts.2.zip d.routines := by
      rw [←body]
      exact List.getElem_mem ..
    have shaped := TapeInvocation.routine d backing span.start span.size code cap checked
    rw [slice,ok] at shaped
    have root := congrArg Routine.code (Option.some.inj shaped)
    exact ⟨_,inRoot,r,ok,inner,os,rfl,root ▸ leaf.localize span.start⟩

end RegScript.NanoBase.MountedRoutine
