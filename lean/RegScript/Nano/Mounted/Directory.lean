import RegScript.Nano.Mounted.Scan
import RegScript.Nano.Scan.Definitions

namespace RegScript.NanoBase.MountedDirectory
open ReleaseControl DirectorySpans CandidateProbe PresentedScan MountedScan

private abbrev cap := PresentedScan.cap

private def verify (d : Directory) (live : Bytes) (pending : Option Bool) : List Span → Option Bool
  | [] => pending
  | r::rs => (ReleaseControl.routine d ((live.drop r.start).take r.size)).bind (fun _ => verify d live pending rs)

private theorem verifies (d : Directory) (live : Bytes) (pending : Option Bool) (xs : List Span) :
    verify d live pending xs=
      ((xs.map (fun r => r.bytes (live.map UInt8.toFin))).mapM (ReleaseControl.routine d)).bind (fun _ => pending) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [verify,ih,List.map_cons,List.mapM_cons,ScanDefinitions.spanBytes]
    cases ReleaseControl.routine d ((live.drop x.start).take x.size) <;> simp [Option.bind_assoc]

private theorem dropMarker {P : α → Bool → Prop} {Q : α → Prop} {x : Option α} {y : Option β} (h : Option.Rel P x (y.map (fun _ => false)))
    (lift : ∀ a, P a false → Q a) : Option.Rel (fun a _ => Q a) x y := by
  cases y with
  | none => cases h; exact .none
  | some b => cases h with | some q => exact .some (lift _ q)

private theorem bindRel {a : Option α} {b : Option β} (h : Option.Rel r a b) (f : α → Option γ) (g : β → Option δ)
    (step : ∀ x y, r x y → Option.Rel q (f x) (g y)) : Option.Rel q (a.bind f) (b.bind g) := by
  cases h with | none => exact .none | some h => exact step _ _ h

def Result (s : PresentedFrame.Shape) (a : Frame (PresentedAdmission.size s)) (d : Directory)
    (g : Frame (PresentedScan.size s)) (early : Bool) :=
  (table s).get g=ProgramFrame.checkedFrame (cap s) (ProgramTokens.source d false (registers s a).bytes.toList) false early ∧
    (retained s).get g=a

set_option maxRecDepth 4096 in
private theorem stages (s : PresentedFrame.Shape) (a : Frame (PresentedAdmission.size s)) (live : Bytes)
    (p : Plan) (cost : Nat) (report : DirectoryMachine.Reports (live.map UInt8.toFin) p.header (registers s a) (p,cost))
    (fit : ScanBounds.Fits p live.length) (slots : List (Indices s)) (f : Frame (PresentedScan.size s))
    (ret : (retained s).get f=a) :
    let d := p.materialize (live.map UInt8.toFin)
    Option.Rel (Result s a d) (run (intervals s slots) f)
      (verify d live (ProgramFrame.accepted (ReleaseControl.scan d false d.main))
        (slots.filterMap fun i => p.routines[i.val]?)) := by
  let d := p.materialize (live.map UInt8.toFin)
  induction slots generalizing f with
  | nil =>
    have hm := MountedScan.window s f a ret live p cost report fit .main p.main report.start report.extent
      (fit.spans _ List.mem_cons_self)
    change Option.Rel (Result s a d) (run (PresentedScan.window s .main) f) (ProgramFrame.accepted (ReleaseControl.scan d false d.main))
    have main : d.main=(live.drop p.main.start).take p.main.size := ScanDefinitions.spanBytes p.main live
    rw [main]
    exact hm
  | cons i is ih =>
    let id := i.castLE (Nat.min_le_right _ 255)
    let count := fun j => (ScanMachine.caller (cap s) (PresentedAdmission.size s+1)).pin ((word s DirectoryMachine.routines).pin j)
    have numeric : (PinnedWord.value count f).toNat=p.routines.length := by
      change DirectoryMachine.val (registers s ((retained s).get f)) DirectoryMachine.routines=_
      rw [ret];exact report.routines.symm
    change Option.Rel _ ((run (checkRoutine s i) f).bind (run (intervals s is))) _
    rw [checkRoutine,DirectoryCode.greater_word _ _ (by have := i.isLt;omega)]
    change Option.Rel _ ((if i.val<(PinnedWord.value count f).toNat then run (PresentedScan.window s (.routine id)) f else run .skip f).bind _) _
    rw [numeric]
    by_cases yes : i.val<p.routines.length
    · let r := p.routines[i.val]
      have span : p.routines[i.val]?=some r := List.getElem?_eq_getElem yes
      have eq := report.spans id yes
      change p.routines[i.val]?=_ at eq
      rw [span] at eq
      have start := congrArg Span.start (Option.some.inj eq)
      have size := congrArg Span.size (Option.some.inj eq)
      have here := MountedScan.window s f a ret live p cost report fit (.routine id) r start size
        (fit.spans r (List.mem_cons_of_mem _ (List.getElem_mem ..)))
      change Option.Rel _ _ (ProgramFrame.accepted (ReleaseControl.scan d true ((live.drop r.start).take r.size))) at here
      rw [ScanDefinitions.routine] at here
      rw [if_pos yes]
      simp only [List.filterMap_cons,span,verify]
      apply bindRel (dropMarker here (fun _ h => h.2))
      intro out _ kept; exact ih out kept
    · rw [if_neg yes,run,Option.bind_some]
      simp only [List.filterMap_cons,List.getElem?_eq_none (by omega : p.routines.length≤i.val)]
      exact ih f ret

/-- Starting after directory admission, every active definition must
scan successfully before the release main can yield a marker or code.
All remaining bytes beyond the authenticated length are immaterial. -/
theorem checked (s : PresentedFrame.Shape) (a : Frame (PresentedAdmission.size s)) (live : Bytes)
    (p : Plan) (cost : Nat) (report : DirectoryMachine.Reports (live.map UInt8.toFin) p.header (registers s a) (p,cost))
    (parsed : DirectoryPosition.parse (live.map UInt8.toFin)=some (p,cost)) (f : Frame (PresentedScan.size s))
    (ret : (retained s).get f=a) :
    let d := p.materialize (live.map UInt8.toFin)
    Option.Rel (Result s a d) (run (intervals s (List.finRange (min (cap s) 255))) f)
      ((d.routines.mapM (ReleaseControl.routine d)).bind fun _ => ProgramFrame.accepted (ReleaseControl.scan d false d.main)) := by
  have fit := ScanBounds.directory _ p cost parsed
  simp only [List.length_map] at fit
  have bound := report.input.fit
  have actual := report.input.size
  simp only [List.length_map] at actual
  change DirectoryMachine.val (registers s a) DirectoryMachine.live≤cap s at bound
  have plenty : p.routines.length≤min (cap s) 255 := by have := fit.routines;omega
  have ran := stages s a live p cost report fit (List.finRange (min (cap s) 255)) f ret
  dsimp only at ran ⊢
  rw [ScanDefinitions.active p.routines _ plenty,verifies] at ran
  exact ran

end RegScript.NanoBase.MountedDirectory
