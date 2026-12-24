import RegScript.Nano.Mounted.Scan
import RegScript.Nano.Scan.Definitions
import RegScript.Nano.Control.Control

namespace RegScript.NanoBase.MountedDirectory
open ReleaseControl DirectorySpans CandidateProbe PresentedScan MountedScan

private abbrev cap := PresentedScan.cap

private def verify (d : Directory) (live : Bytes) (pending : Option Bool) (xs : List Span) :=
  (scanDefinitions summarize (fun body => ReleaseControl.scan d (some body.1) body.2)
    (xs.map (fun r => (r.start,r.bytes (live.map UInt8.toFin))))).bind (ScanDefinitions.finish pending)

private theorem weaken {x : Option α} {y : Option β} (h : Option.Rel p x y)
    (lift : ∀ a b, p a b → q a b) : Option.Rel q x y := by
  cases h with | none => exact .none | some h => exact .some (lift _ _ h)

private theorem bindRel {a : Option α} {b : Option β} (h : Option.Rel r a b) (f : α → Option γ) (g : β → Option δ)
    (step : ∀ x y, r x y → Option.Rel q (f x) (g y)) : Option.Rel q (a.bind f) (b.bind g) := by
  cases h with | none => exact .none | some h => exact step _ _ h

def Result (s : PresentedFrame.Shape) (a : Frame (PresentedAdmission.size s)) (d : Directory)
    (g : Frame (PresentedScan.size s)) (early : Bool) :=
  (if early then g (earlyPin s)=true else
    (table s).get g=ProgramFrame.checkedFrame (cap s) (ProgramTokens.source d none (registers s a).bytes.toList) false false) ∧
    (retained s).get g=a

theorem Result.stop {s a d g early} (ready : Result s a d g early) :
    g (earlyPin s)=early := by
  cases early with
  | true => exact ready.1
  | false =>
    have tableEq : (table s).get g=ProgramFrame.checkedFrame (cap s)
        (ProgramTokens.source d none (registers s a).bytes.toList) false false := ready.1
    exact (congrFun tableEq (ProgramFrame.stopPin _)).trans (ProgramFrame.checked_stop ..)

set_option maxRecDepth 4096 in
private theorem stages (s : PresentedFrame.Shape) (a : Frame (PresentedAdmission.size s)) (live : Bytes)
    (p : Plan) (cost : Nat) (report : DirectoryMachine.Reports (live.map UInt8.toFin) p.header (registers s a) (p,cost))
    (fit : ScanBounds.Fits p live.length) (valid : BatchPolicy.Valid (p.materialize (live.map UInt8.toFin)))
    (slots : List (Indices s)) (f : Frame (PresentedScan.size s))
    (ret : (retained s).get f=a) :
    let d := p.materialize (live.map UInt8.toFin)
    Option.Rel (Result s a d) (run (intervals s slots) f)
      (verify d live (ProgramFrame.accepted (ReleaseControl.scan d none d.main))
        (slots.filterMap fun i => p.routines[i.val]?)) := by
  let d := p.materialize (live.map UInt8.toFin)
  induction slots generalizing f with
  | nil =>
    have hm := MountedScan.window s f a ret live p cost report valid .main p.main report.start report.extent
      (fit.spans _ List.mem_cons_self)
    change Option.Rel (Result s a d) (run (PresentedScan.window s .main) f) (ProgramFrame.accepted (ReleaseControl.scan d none d.main))
    have main : d.main=(live.drop p.main.start).take p.main.size := ScanDefinitions.spanBytes p.main live
    rw [main]
    apply weaken hm
    intro g early ok
    cases early with
    | false => exact ⟨ok.1,ok.2⟩
    | true => exact ⟨(congrFun ok.1 (ProgramFrame.stopPin _)).trans (ProgramFrame.checked_stop ..),ok.2⟩
  | cons i is ih =>
    let id := i.castLE (Nat.min_le_right _ 255)
    let count := fun j => (ScanMachine.caller (cap s) (PresentedAdmission.size s+1)).pin ((word s DirectoryMachine.routines).pin j)
    have numeric : (PinnedWord.value count f).toNat=p.routines.length := by
      change DirectoryMachine.val (registers s ((retained s).get f)) DirectoryMachine.routines=_
      rw [ret];exact report.routines.symm
    rw [intervals,run,DirectoryCode.greater_word _ _ (by have := i.isLt;omega)]
    change Option.Rel _ (Option.bind (if i.val<(PinnedWord.value count f).toNat then _ else _) _) _
    rw [numeric]
    by_cases yes : i.val<p.routines.length
    · let r := p.routines[i.val]
      have span : p.routines[i.val]?=some r := List.getElem?_eq_getElem yes
      have eq := report.spans id yes
      change p.routines[i.val]?=_ at eq
      rw [span] at eq
      have start := congrArg Span.start (Option.some.inj eq)
      have size := congrArg Span.size (Option.some.inj eq)
      have here := MountedScan.window s f a ret live p cost report valid (.routine id) r start size
        (fit.spans r (List.mem_cons_of_mem _ (List.getElem_mem ..)))
      change Option.Rel _ _ (ProgramFrame.accepted (ReleaseControl.scan d (some r.start) ((live.drop r.start).take r.size))) at here
      rw [if_pos yes]
      simp only [List.filterMap_cons,span,verify,List.map_cons,ScanDefinitions.step,ScanDefinitions.spanBytes]
      apply bindRel here
      intro out early ok
      have flag : out (earlyPin s)=early :=
        (congrFun ok.1 (ProgramFrame.stopPin _)).trans (ProgramFrame.checked_stop ..)
      rw [run,flag]
      cases early with
      | true => exact .some ⟨flag,ok.2⟩
      | false => simpa only [verify,ScanDefinitions.spanBytes,Bool.false_eq_true,if_false] using ih out ok.2
    · rw [if_neg yes]
      simp only [List.filterMap_cons,List.getElem?_eq_none (by omega : p.routines.length≤i.val)]
      let g : Frame (PresentedScan.size s) := fun j => if j=earlyPin s then false else f j
      have flag : g (earlyPin s)=false := if_pos rfl
      have kept : (retained s).get g=a := by
        rw [←ret]
        funext j
        have off : (retained s).pin j ≠ earlyPin s := by
          intro eq
          have same := congrArg Fin.val eq
          change 0+((admission s).pin j).val = inputs s + _ at same
          have bound : ((admission s).pin j).val < inputs s := ((admission s).pin j).isLt
          omega
        exact if_neg off
      change Option.Rel _ (run (.branch (earlyPin s) .skip (intervals s is)) g) _
      rw [run,flag,if_neg (by decide : ¬ false=true)]
      exact ih g kept

/-- Starting after directory admission, the first marker in any
active routine or main determines the result.
All remaining bytes beyond the authenticated length are immaterial. -/
theorem checked (s : PresentedFrame.Shape) (a : Frame (PresentedAdmission.size s)) (live : Bytes)
    (p : Plan) (cost : Nat) (report : DirectoryMachine.Reports (live.map UInt8.toFin) p.header (registers s a) (p,cost))
    (parsed : DirectoryPosition.parse (live.map UInt8.toFin)=some (p,cost)) (f : Frame (PresentedScan.size s))
    (ret : (retained s).get f=a) :
    let d := p.materialize (live.map UInt8.toFin)
    Option.Rel (Result s a d) (run (intervals s (List.finRange (min (cap s) 255))) f)
      (ScanDefinitions.decision d) := by
  have fit := ScanBounds.directory _ p cost parsed
  simp only [List.length_map] at fit
  have bound := report.input.fit
  have actual := report.input.size
  simp only [List.length_map] at actual
  change DirectoryMachine.val (registers s a) DirectoryMachine.live≤cap s at bound
  have plenty : p.routines.length≤min (cap s) 255 := by have := fit.routines;omega
  have valid : BatchPolicy.Valid (p.materialize (live.map UInt8.toFin)) := by
    apply Control.valid (program := live) (cost := cost)
    rw [ReleaseDirectory.parse,← DirectorySpans.parse_eq,← DirectoryPosition.parse_eq,parsed]
    rfl
  have ran := stages s a live p cost report fit valid (List.finRange (min (cap s) 255)) f ret
  dsimp only at ran ⊢
  rw [ScanDefinitions.active p.routines _ plenty] at ran
  simpa only [verify,ScanDefinitions.decision,definitionsUsing,Plan.materialize,List.zip_map'] using ran

end RegScript.NanoBase.MountedDirectory
