import RegScript.CSource.Physical.ActivePreflight
import RegScript.ActiveScan

namespace RegScript.CSource.Physical.ActiveWalk
open Driver (Scratch Status)
open ReleaseControl (Directory)
open RoutineDepth (Frames)

namespace Diagnostic

/-- Unlike a descriptor-only result, this observation keeps the status
returned by the first failing rs_walk_step. In particular, it distinguishes
a SUCCESS marker from an invalid routine. -/
private def measure (step : Step.State Unit → Option (Status × Step.State Unit)) :
    Nat → Step.State Unit → Frames → Option Status
  | 0,_,_ => none
  | fuel+1,s,peak =>
    if RoutineScan.selected.loop.pending 0 s.depth.toNat s.pos s.limit then do
      let (status,next) ← step s
      if RoutineScan.selected.loop.reject status then return status
      measure step fuel next (RoutineScan.record peak (RoutineScan.observe next))
    else some .complete

private theorem measure_trace (decoder : ScanEngine.Decoder) (wire : Bytes)
    (fuel : Nat) (s : Step.State Unit) (tag : Status) (t : Step.State Unit)
    (visits : Option (List Frames)) (run : ScanEngine.run decoder wire fuel s = some (tag,t))
    (loop : RoutineWalk.Runs (ScanEngine.step decoder wire) s visits)
    (done_ : visits.isSome → tag = .complete) (peak : Frames) :
    measure (ScanEngine.step decoder wire) fuel s peak = some tag := by
  induction fuel generalizing s visits peak with
  | zero => cases run
  | succ fuel ih =>
    have pending : RoutineScan.selected.loop.pending 0 s.depth.toNat s.pos s.limit =
        RoutineWalk.pending s := by
      rw [RoutineScan.selected_eq,RoutineScan.pending_eq]; rfl
    cases loop with
    | done stop => simp [measure,pending,stop,done_ rfl]
    | @fail _ _ status more failed bad =>
      have reject : RoutineScan.selected.loop.reject status = true := by
        rw [← Bool.not_eq_false,RoutineScan.selected_eq,RoutineScan.reject_eq]
        exact bad
      simp only [ScanEngine.run,failed,bind,Option.bind_some,if_neg bad] at run
      cases run
      simp [measure,pending,more,failed,reject]
    | next more cont inner =>
      simp only [ScanEngine.run,cont,bind,Option.bind_some,if_true] at run
      have good : RoutineScan.selected.loop.reject .more = false := by
        rw [RoutineScan.selected_eq,RoutineScan.reject_eq]
      simp only [measure,pending,more,cont,bind,if_true,Option.bind_some,good,Bool.false_eq_true,if_false]
      exact ih _ _ run inner (by simpa using done_) _

private def routine (scratch : Scratch) (d : Directory) (b : Nat × Bytes) :=
  measure (ScanEngine.step (ReleaseScan.decoder d (some b.1) source) b.2)
    (74*b.2.length+2) (Walk.start b.2 scratch ()) RoutineScan.zero

private theorem routine_eq (scratch : Scratch) (d : Directory) (b : Nat × Bytes) (size : b.2.length ≤ 4000000) :
    routine scratch d b = some (Driver.scanTag (ReleaseRange.status
      (ReleaseControl.scan d (some b.1) b.2 Extensions.reader).status)) := by
  let decoder := ReleaseScan.decoder d (some b.1) source
  obtain ⟨t,run,_⟩ := ScanEngine.run_eq decoder b.2 scratch () size
  obtain ⟨visits,steps,admitted⟩ := RoutineWalk.scan d b.1 b.2 scratch () size source
  have eq := ReleaseScan.root_part source.decode d (some b.1) b.2
  change decoder.grammar.part 0 0 b.2 = _ at eq
  rw [eq] at run
  apply measure_trace decoder b.2 _ _ _ t visits run steps
  intro ok
  have complete := of_decide_eq_true (admitted.symm.trans ok)
  rw [complete]
  rfl

/-- Only a completed routine can be inherited. The source compares
adjacent starts, preserving the new signature at every alias. -/
private def rows (scratch : Scratch) (d : Directory) : Option Nat → List (Nat × Bytes) → Option Bool
  | _, [] => some false
  | previous, b::bs => do
    if previous ≠ some b.1 then
      match ← routine scratch d b with
      | .complete => pure ()
      | .marker => return true
      | _ => none
    rows scratch d (some b.1) bs

private def marker : ReleaseControl.Definitions → Bool
  | .success => true
  | .ready _ => false

private theorem rows_eq (scratch : Scratch) (d : Directory) (prev : Option (Nat × Bytes))
    (spans : List (Nat × Bytes)) (adj : ReleaseDirectory.Adjacent prev spans)
    (stored : ∀ p, prev = some p → ∃ code, ReleaseControl.scan d (some p.1) p.2 Extensions.reader = .code code)
    (bounded : ∀ b ∈ spans, b.2.length ≤ 4000000) :
    rows scratch d (prev.map Prod.fst) spans =
      (ReleaseControl.scanDefinitions ReleaseControl.summarize
        (fun b => ReleaseControl.scan d (some b.1) b.2 Extensions.reader) spans).map marker := by
  induction spans generalizing prev with
  | nil => rfl
  | cons b bs ih =>
    have reuse (eq : prev.map Prod.fst = some b.1) :
        ∃ code, ReleaseControl.scan d (some b.1) b.2 Extensions.reader = .code code := by
      obtain ⟨a,at_,same⟩ := Option.map_eq_some_iff.mp eq
      rw [← adj.1 a at_ same]
      exact stored a at_
    rw [rows,ReleaseControl.scanDefinitions,routine_eq scratch d b (bounded b (by simp))]
    cases read : ReleaseControl.scan d (some b.1) b.2 Extensions.reader with
    | invalid | success =>
      all_goals
        have different : prev.map Prod.fst ≠ some b.1 := by
          intro eq
          obtain ⟨_,ok⟩ := reuse eq
          rw [read] at ok
          cases ok
        rw [if_pos different]
        rfl
    | code code =>
      have next := ih (some b) adj.2 (by intro p same; cases same; exact ⟨_,read⟩)
        (fun a h => bounded a (List.mem_cons_of_mem _ h))
      have go : rows scratch d (some b.1) bs =
          (ReleaseControl.scanDefinitions ReleaseControl.summarize
            (fun b => ReleaseControl.scan d (some b.1) b.2 Extensions.reader) bs).map marker := next
      rw [go]
      cases ReleaseControl.scanDefinitions ReleaseControl.summarize
          (fun b => ReleaseControl.scan d (some b.1) b.2 Extensions.reader) bs with
      | none => split <;> rfl
      | some result => cases result <;> split <;> rfl

/-- The directory charge always fits the UINT32_MAX used by the public
diagnostic, independently of the declared spend budget. -/
private theorem payable {program : Bytes} {d : Directory} {cost : Nat}
    (parsed : ReleaseDirectory.parse program = some (d,cost)) : cost ≤ UInt32.size - 1 := by
  simp only [ReleaseDirectory.parse,ReleaseDirectory.layout,bind,Option.bind_eq_some_iff] at parsed
  obtain ⟨⟨header,_⟩,read,⟨_,_,_⟩,_,_,_,⟨_,_⟩,_,⟨_,_⟩,_,eq⟩ := parsed
  cases eq
  obtain ⟨banks,routines,_⟩ := Compute.header_valid read
  change header.banks + header.routines ≤ 4294967295
  omega

def scan (scratch : Scratch) (program : Bytes) : Option Bool :=
  ReleaseDirectory.withDirectory (UInt32.size - 1) program fun d _ => do
    if ← rows scratch d none (d.starts.2.zip d.routines) then return true
    match ← BatchScratch.preflight scratch d source with
    | (.complete,_) => some false
    | (.marker,_) => some true
    | _ => none

theorem scan_eq (scratch : Scratch) (program : Bytes) (size : program.length ≤ 4000000) :
    scan scratch program = ReleaseHost.scan program := by
  rw [scan,ReleaseDirectory.withDirectory_eq,ReleaseHost.scan,ReleaseHost.scanUsing]
  cases parsed : ReleaseDirectory.parse program with
  | none => rfl
  | some pair =>
    obtain ⟨d,cost⟩ := pair
    have routines := rows_eq scratch d none _ (ReleaseDirectory.parsed_adjacent parsed)
      (by intros; contradiction) (DeclaredBody.body_bound parsed size)
    change rows scratch d none _ = (ReleaseControl.definitionsUsing Extensions.reader d).map marker at routines
    have mainSize := Nat.le_trans (ReleaseDirectory.slice_size parsed d.main (by simp)) size
    have main := BatchScratch.preflight_status scratch d mainSize source
    rw [DeclaredBody.classify_eq scratch d mainSize source,
      show source.decode = Extensions.reader from rfl] at main
    simp only [guard,payable parsed,if_true,bind,pure,Option.bind_some,routines,main]
    cases ReleaseControl.definitionsUsing Extensions.reader d with
    | none => rfl
    | some result =>
      cases result with
      | success => rfl
      | ready defs =>
        cases ReleaseControl.scan d none d.main Extensions.reader <;> rfl

end Diagnostic
end RegScript.CSource.Physical.ActiveWalk
