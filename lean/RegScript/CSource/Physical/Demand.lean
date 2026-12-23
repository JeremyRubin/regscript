import RegScript.CSource.Physical.Body
import RegScript.CSource.Directory.Bounds

namespace RegScript.CSource.PhysicalBody
open DeclaredWorkspace (Workspace)
open BatchCursor (Request)
open DeclaredBody (Def)

/-- An invalid scan and a success marker both stop before storage
selection. The peak is computed on the entire scanned main program. -/
def deniedIn (w : Workspace) (d : ReleaseDirectory.Directory) : Option Request :=
  match ReleaseControl.scan d false d.main with
  | .code code =>
    BatchCursor.denied w (d.banks.any ReleaseDirectory.Bank.array)
      (BatchScratch.peak code) d.bankBytes
  | _ => none

def denied (w : Workspace) (program : Bytes) (ticks : Nat) : Option Request := do
  let a ← ReleaseDirectory.admit ReleaseReplay.definition ticks program
  deniedIn w a.directory

theorem denied_native (scratch : Driver.Scratch) (w : Workspace)
    (program : Bytes) (ticks : Nat) (size : program.length ≤ 4000000) :
    denied w program ticks =
      (ReleaseDirectory.nativeAdmit (DeclaredBody.definition scratch) ticks program).bind
        fun a => deniedIn w a.directory := by
  rw [denied, ReleaseDirectory.native_admit_eq]
  unfold ReleaseDirectory.admit
  cases parsed : ReleaseDirectory.parse program with
  | none => rfl
  | some pair =>
    obtain ⟨d,cost⟩ := pair
    have span := ReleaseDirectory.slice_size parsed
    by_cases funded : cost ≤ ticks
    · simp only [bind,guard,funded,if_true,pure,Option.bind_some]
      rw [DeclaredBody.definitions_eq scratch d.routines
        (fun b mem => Nat.le_trans (span b (by simp [mem])) size)]
      cases d.routines.mapM ReleaseReplay.definition <;> rfl
    · simp [guard,funded,failure,bind]

/-- An unsuccessful owned allocation reports its request. In every
other case the ordinary interpreter determines the exact receipt,
including rejection. No availability assumption is needed. -/
theorem report_eq (engine : Engine) (model : MainAgrees engine) (ops : CellServices engine)
    (order : BatchCursor.Order) (w : Workspace) (scratch : Driver.Scratch)
    (host : ReleaseMachine.Host) (program stream : Bytes) (entry : PooledEntry.Receipt)
    (size : program.length ≤ 4000000) :
    report engine order w scratch host program stream entry =
      some (match denied w program entry.remaining.toNat with
      | some request => .failed request
      | none => .done ((ReleaseInterpreter.run host program stream entry.remaining.toNat).map
          (ReleaseInterpreter.bodyReceipt entry))) := by
  rw [← run_eq_of_main engine model ops order (BatchCursor.supplied w)
    (BatchCursor.supplied_available w) scratch host program stream entry size,
    denied_native scratch _ _ _ size,
    ← ReleaseDirectory.complete_eq _ (DeclaredBody.marker scratch), run]
  unfold report
  split
  · rename_i h
    rw [h]
    rfl
  · rename_i dir left h
    obtain ⟨paid,hp,_⟩ := paid_at entry left (ReleaseDirectory.admitted_marker h)
    rw [h,hp];rfl
  · rename_i a proof
    have h := ReleaseDirectory.admitted_ready proof
    have projected := congrArg (fun x : Option (ReleaseDirectory.Admission Def) =>
      x.bind ReleaseDirectory.Admission.complete) proof
    rw [projected]
    simp only [Option.bind_some,ReleaseDirectory.Admission.complete]
    obtain ⟨cost,parsed,paid,remaining,_⟩ := DeclaredBody.admission_of_native h
    have mainSize := Nat.le_trans (ReleaseDirectory.slice_size parsed a.directory.main (by simp)) size
    obtain ⟨n,ran⟩ := BatchScratch.preflight_status scratch a.directory mainSize
    obtain ⟨funded,hp,_⟩ := paid_at entry a.remaining (by omega)
    simp only [stage,hp,ran,DequeControl.scan_eq,DeclaredBody.classify_eq _ _ mainSize,
      deniedIn]
    cases sc : ReleaseControl.scan a.directory false a.directory.main with
    | success | invalid => rfl
    | code code =>
      simp only [ReleaseControl.Parsed.status,ReleaseRange.status,Driver.scanTag,
        BatchScratch.returned_peak mainSize sc ran,← BatchCursor.denied_eq]
      cases alloc : BatchCursor.reserve w (a.directory.banks.any ReleaseDirectory.Bank.array)
          (BatchScratch.peak code) a.directory.bankBytes with
      | none => rfl
      | some backing =>
        rw [BatchCursor.reserve_supplied alloc]
        simp only [BatchCursor.release_eq alloc,BatchCursor.supplied,bind,Option.bind_some]
        rw [BatchCursor.main_eq order scratch _ (ops _ _ _) _ _ _ mainSize sc
          (Nat.le_of_eq (BatchCursor.reserve_slots alloc).symm)]
        rfl

theorem denied_bounds {w : Workspace} {program : Bytes} {ticks : Nat} {q : Request}
    (failed : denied w program ticks = some q) :
    0 < q.bytes ∧ q.bytes ≤ 520000 ∧ w.malloc q.bytes = none := by
  simp only [denied,ReleaseDirectory.admit,bind,Option.bind_eq_some_iff] at failed
  obtain ⟨a,⟨⟨d,cost⟩,parsed,_,_,_,_,formed⟩,atMain⟩ := failed
  cases formed
  change deniedIn w d = some q at atMain
  unfold deniedIn at atMain
  cases sc : ReleaseControl.scan d false d.main with
  | success | invalid => rw [sc] at atMain; contradiction
  | code code =>
    have bounds := DeclaredWorkspace.plan_bounds (ReleaseDirectory.parse_plan parsed)
    have peak := BatchScratch.scan_bound d false d.main.length 0 ⟨0,0⟩
      d.main [] code sc (by simp [BatchScratch.peak])
    simp only [sc,BatchCursor.denied,Bool.and_eq_true,Bool.or_eq_true,
      decide_eq_true_eq,Option.isNone_iff_eq_none] at atMain
    split at atMain
    · rename_i ok
      cases atMain
      refine ⟨?_,by dsimp only; omega,ok.2⟩
      exact ok.1.elim (fun h => Nat.add_pos_right _ (bounds.2.2 h)) (fun h => by dsimp only; omega)
    · contradiction

theorem available {w : Workspace} (ok : w.available) (program : Bytes) (ticks : Nat) :
    denied w program ticks = none := by
  cases failed : denied w program ticks with
  | none => rfl
  | some q =>
    obtain ⟨lo,hi,null⟩ := denied_bounds failed
    obtain ⟨_,success⟩ := ok q.bytes hi lo
    rw [success] at null
    contradiction

end RegScript.CSource.PhysicalBody
