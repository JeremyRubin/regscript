import RegScript.ReleaseReplayCorrect
import RegScript.CSource.Physical.ActiveEngine
import RegScript.CSource.Physical.Receipt
import RegScript.CSource.Batch.Request
import RegScript.CSource.Batch.Release

namespace RegScript.CSource.PhysicalBody
open ReleaseControl
open Extensions
open PooledEntry (Receipt)

private theorem calls {view : σ → τ} {p : Effects σ} {q : Effects τ} (project : Projects view p q)
    (defs : List Routine) (fuel : Nat) :
    ProjectsCall view (invokeFuel p defs fuel) (invokeFuel q defs fuel) := by
  induction fuel with
  | zero => intro _ _ _ _; rfl
  | succ fuel ih =>
    intro ords ifs id s
    rw [invokeFuel,invokeFuel]
    cases defs[id]? with
    | none => rfl
    | some r =>
      by_cases fits : r.peak.loops + ords.length ≤ RoutineDepth.repeatLimit ∧
          r.peak.branches + ifs ≤ RoutineDepth.conditionalLimit
      · simp only [bind,Option.bind_some,guard,if_pos fits,pure]
        exact list_project (project.callee id) ih ords ifs s r.code
      · simp [bind,guard,fits,failure]

/-- The projection applies to all parsed code, including both kinds of
routine calls, arbitrary loop nesting and the restore mask. -/
theorem activeMain {ctx : Physical.Invocation} (tx : TxGet.Context) (d : Directory)
    (host : ReleaseMachine.Host) (defs : List Routine) (main : List Instr)
    (m : Physical.Machine ctx) :
    let p := Physical.activeEngine tx d host
    let q := (Extensions.services tx host).located d
    (execList p (invoke p defs) [] 0 m main).map Physical.view =
      execList q (invoke q defs) [] 0 (Physical.view m) main := by
  have project := Physical.activeEngine_projects (ctx := ctx) tx d host
  exact list_project project (calls project defs defs.length) [] 0 m main

/-- A routine summary supplies the depth check. Execution fetches the
original span by ID, including aliases, then reads each visited header
at its absolute location through the same reader used by preflight. -/
private def replayFuel (reader : FrameReader) (d : Directory) (e : Effects σ)
    (defs : List Routine) : Nat → Invoke σ
  | 0, _, _, _, _ => none
  | fuel+1, ords, ifs, id, s => do
    let r ← defs[id]?
    let (start,wire) ← (d.starts.2.zip d.routines)[id]?
    guard (r.peak.loops + ords.length ≤ RoutineDepth.repeatLimit ∧
      r.peak.branches + ifs ≤ RoutineDepth.conditionalLimit)
    ReleaseReplay.range d (some start) (e.callee id) (replayFuel reader d e defs fuel)
      wire.length 0 ⟨0,0⟩ wire ords ifs s reader

private theorem checked_span {reader : FrameReader} {d : Directory} {defs : List Routine}
    (ready : definitionsUsing reader d = some (.ready defs)) (id : Nat)
    {r : Routine} (found : defs[id]? = some r) :
    ∃ start wire, (d.starts.2.zip d.routines)[id]? = some (start,wire) ∧
      scan d (some start) wire reader = .code r.code := by
  have checked := (ready_iff _ _ _ _).mp ready
  clear ready
  generalize d.starts.2.zip d.routines = spans at checked ⊢
  induction spans generalizing defs id with
  | nil => cases checked; simp at found
  | cons span spans ih =>
    simp only [List.mapM_cons,bind,Option.bind_eq_some_iff] at checked
    obtain ⟨head,read,tail,mapped,last⟩ := checked
    cases last
    cases id with
    | zero =>
      cases found
      unfold routineUsing at read
      split at read <;> try contradiction
      rename_i code parsed
      cases read
      exact ⟨span.1,span.2,rfl,parsed⟩
    | succ id => exact ih id found mapped

private theorem replayFuel_eq (reader : FrameReader) (d : Directory) (e : Effects σ)
    (defs : List Routine) (ready : definitionsUsing reader d = some (.ready defs)) (fuel : Nat) :
    replayFuel reader d e defs fuel = invokeFuel e defs fuel := by
  induction fuel with
  | zero => rfl
  | succ fuel ih =>
    funext ords ifs id s
    rw [replayFuel,invokeFuel,ih]
    cases found : defs[id]? with
    | none => rfl
    | some r =>
      obtain ⟨start,wire,span,scanned⟩ := checked_span ready id found
      simp only [bind,Option.bind_some,span]
      by_cases fits : r.peak.loops + ords.length ≤ RoutineDepth.repeatLimit ∧
          r.peak.branches + ifs ≤ RoutineDepth.conditionalLimit
      · simp only [guard,if_pos fits,pure,Option.bind_some]
        exact (ReleaseReplay.range_eq d (some start) (e.callee id) _ _ _ _ _ [] _ scanned ords ifs s).symm
      · simp [guard,fits,failure]

/-- Main execution walks bytes, with a recursive byte reader for each
direct and batched call. The scanned instruction trees are proof data. -/
def replay (reader : FrameReader) (d : Directory) (e : Effects σ)
    (defs : List Routine) (s : σ) : Option σ :=
  ReleaseReplay.range d none e (replayFuel reader d e defs defs.length)
    d.main.length 0 ⟨0,0⟩ d.main [] 0 s reader

theorem replay_eq {reader : FrameReader} {d : Directory} {defs : List Routine}
    {main : List Instr} (ready : definitionsUsing reader d = some (.ready defs))
    (scanned : scan d none d.main reader = .code main) (e : Effects σ) (s : σ) :
    replay reader d e defs s = execList e (invoke e defs) [] 0 s main := by
  rw [replay,replayFuel_eq _ _ _ _ ready]
  exact (ReleaseReplay.range_eq d none e _ _ _ _ _ [] _ scanned [] 0 s).symm

private def retained (s : ReleaseMachine.State) : Option ReleaseMachine.State := do
  guard s.stream.isEmpty
  return s

private theorem finish_active {backing : BatchCursor.Storage} {bytes : Nat} (entry : Receipt)
    (result : Option (Physical.Machine ⟨entry.remaining.toNat,backing,bytes⟩)) :
    (do
      let m ← result
      guard m.stream.isEmpty
      return PhysicalReceipt.observe entry m) =
    ((result.map Physical.view).bind retained).map (ReleaseInterpreter.bodyReceipt entry) := by
  cases result with
  | none => rfl
  | some m =>
    cases h : m.stream <;> simp [retained,PhysicalReceipt.observe_eq,Physical.view,guard,failure,h]

/-- Allocation and release occur only on the ordinary path. The scan
has already settled markers in the definitions and the main body. -/
private def stageActive (tx : TxGet.Context) (order : BatchCursor.Order)
    (w : DeclaredWorkspace.Workspace) (host : ReleaseMachine.Host) (stream : Bytes)
    (entry : Receipt) (paid : Charge.Funded entry.remaining.toNat) (d : Directory)
    (bounds : ∀ arena, let t := DeclaredWorkspace.table d arena
      t.valid ∧ t.fits (DeclaredWorkspace.viewBytes d) ∧ DeclaredWorkspace.viewBytes d ≤ 522000)
    (reader : FrameReader) (defs : List Routine) : Option Receipt := do
  let backing ← BatchCursor.reserve w (d.banks.any ReleaseDirectory.Bank.array)
    d.cursorBanks.length (DeclaredWorkspace.arenaBytes d)
  let ctx : Physical.Invocation := ⟨entry.remaining.toNat,backing,DeclaredWorkspace.viewBytes d⟩
  let m := Physical.startIn order ctx w.resident (DeclaredWorkspace.table d backing.bank)
    (bounds _) paid stream
  let p := Physical.activeEngine tx d host
  let result := replay reader d p defs m
  let _ ← BatchCursor.release backing
  let final ← result
  guard final.stream.isEmpty
  return PhysicalReceipt.observe entry final

private theorem stage_eq (tx : TxGet.Context) (order : BatchCursor.Order)
    (w : DeclaredWorkspace.Workspace) (available : w.available)
    (host : ReleaseMachine.Host) {program : Bytes} (stream : Bytes)
    (entry : Receipt) (paid : Charge.Funded entry.remaining.toNat) (d : Directory)
    {cost : Nat} (parsed : ReleaseDirectory.parse program = some (d,cost))
    {reader : FrameReader} {defs : List Routine} {main : List Instr}
    (ready : definitionsUsing reader d = some (.ready defs))
    (scanned : scan d none d.main reader = .code main) :
    stageActive tx order w host stream entry paid d (DeclaredBanks.table_bounds parsed) reader defs =
      (let e := (Extensions.services tx host).located d
       let start := ReleaseInterpreter.initial d stream paid.work.remaining.toNat
       ((execList e (invoke e defs) [] 0 start main).bind retained).map
         (ReleaseInterpreter.bodyReceipt entry)) := by
  obtain ⟨arena,backed⟩ := DeclaredWorkspace.backing_exists parsed w available
  rw [← BatchCursor.reserve_bank w _ d.cursorBanks.length] at backed
  obtain ⟨backing,alloc,_⟩ := Option.map_eq_some_iff.mp backed
  simp only [stageActive,alloc,bind,Option.bind_some,BatchCursor.release_eq alloc]
  apply (finish_active entry _).trans
  rw [replay_eq ready scanned,activeMain,Physical.startIn_view,DeclaredWorkspace.initial_view]
  simp only [BatchCursor.reserve_slots alloc]
  rfl

/-- Select a single frame reader for the entire declaration and execution
pass. A marker returns the paid receipt before workspace allocation. -/
def runActive (tx : TxGet.Context) (reader : FrameReader) (order : BatchCursor.Order)
    (w : DeclaredWorkspace.Workspace) (host : ReleaseMachine.Host) (program stream : Bytes)
    (entry : Receipt) : Option Receipt :=
  match parsed : ReleaseDirectory.parse program with
  | none => none
  | some (d,cost) => do
    let paid ← (PhysicalReceipt.initial entry.remaining).pay cost
    let .ready defs ← definitionsUsing reader d | some (PhysicalReceipt.early entry paid)
    match scan d none d.main reader with
    | .invalid => none
    | .success => some (PhysicalReceipt.early entry paid)
    | .code _ =>
      stageActive tx order w {host with program} stream entry paid d
        (DeclaredBanks.table_bounds parsed) reader defs

/-- Compare two bounded readers after admission. For ordinary code,
both reread the spans that produced the same summaries and main tree. -/
theorem runActive_congr (tx : TxGet.Context) (order : BatchCursor.Order)
    (w : DeclaredWorkspace.Workspace) (host : ReleaseMachine.Host) (program stream : Bytes)
    (entry : Receipt) {a b : FrameReader}
    (same : ∀ d cost, ReleaseDirectory.parse program = some (d,cost) →
      definitionsUsing a d = definitionsUsing b d ∧ scan d none d.main a = scan d none d.main b) :
    runActive tx a order w host program stream entry =
      runActive tx b order w host program stream entry := by
  unfold runActive
  split
  · rfl
  · rename_i d cost parsed
    obtain ⟨defsEq,mainEq⟩ := same d cost parsed
    simp only [defsEq,mainEq]
    cases ready : definitionsUsing b d with
    | none => rfl
    | some outcome =>
      cases outcome with
      | success => rfl
      | ready defs =>
        cases scanned : scan d none d.main b with
        | invalid | success => rfl
        | code main =>
          simp only [bind,Option.bind_some,stageActive,replay_eq ready scanned,
            replay_eq (defsEq.trans ready) (mainEq.trans scanned)]

theorem runActive_eq (tx : TxGet.Context) (reader : FrameReader) (order : BatchCursor.Order)
    (w : DeclaredWorkspace.Workspace) (available : w.available)
    (host : ReleaseMachine.Host) (program stream : Bytes) (entry : Receipt) :
    runActive tx reader order w host program stream entry =
      (ReleaseInterpreter.runWithEffects (Extensions.services tx) reader host program stream
        entry.remaining.toNat).map (ReleaseInterpreter.bodyReceipt entry) := by
  unfold runActive ReleaseInterpreter.runWithEffects
  split
  · rename_i miss
    rw [miss]; rfl
  · rename_i d cost parsed
    conv => rhs; rw [parsed]
    have debit := (PhysicalReceipt.initial entry.remaining).observed cost
    change _ = (if cost ≤ entry.remaining.toNat then some (entry.remaining.toNat-cost) else none) at debit
    cases paid : (PhysicalReceipt.initial entry.remaining).pay cost with
    | none =>
      rw [paid,Option.map_none] at debit
      split at debit
      · contradiction
      · rename_i denied
        simp [guard,denied,failure]
    | some balance =>
      rw [paid,Option.map_some] at debit
      split at debit
      · rename_i fits
        have amount := Option.some.inj debit
        simp only [guard,if_pos fits,pure,bind,Option.bind_some]
        cases ready : definitionsUsing reader d with
        | none => rfl
        | some outcome =>
          cases outcome with
          | success =>
            rw [PhysicalReceipt.early_eq entry balance d stream,amount]
            rfl
          | ready defs =>
            cases scanned : scan d none d.main reader with
            | invalid => rfl
            | success =>
              rw [PhysicalReceipt.early_eq entry balance d stream,amount]
              rfl
            | code main =>
              dsimp only [Option.bind_some]
              rw [stage_eq tx order w available _ _ _ _ d parsed ready scanned,amount]
              rfl
      · contradiction

end RegScript.CSource.PhysicalBody
