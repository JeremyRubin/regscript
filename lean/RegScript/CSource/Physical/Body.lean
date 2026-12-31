import RegScript.CSource.Directory.Terminal
import RegScript.CSourceAdmittedRanges
import RegScript.CSource.ExecRange.Projection
import RegScript.CSource.Physical.Receipt
import RegScript.CSource.Batch.Walk
import RegScript.CSource.Batch.Request
import RegScript.CSource.Batch.Release
import RegScript.CSource.Batch.Preflight

namespace RegScript.CSource.PhysicalBody
open PooledEntry (Receipt)
open ReleaseControl (Directory Effects Projects)
open DeclaredBody (Def)

/-- The engine selects its instruction services after decoding the directory.
The source model below calls the physical C loops for main and routines. -/
abbrev Engine := {ctx : Physical.Invocation} → Directory → ReleaseMachine.Host → Effects (Physical.Machine ctx)

abbrev Available (a : ReleaseDirectory.Scanned Def) :=
  ∀ m, let t := DeclaredWorkspace.table a.directory m
    t.valid ∧ t.fits (DeclaredWorkspace.viewBytes a.directory) ∧ DeclaredWorkspace.viewBytes a.directory ≤ 522000

private theorem shape {read : ReleaseDirectory.Rows (Option Def)} {program : Bytes} {ticks : Nat} {a : ReleaseDirectory.Scanned Def}
    (h : ReleaseDirectory.checkedRows read ticks program = some a) : Available a :=
  fun m => by
    simp only [ReleaseDirectory.checkedRows,bind,Option.bind_eq_some_iff] at h
    obtain ⟨⟨d,_⟩,parsed,_,_,_,_,eq⟩ := h
    cases eq
    exact DeclaredBanks.table_bounds parsed m

/-- An allocation failure is observable via rs_workspace_error, even
though the caller receives the same false return as on rejection. -/
inductive Report where
  | done (receipt : Option Receipt)
  | failed (request : BatchCursor.Request)

def Report.receipt : Report → Option Receipt
  | .done r => r
  | .failed _ => none

/-- A native control path supplies both passes over the same program.
The enclosing C driver owns admission, allocation, and all exits. -/
structure Control where
  source : ReleaseScan.Source
  main : {ctx : Physical.Invocation} → Driver.Scratch → Effects (Physical.Machine ctx) →
    Directory → List Def → Physical.Machine ctx → Option (Option (Physical.Machine ctx))

noncomputable abbrev declaredControl : Control where
  source := ReleaseScan.standard
  main := fun scratch e d defs start =>
    BatchCursor.main scratch e (DeclaredWalk.call scratch e d defs) d start

/-- After admission the debit and scan must both return. A missing
walk transition or an invalid free cannot produce a report, even
when the program would otherwise reject. -/
noncomputable def stage (engine : Engine) (order : BatchCursor.Order) (w : DeclaredWorkspace.Workspace)
    (scratch : Driver.Scratch) (host : ReleaseMachine.Host) (stream : Bytes) (entry : Receipt)
    (a : ReleaseDirectory.Scanned Def) (valid : Available a)
    (control : Control := declaredControl) : Option Report := do
  let d := a.directory
  match (PhysicalReceipt.initial entry.remaining).pay (entry.remaining.toNat-a.remaining),
      BatchScratch.preflight scratch d control.source with
  | some paid,some scan =>
    match DequeControl.decideScan DequeControl.plan scan.1 with
    | .succeed => return .done (some (PhysicalReceipt.early entry paid))
    | .reject => return .done none
    | .execute =>
      let arrays := d.banks.any ReleaseDirectory.Bank.array
      match BatchCursor.reserve w arrays scan.2 (DeclaredWorkspace.arenaBytes d) with
      | none => return .failed (BatchCursor.request arrays (DeclaredWorkspace.arenaBytes d))
      | some backing =>
        let ctx : Physical.Invocation := ⟨entry.remaining.toNat,backing,DeclaredWorkspace.viewBytes d⟩
        let banks := DeclaredWorkspace.table d backing.bank
        let start := Physical.startIn order ctx w.resident banks (valid _) paid stream
        let e := @engine ctx d host
        let walked ← control.main scratch e d a.summaries start
        let result : Option Receipt := do
          let final ← walked
          guard (DequeControl.plan.drained final.stream.isEmpty)
          return PhysicalReceipt.observe entry final
        let _ ← BatchCursor.release backing
        return .done result
  | _,_ => none

noncomputable def report (engine : Engine) (order : BatchCursor.Order)
    (workspace : DeclaredWorkspace.Workspace) (scratch : Driver.Scratch)
    (host : ReleaseMachine.Host) (program stream : Bytes) (entry : Receipt)
    (control : Control := declaredControl) : Option Report :=
  match h : ReleaseDirectory.preflight (fun d b => DeclaredBody.definition scratch d b control.source)
      (fun d b => DeclaredBody.marker scratch d b control.source) entry.remaining.toNat program with
  | none => some (.done none)
  | some (.marker _ left) => do
    let paid ← (PhysicalReceipt.initial entry.remaining).pay (entry.remaining.toNat-left)
    return .done (some (PhysicalReceipt.early entry paid))
  | some (.ready a) => stage engine order workspace scratch {host with program} stream entry a
      (shape (ReleaseDirectory.admitted_ready h)) control

/-- Project the public receipt for clients that assume available storage. -/
noncomputable def run (engine : Engine) (order : BatchCursor.Order)
    (workspace : DeclaredWorkspace.Workspace) (scratch : Driver.Scratch)
    (host : ReleaseMachine.Host) (program stream : Bytes) (entry : Receipt) : Option Receipt :=
  (report engine order workspace scratch host program stream entry).bind Report.receipt

theorem paid_at (entry : Receipt) (remaining : Nat) (within : remaining ≤ entry.remaining.toNat) :
    ∃ paid,(PhysicalReceipt.initial entry.remaining).pay (entry.remaining.toNat-remaining) = some paid ∧
      paid.work.remaining.toNat = remaining := by
  let b := PhysicalReceipt.initial entry.remaining
  have seen := b.observed (entry.remaining.toNat-remaining)
  have base : b.work.remaining = entry.remaining := rfl
  rw [base,if_pos (by omega)] at seen
  obtain ⟨paid,ok,amount⟩ := Option.map_eq_some_iff.mp seen
  exact ⟨paid,ok,by omega⟩

private theorem finish {backing : BatchCursor.Storage} {bankBytes : Nat}
    (entry : Receipt) (m : Option (Physical.Machine ⟨entry.remaining.toNat,backing,bankBytes⟩)) :
    (do let next ← m; guard next.stream.isEmpty; return PhysicalReceipt.observe entry next) =
      ((do let s ← m.map Physical.view; guard s.stream.isEmpty; return s).map (ReleaseInterpreter.bodyReceipt entry)) := by
  cases m with
  | none => rfl
  | some next =>
    cases drained : next.stream <;>
      simp [drained,Physical.view,guard,failure,PhysicalReceipt.observe_eq]

abbrev Simulates (engine : Engine) := ∀ (ctx : Physical.Invocation) (d : Directory) (h : ReleaseMachine.Host),
  Projects Physical.view (@engine ctx d h) ((ReleaseReplay.sourceEffects h).located d)

abbrev MainAgrees (engine : Engine) := ∀ {ctx : Physical.Invocation} (d : Directory) (h : ReleaseMachine.Host)
    (defs : List (ReleaseReplay.Definition d)) (_ : ∀ x ∈ defs,x.bytes.length ≤ 4000000)
    (scratch : Driver.Scratch) (s : Physical.Machine ctx) (_ : d.main.length ≤ 4000000)
    (code : List ReleaseControl.Instr) (_ : ReleaseControl.scan d none d.main = .code code),
    let p := @engine ctx d h
    let q := (ReleaseReplay.sourceEffects h).located d
    (DeclaredWalk.main scratch p (DeclaredWalk.call scratch p d (defs.map Def.ofChecked)) d s).map Physical.view =
      ReleaseReplay.range d none q (ReleaseReplay.invoke q d defs) d.main.length 0 ⟨0,0⟩ d.main [] 0 (Physical.view s)

theorem main_of_projects {engine : Engine} (model : Simulates engine) : MainAgrees engine := by
  intro ctx d h defs bounded scratch s size code parsed
  exact DeclaredWalk.program_project (model _ _ _) d defs bounded scratch s size code parsed

abbrev CellServices (engine : Engine) := ∀ (ctx : Physical.Invocation) (d : Directory) (h : ReleaseMachine.Host),
  let e := @engine ctx d h
  BatchCursor.CellServices e.move e.peek e.debit e.write

theorem run_eq_of_main (engine : Engine) (model : MainAgrees engine) (ops : CellServices engine)
    (order : BatchCursor.Order) (w : DeclaredWorkspace.Workspace)
    (available : w.available) (scratch : Driver.Scratch) (host : ReleaseMachine.Host)
    (program stream : Bytes) (entry : Receipt) (size : program.length ≤ 4000000) :
    run engine order w scratch host program stream entry =
      (ReleaseInterpreter.run host program stream entry.remaining.toNat).map (ReleaseInterpreter.bodyReceipt entry) := by
  rw [← DeclaredBody.run_eq w available scratch host program stream _ size]
  unfold run report DeclaredBody.run
  split
  · rename_i h
    rw [h]; rfl
  · rename_i dir left h
    obtain ⟨paid,hp,amount⟩ := paid_at entry left (ReleaseDirectory.admitted_marker h)
    rw [h,hp]
    simp only [bind,pure,Option.bind_some,Option.map_some,Report.receipt]
    rw [PhysicalReceipt.early_eq entry paid dir stream,amount]
  · rename_i a proof
    have h := ReleaseDirectory.admitted_ready proof
    conv => rhs; rw [proof]
    simp only [bind,Option.bind_some]
    obtain ⟨cost,parsed,funded,remaining,_⟩ := DeclaredBody.admission_of_native h
    obtain ⟨defs,ds,db⟩ := DeclaredBody.admission_defs h size
    have mainSize := Nat.le_trans (ReleaseDirectory.slice_size parsed a.directory.main (by simp)) size
    obtain ⟨paid,hp,amount⟩ := paid_at entry a.remaining (by omega)
    have ran := BatchScratch.preflight_status scratch a.directory mainSize
    simp only [stage,hp,bind,DequeControl.scan_eq,DequeControl.drained_eq,
      ran,DeclaredBody.classify_eq _ _ mainSize,
      show ReleaseScan.standard.decode = ReleaseControl.frame from rfl]
    cases sc : ReleaseControl.scan a.directory none a.directory.main with
    | invalid => rfl
    | success =>
      apply congrArg some
      rw [PhysicalReceipt.early_eq entry paid a.directory stream,amount]
    | code code =>
      simp only [ReleaseControl.Parsed.status,ReleaseRange.status,Driver.scanTag]
      rw [← BatchCursor.reserve_bank w _ a.directory.cursorBanks.length]
      cases alloc : BatchCursor.reserve w (a.directory.banks.any ReleaseDirectory.Bank.array)
          a.directory.cursorBanks.length (DeclaredWorkspace.arenaBytes a.directory) with
      | none => rfl
      | some backing =>
        have backed := BatchCursor.reserve_bank w (a.directory.banks.any ReleaseDirectory.Bank.array)
          a.directory.cursorBanks.length (DeclaredWorkspace.arenaBytes a.directory)
        rw [alloc,Option.map_some] at backed
        simp only [BatchCursor.release_eq alloc,Option.map_some,Option.bind_some,
          DeclaredBody.reserved_eq backed.symm]
        let d := a.directory
        let host := {host with program}
        let ctx : Physical.Invocation := ⟨entry.remaining.toNat,backing,DeclaredWorkspace.viewBytes d⟩
        let e := @engine ctx d host
        let init := Physical.startIn order ctx w.resident (DeclaredWorkspace.table d backing.bank) (shape h _) paid stream
        rw [BatchCursor.main_eq scratch e (ops _ _ _) _ _ _ mainSize sc
          (Nat.le_of_eq (BatchCursor.reserve_slots alloc).symm) (BatchCursor.named_of_parse parsed)]
        have fin := finish entry (DeclaredWalk.main scratch e (DeclaredWalk.call scratch e d a.summaries) d init)
        apply fin.trans
        have project := model d host defs db scratch init mainSize code sc
        dsimp only at project
        rw [ds,DeclaredBody.invoke_eq,project]
        simp [init,Physical.startIn_view,amount,d,host,ctx,BatchCursor.reserve_slots alloc]

end RegScript.CSource.PhysicalBody
