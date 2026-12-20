import RegScript.CSourceAdmittedRanges
import RegScript.CSourceWalkProjection
import RegScript.CSource.Physical.Receipt
import RegScript.CSource.Batch.Walk
import RegScript.CSource.Batch.Preflight

namespace RegScript.CSource.PhysicalBody
open PooledEntry (Receipt)
open ReleaseControl (Directory Effects Projects)
open DeclaredBody (Def)

/-- The engine selects its instruction services after decoding the directory.
The source model below calls the physical C loops for main and routines. -/
abbrev Engine := {total : Nat} → Directory → ReleaseMachine.Host → Effects (Physical.Machine total)

abbrev Available (a : ReleaseDirectory.Scanned Def) :=
  ∀ m,(DeclaredBanks.Table.fresh m a.directory.banks).valid

private theorem shape {scratch : Driver.Scratch} {program : Bytes} {ticks : Nat} {a : ReleaseDirectory.Scanned Def}
    (h : ReleaseDirectory.nativeAdmit (DeclaredBody.definition scratch) ticks program = some a) : Available a :=
  fun m => by obtain ⟨_,parsed,_,_,_⟩ := DeclaredBody.admission_of_native h; exact DeclaredBanks.fresh_valid parsed m

noncomputable def stage (engine : Engine) (order : BatchCursor.Order) (w : DeclaredWorkspace.Workspace) (scratch : Driver.Scratch)
    (host : ReleaseMachine.Host) (stream : Bytes) (entry : Receipt) (a : ReleaseDirectory.Scanned Def)
    (valid : Available a) : Option Receipt := do
  let d := a.directory
  let paid ← (PhysicalReceipt.initial entry.remaining).pay (entry.remaining.toNat-a.remaining)
  let scan ← BatchScratch.preflight scratch d
  match DequeControl.decideScan DequeControl.plan scan.1 with
  | .succeed => return PhysicalReceipt.early entry paid
  | .execute =>
    let backing ← BatchCursor.reserve w (d.banks.any ReleaseDirectory.Bank.array) scan.2 d.bankBytes
    let start := Physical.startIn w.resident (DeclaredBanks.Table.fresh backing.bank d.banks) (valid _) paid stream
    let lexical := {host with mainSize := d.main.length,siteAt := ReleaseSite.siteAt d}
    let e := engine d lexical
    let final ← BatchCursor.main backing order scratch e (DeclaredWalk.call scratch e d a.summaries) d start
    guard (DequeControl.plan.drained final.stream.isEmpty)
    return PhysicalReceipt.observe entry final
  | .reject => none

noncomputable def run (engine : Engine) (order : BatchCursor.Order) (workspace : DeclaredWorkspace.Workspace) (scratch : Driver.Scratch)
    (host : ReleaseMachine.Host) (program stream : Bytes) (entry : Receipt) : Option Receipt :=
  match h : ReleaseDirectory.nativeAdmit (DeclaredBody.definition scratch) entry.remaining.toNat program with
  | none => none
  | some a => stage engine order workspace scratch host stream entry a (shape h)

private theorem paid_at (entry : Receipt) (remaining : Nat) (within : remaining ≤ entry.remaining.toNat) :
    ∃ paid,(PhysicalReceipt.initial entry.remaining).pay (entry.remaining.toNat-remaining) = some paid ∧
      paid.work.remaining.toNat = remaining := by
  let b := PhysicalReceipt.initial entry.remaining
  have seen := b.observed (entry.remaining.toNat-remaining)
  have base : b.work.remaining = entry.remaining := rfl
  rw [base,if_pos (by omega)] at seen
  obtain ⟨paid,ok,amount⟩ := Option.map_eq_some_iff.mp seen
  exact ⟨paid,ok,by omega⟩

private theorem finish (entry : Receipt) (m : Option (Physical.Machine entry.remaining.toNat)) :
    (do let next ← m; guard next.stream.isEmpty; return PhysicalReceipt.observe entry next) =
      ((do let s ← m.map Physical.view; guard s.stream.isEmpty; return s).map (ReleaseInterpreter.bodyReceipt entry)) := by
  cases m with
  | none => rfl
  | some next =>
    cases drained : next.stream <;>
      simp [drained,Physical.view,guard,failure,PhysicalReceipt.observe_eq]

abbrev Simulates (engine : Engine) := ∀ (total : Nat) (d : Directory) (h : ReleaseMachine.Host),
  Projects Physical.view (@engine total d h) (ReleaseReplay.sourceEffects h)

abbrev MainAgrees (engine : Engine) := ∀ {total : Nat} (d : Directory) (h : ReleaseMachine.Host)
    (defs : List ReleaseReplay.Definition) (_ : ∀ x ∈ defs,x.bytes.length ≤ 4000000)
    (scratch : Driver.Scratch) (s : Physical.Machine total) (_ : d.main.length ≤ 4000000)
    (code : List ReleaseControl.Instr) (_ : ReleaseControl.scan d false d.main = .code code),
    let lexical := {h with mainSize := d.main.length,siteAt := ReleaseSite.siteAt d}
    let p := engine d lexical
    let q := ReleaseReplay.sourceEffects lexical
    (DeclaredWalk.main scratch p (DeclaredWalk.call scratch p d (defs.map Def.ofChecked)) d s).map Physical.view =
      ReleaseReplay.range d false q (ReleaseReplay.invoke q d defs) d.main.length 0 ⟨0,0⟩ d.main [] 0 (Physical.view s)

theorem main_of_projects {engine : Engine} (model : Simulates engine) : MainAgrees engine := by
  intro total d h defs bounded scratch s size code parsed
  exact DeclaredWalk.program_project (model _ _ _) d defs bounded scratch s size code parsed

abbrev Safe (engine : Engine) := ∀ (total : Nat) (d : Directory) (h : ReleaseMachine.Host),
  BatchCursor.SafePeek (@engine total d h)

theorem run_eq_of_main (engine : Engine) (model : MainAgrees engine) (safe : Safe engine)
    (order : BatchCursor.Order) (w : DeclaredWorkspace.Workspace)
    (available : w.available) (scratch : Driver.Scratch) (host : ReleaseMachine.Host)
    (program stream : Bytes) (entry : Receipt) (size : program.length ≤ 4000000) :
    run engine order w scratch host program stream entry =
      (ReleaseInterpreter.run host program stream entry.remaining.toNat).map (ReleaseInterpreter.bodyReceipt entry) := by
  rw [← DeclaredBody.run_eq w available scratch host program stream _ size]
  unfold run DeclaredBody.run
  split
  · rename_i h
    rw [h]; rfl
  · rename_i a h
    conv => rhs; rw [h]
    simp only [bind,Option.bind_some]
    obtain ⟨cost,parsed,funded,remaining,_⟩ := DeclaredBody.admission_of_native h
    obtain ⟨defs,ds,db⟩ := DeclaredBody.admission_defs h size
    have mainSize := Nat.le_trans (ReleaseDirectory.slice_size parsed a.directory.main (by simp)) size
    obtain ⟨paid,hp,amount⟩ := paid_at entry a.remaining (by omega)
    obtain ⟨n,ran⟩ := BatchScratch.preflight_status scratch a.directory mainSize
    simp only [stage,hp,bind,Option.bind_some,DequeControl.scan_eq,DequeControl.drained_eq,
      ran,DeclaredBody.classify_eq _ _ mainSize]
    cases sc : ReleaseControl.scan a.directory false a.directory.main with
    | invalid => rfl
    | success =>
      apply congrArg some
      rw [PhysicalReceipt.early_eq entry paid (a.directory.banks.map ReleaseInterpreter.freshBank) stream,amount]
    | code code =>
      simp only [ReleaseControl.Parsed.status,ReleaseRange.status,Driver.scanTag,
        BatchScratch.returned_peak mainSize sc ran,BatchScratch.main_eq _ _ sc,Option.bind_some]
      rw [← BatchCursor.reserve_bank]
      cases alloc : BatchCursor.reserve w (a.directory.banks.any ReleaseDirectory.Bank.array)
          (BatchScratch.peak code) a.directory.bankBytes with
      | none => rfl
      | some backing =>
        simp only [Option.map_some,Option.bind_some,BatchCursor.reserve_table alloc]
        let d := a.directory
        let lexical := {host with mainSize := d.main.length,siteAt := ReleaseSite.siteAt d}
        let e := @engine entry.remaining.toNat d lexical
        let init := Physical.startIn w.resident (DeclaredBanks.Table.fresh backing.bank d.banks) (shape h _) paid stream
        rw [BatchCursor.main_eq backing order scratch e (safe _ _ _)]
        have fin := finish entry (DeclaredWalk.main scratch e (DeclaredWalk.call scratch e d a.summaries) d init)
        apply fin.trans
        have project := model d host defs db scratch init mainSize code sc
        dsimp only at project
        rw [ds,DeclaredBody.invoke_eq,project]
        simp [init,Physical.startIn_view,amount,d]

end RegScript.CSource.PhysicalBody
