import RegScript.CSource.Physical.ActiveScan
import RegScript.CSource.Physical.ActiveWalk
import RegScript.CSource.Physical.ActivePreflight
import RegScript.CSource.Physical.Body

namespace RegScript.CSource.PhysicalBody
open ReleaseControl (Directory scan definitionsUsing)
open Extensions.TxGet (Context)
open DeclaredBody (Def)
open PooledEntry (Receipt)

noncomputable def activeControl : Control where
  source := Physical.ActiveWalk.source
  main := Physical.ActiveWalk.main

def activeEngine (tx : Context) : Engine := fun d host => Physical.activeEngine tx d host

set_option maxHeartbeats 650000 in
/-- Read the main program with the physical stack before allocating any
workspace. Only the complete status can enter the execution walker. -/
private theorem active_stage (tx : Context) (order : BatchCursor.Order)
    (w : DeclaredWorkspace.Workspace) (available : w.available) (scratch : Driver.Scratch)
    (host : ReleaseMachine.Host) (stream : Bytes) (entry : Receipt)
    {program : Bytes} {d : Directory} {cost : Nat}
    (parsed : ReleaseDirectory.parse program = some (d,cost)) (size : program.length ≤ 4000000)
    (funded : cost ≤ entry.remaining.toNat)
    (paid : Charge.Funded entry.remaining.toNat) (debit : (PhysicalReceipt.initial entry.remaining).pay cost = some paid)
    (defs : List (ReleaseReplay.Definition d Extensions.reader))
    (bound : ∀ x ∈ defs, x.bytes.length ≤ 4000000)
    (ready : definitionsUsing Extensions.reader d = some (.ready (defs.map ReleaseReplay.Definition.summary))) :
    stage (activeEngine tx) order w scratch host stream entry
        ⟨d,defs.map Def.ofChecked,entry.remaining.toNat-cost⟩ (DeclaredBanks.table_bounds parsed) activeControl =
      some (.done (match scan d none d.main Extensions.reader with
      | .invalid => none
      | .success => some (PhysicalReceipt.early entry paid)
      | .code _ => stageActive tx order w host stream entry paid d (DeclaredBanks.table_bounds parsed)
          Extensions.reader (defs.map ReleaseReplay.Definition.summary))) := by
  have mainSize := Nat.le_trans (ReleaseDirectory.slice_size parsed d.main (by simp)) size
  have ran := BatchScratch.preflight_status scratch d mainSize Physical.ActiveWalk.source
  rw [DeclaredBody.classify_eq _ _ mainSize Physical.ActiveWalk.source] at ran
  simp only [stage,activeControl,Nat.sub_sub_self funded,debit,ran,DequeControl.scan_eq,
    show Physical.ActiveWalk.source.decode = Extensions.reader from rfl]
  cases sc : scan d none d.main Extensions.reader with
  | invalid | success => rfl
  | code code =>
    obtain ⟨arena,backed⟩ := DeclaredWorkspace.backing_exists parsed w available
    rw [← BatchCursor.reserve_bank w _ d.cursorBanks.length] at backed
    obtain ⟨backing,alloc,_⟩ := Option.map_eq_some_iff.mp backed
    simp only [stageActive,ReleaseControl.Parsed.status,ReleaseRange.status,Driver.scanTag,alloc,
      bind,Option.bind_some,BatchCursor.release_eq alloc,DequeControl.drained_eq,activeEngine]
    rw [Physical.ActiveWalk.main_eq scratch _ (Physical.activeEngine_cells tx _ _) d defs _ bound
      mainSize sc (Nat.le_of_eq (BatchCursor.reserve_slots alloc).symm) (BatchCursor.named_of_parse parsed),
      replay_eq ready sc]
    rfl

/-- The complete active C driver. The source program is kept intact for
routine branches, batch argument replay and the VM's location callbacks. -/
noncomputable def activeReport (tx : Context) (order : BatchCursor.Order)
    (w : DeclaredWorkspace.Workspace) (scratch : Driver.Scratch) (host : ReleaseMachine.Host)
    (program stream : Bytes) (entry : Receipt) : Option Report :=
  report (activeEngine tx) order w scratch host program stream entry activeControl

private def admission (scratch : Driver.Scratch) (program : Bytes) (entry : Receipt) :=
  ReleaseDirectory.preflight (fun d b => DeclaredBody.definition scratch d b Physical.ActiveWalk.source)
    (fun d b => DeclaredBody.marker scratch d b Physical.ActiveWalk.source) entry.remaining.toNat program

private theorem refused (tx : Context) (order : BatchCursor.Order)
    (w : DeclaredWorkspace.Workspace) (scratch : Driver.Scratch) (host : ReleaseMachine.Host)
    (program stream : Bytes) (entry : Receipt) (h : admission scratch program entry = none) :
    activeReport tx order w scratch host program stream entry = some (.done none) := by
  unfold activeReport report
  split
  · rfl
  all_goals
    rename_i got
    change admission scratch program entry = _ at got
    rw [h] at got
    cases got

/-- Every bounded invocation with available workspace has a defined
report, including malformed programs and VM failures. In particular, an
absent native transition cannot masquerade as a logical rejection. -/
theorem activeReport_eq (tx : Context) (order : BatchCursor.Order)
    (w : DeclaredWorkspace.Workspace) (available : w.available) (scratch : Driver.Scratch)
    (host : ReleaseMachine.Host) (program stream : Bytes) (entry : Receipt)
    (size : program.length ≤ 4000000) :
    activeReport tx order w scratch host program stream entry =
      some (.done (runActive tx Physical.activeReader order w host program stream entry)) := by
  rw [runActive_reader_eq _ _ _ _ _ _ _ size]
  unfold runActive
  split
  · rename_i miss
    apply refused
    rw [admission,ReleaseDirectory.preflight_eq,miss]
    rfl
  · rename_i d cost parsed
    have debit := (PhysicalReceipt.initial entry.remaining).observed cost
    change _ = (if cost ≤ entry.remaining.toNat then some (entry.remaining.toNat-cost) else none) at debit
    by_cases funded : cost ≤ entry.remaining.toNat
    · rw [if_pos funded] at debit
      obtain ⟨paid,hp,_⟩ := Option.map_eq_some_iff.mp debit
      have seen : admission scratch program entry =
          (Physical.ActiveWalk.checked d (entry.remaining.toNat-cost)).map
            (ReleaseDirectory.Admission.map Def.ofChecked) := by
        rw [admission,ReleaseDirectory.preflight_eq,parsed]
        simp only [bind,guard,funded,if_true,pure,Option.bind_some,
          Physical.ActiveWalk.native_rows scratch parsed size]
      have logical := Physical.ActiveWalk.checked_eq d (entry.remaining.toNat-cost)
      simp only [hp,bind,Option.bind_some]
      cases rows : Physical.ActiveWalk.checked d (entry.remaining.toNat-cost) with
      | none =>
        rw [rows,Option.map_none] at seen logical
        cases defs : definitionsUsing Extensions.reader d with
        | none => exact refused _ _ _ _ _ _ _ _ seen
        | some result => rw [defs] at logical; cases logical
      | some outcome =>
        rw [rows,Option.map_some] at seen logical
        obtain ⟨result,ready,same⟩ := Option.map_eq_some_iff.mp logical.symm
        rw [ready]
        cases outcome with
        | marker dir left =>
          cases result <;> cases same
          unfold activeReport report
          split <;> rename_i got <;> change admission scratch program entry = _ at got <;>
            rw [seen] at got <;> cases got
          rw [Nat.sub_sub_self funded,hp]
          rfl
        | ready table =>
          obtain ⟨dir,defs,left⟩ := table
          cases result <;>
            simp only [ReleaseDirectory.Admission.ofDefinitions,ReleaseDirectory.Admission.map] at same <;>
            cases same
          have bound := Physical.ActiveWalk.bounded parsed size rows
          unfold activeReport report
          split <;> rename_i got <;> change admission scratch program entry = _ at got <;>
            rw [seen] at got <;> cases got
          exact active_stage tx order w available scratch {host with program} stream entry
            parsed size funded paid hp defs bound ready
    · rw [if_neg funded,Option.map_eq_none_iff] at debit
      rw [debit]
      apply refused
      rw [admission,ReleaseDirectory.preflight_eq,parsed]
      simp [guard,funded,failure,bind]

noncomputable def runNative (tx : Context) (order : BatchCursor.Order)
    (w : DeclaredWorkspace.Workspace) (scratch : Driver.Scratch) (host : ReleaseMachine.Host)
    (program stream : Bytes) (entry : Receipt) : Option Receipt :=
  (activeReport tx order w scratch host program stream entry).bind Report.receipt

theorem runNative_eq (tx : Context) (order : BatchCursor.Order)
    (w : DeclaredWorkspace.Workspace) (available : w.available) (scratch : Driver.Scratch)
    (host : ReleaseMachine.Host) (program stream : Bytes) (entry : Receipt)
    (size : program.length ≤ 4000000) :
    runNative tx order w scratch host program stream entry =
      (Extensions.run tx host program stream entry.remaining.toNat).map
        (ReleaseInterpreter.bodyReceipt entry) := by
  rw [runNative,activeReport_eq _ _ _ available _ _ _ _ _ size]
  exact active_eq _ _ _ available _ _ _ _ size

end RegScript.CSource.PhysicalBody
