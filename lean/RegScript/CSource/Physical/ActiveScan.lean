import RegScript.CSource.Physical.ActiveReader
import RegScript.CSource.Physical.ActiveRun
import RegScript.DirectorySpans
import RegScript.ActiveScan

namespace RegScript.CSource.Physical
open ReleaseControl

/-- Each successful frame proves the bounds needed by every recursive
C reader call, including both branch arms and any unexecuted body. -/
private theorem range_eq (d : Directory) (definition : Option Nat) (fuel offset : Nat)
    (depth : Depth) (wire : Bytes) (rev : List Instr) (small : wire.length < 2^32) :
    scanRange d definition fuel offset depth wire rev activeReader =
      scanRange d definition fuel offset depth wire rev Extensions.reader := by
  induction fuel generalizing offset depth wire rev with
  | zero => cases wire <;> rfl
  | succ fuel ih =>
    cases wire with
    | nil => rfl
    | cons h tail =>
      have narrow : tail.length < 2^32 := by simp only [List.length_cons] at small; omega
      have next (xs : Bytes) (fits : xs.length ≤ tail.length) (off : Nat)
          (level : Depth) (acc : List Instr) := ih off level xs acc (Nat.lt_of_le_of_lt fits narrow)
      rw [scanRange,scanRange,activeReader_eq _ _ _ _ _ narrow]
      cases hit : Extensions.reader d definition depth.loops h tail with
      | none => rfl
      | some f =>
        have parts := Extensions.reader_parts _ _ _ _ _ _ hit
        cases f with
        | special atom rest =>
          change tail = tail.take (tail.length - rest.length) ++ rest at parts
          have bound : rest.length ≤ tail.length := by
            have := congrArg List.length parts
            rw [List.length_append] at this
            omega
          exact next rest bound _ _ _
        | ordinary f =>
          cases f with
          | success => rfl
          | op args rest =>
            change tail = args ++ rest at parts
            exact next rest (by rw [parts,List.length_append]; omega) _ _ _
          | loop last body rest =>
            obtain ⟨pre,_,split⟩ := parts
            have size := congrArg List.length split
            simp only [List.length_append] at size
            simp only [next body (by omega),next rest (by omega)]
          | branch cond width yes no rest =>
            obtain ⟨pre,_,split⟩ := parts
            have size := congrArg List.length split
            simp only [List.length_append] at size
            simp only [next yes (by omega),next no (by omega),next rest (by omega)]

theorem activeScan_eq (d : Directory) (definition : Option Nat) (wire : Bytes)
    (small : wire.length < 2^32) :
    scan d definition wire activeReader = scan d definition wire Extensions.reader :=
  range_eq _ _ _ _ _ _ _ small

theorem activeDefinitions_eq {program : Bytes} {d : Directory} {cost : Nat}
    (parsed : ReleaseDirectory.parse program = some (d,cost)) (size : program.length ≤ 4000000) :
    definitionsUsing activeReader d = definitionsUsing Extensions.reader d := by
  have rows (xs : List (Nat × Bytes)) (inside : ∀ x ∈ xs, x.2 ∈ d.routines) :
      scanDefinitions summarize (fun body => scan d (some body.1) body.2 activeReader) xs =
      scanDefinitions summarize (fun body => scan d (some body.1) body.2 Extensions.reader) xs := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      have bound := ReleaseDirectory.slice_size parsed x.2
        (List.mem_cons_of_mem _ (inside x (by simp)))
      rw [scanDefinitions,scanDefinitions,
        activeScan_eq d (some x.1) x.2 (by omega)]
      simp only [ih (fun y hy => inside y (List.mem_cons_of_mem _ hy))]
  exact rows _ fun _ mem => (List.of_mem_zip mem).2

/-- The policy diagnostic agrees on all three preflight outcomes.
An ordinary program can also have zero dispatches, so this compares the
scanner replies directly, before execution or the clean-stream check. -/
theorem activePreflight_eq (program : Bytes) (size : program.length ≤ 4000000) :
    ReleaseHost.scanUsing activeReader program = ReleaseHost.scan program := by
  unfold ReleaseHost.scan ReleaseHost.scanUsing
  cases parsed : ReleaseDirectory.parse program with
  | none => rfl
  | some pair =>
    obtain ⟨d,cost⟩ := pair
    have main := ReleaseDirectory.slice_size parsed d.main (by simp)
    simp only [bind,Option.bind_some,activeDefinitions_eq parsed size,
      activeScan_eq d none d.main (by omega)]

end RegScript.CSource.Physical

namespace RegScript.CSource.PhysicalBody
open Physical

theorem runActive_reader_eq (tx : Extensions.TxGet.Context) (order : BatchCursor.Order)
    (w : DeclaredWorkspace.Workspace) (host : ReleaseMachine.Host)
    (program stream : Bytes) (entry : PooledEntry.Receipt) (size : program.length ≤ 4000000) :
    runActive tx activeReader order w host program stream entry =
      runActive tx Extensions.reader order w host program stream entry := by
  unfold runActive
  split
  · rfl
  · rename_i d cost parsed
    have main := ReleaseDirectory.slice_size parsed d.main (by simp)
    simp only [activeDefinitions_eq parsed size,activeScan_eq d none d.main (by omega)]

theorem active_eq (tx : Extensions.TxGet.Context) (order : BatchCursor.Order)
    (w : DeclaredWorkspace.Workspace) (available : w.available)
    (host : ReleaseMachine.Host) (program stream : Bytes) (entry : PooledEntry.Receipt)
    (size : program.length ≤ 4000000) :
    runActive tx activeReader order w host program stream entry =
      (Extensions.run tx host program stream entry.remaining.toNat).map
        (ReleaseInterpreter.bodyReceipt entry) := by
  rw [runActive_reader_eq _ _ _ _ _ _ _ size]
  exact runActive_eq _ _ _ _ available _ _ _ _

end RegScript.CSource.PhysicalBody
