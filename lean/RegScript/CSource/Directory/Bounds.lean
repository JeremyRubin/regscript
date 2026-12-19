import RegScript.CSourceReleaseVerifier

namespace RegScript.CSource.DequeControl

/-- A completed preflight bounds the whole request, including the
cursor prefix. A live array always requires some storage. -/
private theorem request {scratch : Driver.Scratch} {program : Bytes} {ticks : Nat}
    {a : ReleaseDirectory.Scanned DeclaredBody.Def}
    (admit : ReleaseDirectory.nativeAdmit (DeclaredBody.definition scratch) ticks program = some a)
    (size : program.length ≤ 4000000)
    {tag : Driver.Status} {peak : Nat}
    (scan : BatchScratch.preflight scratch a.directory = some (tag,peak))
    (proceed : decideScan plan tag = .execute) :
    let d := a.directory
    let n := plan.storage.cursorWidth * peak + d.bankBytes
    n ≤ 520000 ∧ (d.banks.any ReleaseDirectory.Bank.array → 0 < n) := by
  obtain ⟨_,parsed,_⟩ := DeclaredBody.admission_of_native admit
  have mainSize := Nat.le_trans (ReleaseDirectory.slice_size parsed a.directory.main (by simp)) size
  have bounds := DeclaredWorkspace.plan_bounds (ReleaseDirectory.parse_plan parsed)
  obtain ⟨n,ran⟩ := BatchScratch.preflight_status scratch a.directory mainSize
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (scan.symm.trans ran))
  rw [scan_eq, DeclaredBody.classify_eq _ _ mainSize] at proceed
  cases sc : ReleaseControl.scan a.directory false a.directory.main with
  | invalid | success => rw [sc] at proceed; contradiction
  | code code =>
    have bound := BatchScratch.scan_bound a.directory false a.directory.main.length 0 ⟨0,0⟩
      a.directory.main [] code sc (by simp [BatchScratch.peak])
    simp only [BatchScratch.returned_peak mainSize sc ran, dimensions.2]
    exact ⟨by omega, fun h => Nat.add_pos_right _ (bounds.2.2 h)⟩

/-- In the release workspace, all products and offsets fit even a
32-bit unsigned word. Ownership selects a positive allocation or
a span contained in the payload after the named register cells. -/
theorem storage_bounds (env : ReleaseVerifier.Environment) {program : Bytes} {ticks : Nat}
    {a : ReleaseDirectory.Scanned DeclaredBody.Def}
    (admit : ReleaseDirectory.nativeAdmit (DeclaredBody.definition env.scratch) ticks program = some a)
    (size : program.length ≤ 4000000)
    {tag : Driver.Status} {peak : Nat}
    (scan : BatchScratch.preflight env.scratch a.directory = some (tag,peak))
    (proceed : decideScan plan tag = .execute) :
    let d := a.directory
    let w := env.workspace
    let skip := plan.storage.registers * w.cellWidth
    let reserve := (w.residentSlots - plan.storage.registers) * w.cellWidth
    let n := plan.storage.cursorWidth * peak + d.bankBytes
    plan.storage.registers ≤ w.residentSlots ∧
    skip + reserve = w.residentSlots * w.cellWidth ∧ skip + reserve < 2^32 ∧ n ≤ 520000 ∧
    if plan.storage.owns (d.banks.any ReleaseDirectory.Bank.array) (decide (n > reserve))
    then 0 < n
    else skip + n ≤ w.residentSlots * w.cellWidth := by
  obtain ⟨bound,positive⟩ := request admit size scan proceed
  have slots := env.residentSlots
  simp only [dimensions.1, env.cellWidth, owns_eq, Bool.or_eq_true, decide_eq_true_eq]
  refine ⟨by omega, by omega, by omega, bound, ?_⟩
  split
  · rename_i heap
    exact heap.elim positive (by intro; omega)
  · omega

end RegScript.CSource.DequeControl
