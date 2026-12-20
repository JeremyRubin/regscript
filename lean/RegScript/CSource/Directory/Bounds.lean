import RegScript.CSourceReleaseVerifier
import RegScript.CSource.Workspace.Resident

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
theorem storage_bounds {allocator : Workspace.Allocator} (fits : allocator.fits)
    {s : Workspace.Storage} (offset : s.offset ≤ allocator.header)
    {pre : UInt64} {bytes : Nat} {st : Workspace.State} {w : DeclaredWorkspace.Workspace}
    (made : Workspace.create allocator pre = some (.returned (.base bytes) st))
    (view : Workspace.resident s st.fields = some w)
    {scratch : Driver.Scratch} {program : Bytes} {ticks : Nat}
    {a : ReleaseDirectory.Scanned DeclaredBody.Def}
    (admit : ReleaseDirectory.nativeAdmit (DeclaredBody.definition scratch) ticks program = some a)
    (size : program.length ≤ 4000000)
    {tag : Driver.Status} {peak : Nat}
    (scan : BatchScratch.preflight scratch a.directory = some (tag,peak))
    (proceed : decideScan plan tag = .execute) :
    let d := a.directory
    let skip := plan.storage.registers * w.cellWidth
    let reserve := (w.residentSlots - plan.storage.registers) * w.cellWidth
    let n := plan.storage.cursorWidth * peak + d.bankBytes
    plan.storage.registers ≤ w.residentSlots ∧
    skip + reserve = w.residentSlots * w.cellWidth ∧ skip + reserve < 2^32 ∧ n ≤ 520000 ∧
    if plan.storage.owns (d.banks.any ReleaseDirectory.Bank.array) (decide (n > reserve))
    then 0 < n
    else skip + n ≤ w.residentSlots * w.cellWidth ∧ s.offset + (skip + n) ≤ bytes ∧ bytes < 2^64 := by
  obtain ⟨bound,positive⟩ := request admit size scan proceed
  obtain ⟨width,lo,hi,_,room,limit⟩ := Workspace.payload_bound fits offset made view
  rw [width] at room
  simp only [dimensions.1, width, owns_eq, Bool.or_eq_true, decide_eq_true_eq]
  refine ⟨by omega, by omega, by omega, bound, ?_⟩
  split
  · rename_i heap
    exact heap.elim positive (by intro; omega)
  · refine ⟨?_, Nat.le_trans (Nat.add_le_add_left ?_ s.offset) room, limit⟩ <;> omega

/-- A cursor byte is either in the workspace payload, past all
fifteen registers, or in the separate allocation for this call.
The workspace pointer is relative to the start of its payload. -/
theorem cursor_bounds {allocator : Workspace.Allocator} (fits : allocator.fits)
    {s : Workspace.Storage} (offset : s.offset ≤ allocator.header)
    {pre : UInt64} {bytes : Nat} {st : Workspace.State} {w : DeclaredWorkspace.Workspace}
    (made : Workspace.create allocator pre = some (.returned (.base bytes) st))
    (view : Workspace.resident s st.fields = some w)
    {scratch : Driver.Scratch} {program : Bytes} {ticks : Nat}
    {a : ReleaseDirectory.Scanned DeclaredBody.Def}
    (admit : ReleaseDirectory.nativeAdmit (DeclaredBody.definition scratch) ticks program = some a)
    (size : program.length ≤ 4000000)
    {tag : Driver.Status} {peak : Nat}
    (scan : BatchScratch.preflight scratch a.directory = some (tag,peak))
    (proceed : decideScan plan tag = .execute)
    {backing : BatchCursor.Storage}
    (alloc : BatchCursor.reserve w (a.directory.banks.any ReleaseDirectory.Bank.array) peak
      a.directory.bankBytes = some backing)
    {q : CellWrite.Pointer} (inside : BatchCursor.inCursors backing.origin backing.slots q) :
    (q.block = 0 ∧ 15 * 520 ≤ q.offset ∧ q.offset < 15 * 520 + 4 * peak ∧
      s.offset + q.offset < bytes ∧ bytes < 2^64) ∨
    (q.block = 1 ∧ q.offset < 4 * peak ∧ 4 * peak + a.directory.bankBytes ≤ 520000) := by
  have bounds := storage_bounds fits offset made view admit size scan proceed
  have width := (Workspace.payload_bound fits offset made view).1
  simp only [BatchCursor.reserve,DeclaredWorkspace.layout,dimensions.1,dimensions.2,width] at alloc
  simp only [dimensions.1,dimensions.2,width] at bounds
  obtain ⟨_,_,_,limit,room⟩ := bounds
  split at alloc
  · obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp alloc
    simp only [BatchCursor.inCursors,BatchCursor.backed,Nat.zero_add] at inside
    exact .inr ⟨inside.1,inside.2.2,limit⟩
  · rename_i resident
    cases alloc
    rw [if_neg resident] at room
    simp only [BatchCursor.inCursors,BatchCursor.backed] at inside
    exact .inl ⟨inside.1,inside.2.1,inside.2.2,by omega,room.2.2⟩

end RegScript.CSource.DequeControl
