import RegScript.CSourceAdmittedRanges
import RegScript.CSource.Batch.Request
import RegScript.CSource.Workspace.Resident

namespace RegScript.CSource.DequeControl

attribute [local irreducible] plan

theorem storage_bounds {allocator : Workspace.Allocator} (fits : allocator.fits)
    {s : Workspace.Storage} (offset : s.offset ≤ allocator.header)
    {pre : UInt64} {bytes : Nat} {st : Workspace.State} {w : DeclaredWorkspace.Workspace}
    (made : Workspace.create allocator pre = some (.returned (.base bytes) st))
    (view : Workspace.resident s st.fields = some w)
    {scratch : Driver.Scratch} {program : Bytes} {ticks : Nat}
    {a : ReleaseDirectory.Scanned DeclaredBody.Def}
    (admit : ReleaseDirectory.checkedRows (DeclaredBody.definition scratch) ticks program = some a) :
    let d := a.directory
    let skip := plan.storage.registers * w.cellWidth
    let reserve := (w.residentSlots - plan.storage.registers) * w.cellWidth
    let n := DeclaredWorkspace.arenaBytes d
    plan.storage.registers ≤ w.residentSlots ∧
    skip + reserve = w.residentSlots * w.cellWidth ∧ skip + reserve < 2^32 ∧ n ≤ 520000 ∧
    if plan.storage.owns (d.banks.any ReleaseDirectory.Bank.array) (decide (n > reserve))
    then 0 < n
    else skip + n ≤ w.residentSlots * w.cellWidth ∧ s.offset + (skip + n) ≤ bytes ∧ bytes < 2^64 := by
  obtain ⟨_,parsed,_⟩ := DeclaredBody.admission_of_native admit
  obtain ⟨bound,positive⟩ := DeclaredWorkspace.allocation_bounds parsed
  have width := w.width
  obtain ⟨lo,hi,_,room,limit⟩ := Workspace.payload_bound fits offset made view
  rw [width] at room
  simp only [dimensions.1, width, owns_eq, Bool.or_eq_true, decide_eq_true_eq]
  refine ⟨by omega, by omega, by omega, bound, ?_⟩
  split
  · rename_i heap
    exact heap.elim positive (by intro; omega)
  · refine ⟨?_, Nat.le_trans (Nat.add_le_add_left ?_ s.offset) room, limit⟩ <;> omega

/-- Only bank bytes occupy the selected block.
Block zero offsets start at the workspace payload. Block one
offsets start at the base returned by malloc or calloc. -/
def Placed (payload bytes : Nat) (b : BatchCursor.Storage) (bankBytes : Nat) : Prop :=
  let n := bankBytes
  4*b.slots ≤ 2000 ∧ n ≤ 520000 ∧
    ((b.origin = ⟨0,15 * 520⟩ ∧ payload + (15 * 520 + n) ≤ bytes ∧ bytes < 2^64) ∨
     (b.origin = ⟨1,0⟩ ∧ 0 < n))

theorem placement {allocator : Workspace.Allocator} (fits : allocator.fits)
    {s : Workspace.Storage} (offset : s.offset ≤ allocator.header)
    {pre : UInt64} {bytes : Nat} {st : Workspace.State} {w : DeclaredWorkspace.Workspace}
    (made : Workspace.create allocator pre = some (.returned (.base bytes) st))
    (view : Workspace.resident s st.fields = some w)
    {scratch : Driver.Scratch} {program : Bytes} {ticks : Nat}
    {a : ReleaseDirectory.Scanned DeclaredBody.Def}
    (admit : ReleaseDirectory.checkedRows (DeclaredBody.definition scratch) ticks program = some a)
    {backing : BatchCursor.Storage}
    (alloc : BatchCursor.reserve w (a.directory.banks.any ReleaseDirectory.Bank.array) a.directory.cursorBanks.length
      (DeclaredWorkspace.arenaBytes a.directory) = some backing) :
    Placed s.offset bytes backing (DeclaredWorkspace.arenaBytes a.directory) := by
  have bounds := storage_bounds fits offset made view admit
  have width := w.width
  obtain ⟨_,parsed,_⟩ := DeclaredBody.admission_of_native admit
  have cursor := (ReleaseDirectory.cursor_storage parsed).1
  rw [dimensions.2] at cursor
  refine ⟨by rw [BatchCursor.reserve_slots alloc]; exact cursor,?_⟩
  simp only [BatchCursor.reserve,DeclaredWorkspace.layout,dimensions.1,width] at alloc
  simp only [dimensions.1,width] at bounds
  obtain ⟨_,_,_,limit,room⟩ := bounds
  split at alloc
  · rename_i separate
    obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp alloc
    rw [if_pos separate] at room
    exact ⟨limit,.inr ⟨rfl,room⟩⟩
  · rename_i resident
    cases alloc
    rw [if_neg resident] at room
    exact ⟨limit,.inl ⟨rfl,room.2⟩⟩

/-- The order array is a separate workspace member. Its 1,000
uint16_t entries cover even the last byte of the last live age. -/
theorem cursor_bounds {payload bytes bankBytes : Nat} {b : BatchCursor.Storage}
    (placed : Placed payload bytes b bankBytes)
    {q : CellWrite.Pointer} (inside : BatchCursor.inCursors BatchCursor.ageOrigin b.slots q) :
    q.block = 3 ∧ q.offset < 2000 ∧ q.block ≠ b.origin.block := by
  have bound := placed.1
  have separate := BatchCursor.separate_age b.separated
  simp only [BatchCursor.inCursors,BatchCursor.ageOrigin] at inside separate
  exact ⟨inside.1,by omega,by rw [inside.1]; exact separate.symm⟩

/-- A zero-length span may start just past the final bank byte. -/
theorem arena_bounds {payload bytes bankBytes : Nat} {b : BatchCursor.Storage}
    (placed : Placed payload bytes b bankBytes)
    {address len : Nat} (fit : address + len ≤ bankBytes) :
    let q := b.origin.add address
    ¬BatchCursor.inCursors BatchCursor.ageOrigin b.slots q ∧
    ((q.block = 0 ∧ 15 * 520 ≤ q.offset ∧
       payload + q.offset + len ≤ bytes ∧ bytes < 2^64) ∨
     (q.block = 1 ∧ q.offset + len ≤ bankBytes ∧ bankBytes ≤ 520000)) := by
  rcases placed with ⟨_,limit,⟨origin,room,hi⟩ | ⟨origin,_⟩⟩ <;>
    simp [BatchCursor.inCursors,BatchCursor.ageOrigin,CellWrite.Pointer.add,origin] <;> omega

end RegScript.CSource.DequeControl
