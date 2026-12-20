import RegScript.CSource.Workspace.Allocation
import RegScript.CSourceDeclaredWorkspace

namespace RegScript.CSource.Workspace
open BankStorage

/-- Host layout and contents of a successful allocation. The second
allocator supplies any separate cursor and bank storage. -/
structure Storage where
  offset : Nat
  contents : Arena
  malloc : Nat → Option Arena

/-- Interpret the fields as a release workspace. The imported
constructor supplies the required width on every successful path. -/
def resident (s : Storage) (fields : Store) : Option DeclaredWorkspace.Workspace := do
  let .num slots ← fields.lookup "resident_slots" | none
  let .num width ← fields.lookup "cell_width" | none
  if h : width = 520 then
    return ⟨slots, width, h, fun i => s.contents (s.offset + i), s.malloc⟩
  else none

def backing (s : Storage) (slots : Nat) : DeclaredWorkspace.Workspace :=
  ⟨slots, 520, rfl, fun i => s.contents (s.offset + i), s.malloc⟩

theorem resident_eq (s : Storage) (slots : Nat) :
    resident s (initialFields slots) = some (backing s slots) := rfl

set_option maxRecDepth 4096 in
theorem payload_bound {a : Allocator} (fits : a.fits) {s : Storage} (offset : s.offset ≤ a.header)
    {pre : UInt64} {bytes : Nat} {st : State} {w : DeclaredWorkspace.Workspace}
    (made : create a pre = some (.returned (.base bytes) st))
    (view : resident s st.fields = some w) :
    15 ≤ w.residentSlots ∧ w.residentSlots ≤ 1015 ∧
    bytes = a.header + w.residentSlots * w.cellWidth ∧
    s.offset + w.residentSlots * w.cellWidth ≤ bytes ∧ bytes < 2^64 := by
  by_cases big : pre.toNat > 1000
  · rw [too_large a pre big] at made
    cases made
  rw [create_eq a fits pre (by omega)] at made
  split at made
  · cases made
    rw [resident_eq] at view
    cases view
    unfold Allocator.fits at fits
    dsimp only [backing]
    exact ⟨Nat.le_add_right _ _, by omega, rfl, Nat.add_le_add_right offset _, by omega⟩
  · cases made

end RegScript.CSource.Workspace
