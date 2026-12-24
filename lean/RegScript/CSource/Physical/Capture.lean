import RegScript.CSource.Physical.Slot

namespace RegScript.CSource.ResidentRegisters
open VM DeclaredBanks

/-- Snapshot each span in forward order, after subtracting the
group size. Publishing the shorter bank leaves its bytes intact. -/
def File.capture (f : File) (b : BatchCursor.Storage) (bankBytes : Nat) (t : Table)
    (id n : Nat) : Option (List Borrow × Table) := do
  let d ← t.banks[id]?
  guard (n ≤ d.count)
  let r := cut t d n
  let m := f.shared b bankBytes r.arena
  let spans := List.ofFn fun i : Fin n => slot m b d (r.count+i.val)
  return (spans,t.publish id r d)

theorem File.capture_eq (f : File) (b : BatchCursor.Storage) {t : Table} {bankBytes : Nat}
    (valid : t.valid) (fits : t.fits bankBytes) (bound : bankBytes ≤ 522000) (id n : Nat) :
    f.capture b bankBytes t id n = t.capture id n := by
  unfold File.capture Table.capture
  cases selected : t.banks[id]? with
  | none => rfl
  | some d =>
    by_cases enough : n ≤ d.count
    · have member := List.mem_iff_getElem?.mpr ⟨id,selected⟩
      have same : (fun i : Fin n => slot (f.shared b bankBytes t.arena) b d (d.count-n+i.val)) =
          (fun i : Fin n => borrowAt t.arena d (d.count-n+i.val)) := by
        funext i
        exact slot_eq f valid fits bound member (by omega)
      simp only [bind,Option.bind_some,cut,captureGroup,same]
    · simp [guard,enough,failure]

end RegScript.CSource.ResidentRegisters
