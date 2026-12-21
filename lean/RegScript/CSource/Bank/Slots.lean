import RegScript.CSource.Bank.Extent

namespace RegScript.CSource.DeclaredBanks

/-- A plural segment consumes entries from the back. Its metadata
update leaves the arena and the addressing of all slots intact. -/
def Table.slots (t : Table) :=
  (t.arena,t.banks.map fun d => {d with count := 0})

theorem slots_member {t u : Table} (same : t.slots = u.slots) {d : Descriptor}
    (member : d ∈ t.banks) : ∃ n, {d with count := n} ∈ u.banks := by
  have present : {d with count := 0} ∈ t.slots.2 := List.mem_map_of_mem member
  rw [same] at present
  obtain ⟨e,found,eq⟩ := List.mem_map.mp present
  refine ⟨e.count,?_⟩
  cases d; cases e
  cases eq
  exact found

theorem slots_fits {t u : Table} {bytes : Nat} (same : t.slots = u.slots)
    (fits : t.fits bytes) : u.fits bytes := by
  intro d member
  obtain ⟨n,old⟩ := slots_member same.symm member
  exact fits {d with count := n} old

theorem capture_slots {old next : Table} {id n : Nat} {parts : List Borrow}
    (ok : old.capture id n = some (parts,next)) : next.slots = old.slots := by
  cases selected : old.banks[id]? with
  | none => simp [Table.capture,selected] at ok
  | some d =>
    by_cases enough : n ≤ d.count
    · simp [Table.capture,selected,guard,enough] at ok
      rw [←ok.2]
      obtain ⟨lt,rfl⟩ := List.getElem_of_getElem? selected
      simp only [Table.slots,Table.publish,cut,List.map_set]
      have index : id < old.slots.2.length := by simpa [Table.slots] using lt
      have value : old.slots.2[id] = {old.banks[id] with count := 0} := by simp [Table.slots]
      exact congrArg (Prod.mk old.arena) (show old.slots.2.set id {old.banks[id] with count := 0} =
        old.slots.2 by rw [← value,List.set_getElem_self])
    · simp [Table.capture,selected,guard,enough,failure] at ok

end RegScript.CSource.DeclaredBanks
