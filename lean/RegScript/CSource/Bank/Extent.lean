import RegScript.BankBorrows
import RegScript.BankTable
import RegScript.CSourceDeclaredWorkspace

namespace RegScript.CSource.DeclaredBanks
open BankStorage ReleaseDirectory

/-- The declared arena excludes the cursor prefix. Its exact length
can be smaller than the global limit even after an allocation. -/
def Table.fits (t : Table) (bytes : Nat) : Prop :=
  ∀ d ∈ t.banks, 0 < d.shape.stride ∧ d.endPos ≤ bytes

private theorem planned_extent {start bytes : Nat} {banks : List ReleaseDirectory.Bank}
    (plan : Plan start banks bytes) (b : ReleaseDirectory.Bank) (mem : b ∈ banks) :
    b.admitted ∧ b.endOffset ≤ bytes := by
  induction banks generalizing start with
  | nil => cases mem
  | cons head rest ih =>
    rcases List.mem_cons.mp mem with rfl | later
    · exact ⟨plan.2.1, (DeclaredWorkspace.plan_bounds plan.2.2).1⟩
    · exact ih plan.2.2 later

theorem fresh_fits {program : Bytes} {d : Directory} {cost : Nat}
    (ok : parse program = some (d,cost)) (m : Arena) :
    (Table.fresh m d.banks).fits d.bankBytes := by
  intro desc member
  obtain ⟨b,inTable,rfl⟩ := List.mem_map.mp member
  obtain ⟨good,bound⟩ := planned_extent (parse_plan ok) b inTable
  constructor
  · have pos := good.1
    simp only [descriptor, Shape.stride, Bank.shape]
    omega
  · change b.offset + b.capacity*b.shape.stride ≤ d.bankBytes
    rw [good.2.2.2.1, Nat.mul_comm]
    exact bound

/-- Only `first` and `count` can change on publication. -/
theorem publish_fits {t : Table} {bytes id : Nat} {d : Descriptor}
    (fits : t.fits bytes) (selected : t.banks[id]? = some d) (r : Resident) :
    (t.publish id r d).fits bytes := by
  intro b member
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp member
  have lt : j < t.banks.length := by simpa [Table.publish] using hj
  simp only [Table.publish,List.getElem_set]
  split
  · exact fits d (List.mem_iff_getElem?.mpr ⟨id,selected⟩)
  · exact fits _ (List.getElem_mem lt)

theorem update_fits {t next : Table} {bytes id : Nat} {value : α}
    {op : Descriptor → Resident → Option (α × Resident)}
    (fits : t.fits bytes) (ok : t.update id op = some (value,next)) :
    next.fits bytes := by
  simp only [Table.update,bind,Option.bind_eq_some_iff] at ok
  obtain ⟨d,selected,⟨_,r⟩,_,eq⟩ := ok
  cases eq
  exact publish_fits fits selected r

theorem capture_fits {t next : Table} {bytes id n : Nat} {parts : List Borrow}
    (fits : t.fits bytes) (ok : t.capture id n = some (parts,next)) :
    next.fits bytes := by
  simp only [Table.capture,bind,Option.bind_eq_some_iff] at ok
  obtain ⟨d,selected,_,_,eq⟩ := ok
  cases eq
  exact publish_fits fits selected _

end RegScript.CSource.DeclaredBanks
