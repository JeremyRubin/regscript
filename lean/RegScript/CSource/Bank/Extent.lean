import RegScript.BankBorrows
import RegScript.BankTable
import RegScript.CSourceDeclaredWorkspace

namespace RegScript.CSource.DeclaredBanks
open BankStorage ReleaseDirectory

/-- All descriptors fit the bank view. For the implicit queue this
view includes the separate length words. -/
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

theorem table_bounds {program : Bytes} {d : Directory} {cost : Nat}
    (ok : parse program = some (d,cost)) (m : Arena) :
    let t := DeclaredWorkspace.table d m
    t.valid ∧ t.fits (DeclaredWorkspace.viewBytes d) ∧ DeclaredWorkspace.viewBytes d ≤ 522000 := by
  unfold DeclaredWorkspace.table DeclaredWorkspace.descriptors DeclaredWorkspace.viewBytes
  by_cases empty : d.banks.isEmpty
  · simp only [empty,if_true]
    refine ⟨⟨?_,?_,?_⟩,?_,Nat.le_refl _⟩
    · intro b member
      simp only [Table.fresh,List.map_cons,List.map_nil,List.mem_singleton] at member
      subst b
      refine ⟨⟨by change 0 < 1000; decide,by change 0 ≤ 1000; decide,by decide⟩,?_⟩
      intro v h
      change v ∈ ([] : List Bytes) at h
      contradiction
    · intro i j hi hj ne
      change i < 1 at hi
      change j < 1 at hj
      omega
    · intro b member
      simp only [Table.fresh,List.map_cons,List.map_nil,List.mem_singleton] at member
      subst b
      decide
    · intro b member
      simp only [Table.fresh,List.map_cons,List.map_nil,List.mem_singleton] at member
      subst b
      decide
  · simp only [if_neg empty]
    exact ⟨fresh_valid ok _,fresh_fits ok _,
      Nat.le_trans (DeclaredWorkspace.plan_bounds (parse_plan ok)).2.1 (by decide)⟩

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
