import RegScript.BankPlan
import RegScript.BankIsolation
import RegScript.ReleaseInterpreter

namespace RegScript.CSource.DeclaredBanks
open BankStorage ReleaseDirectory

def descriptor (b : ReleaseDirectory.Bank) : Descriptor := ⟨b.offset,b.shape,0,0⟩

def Table.fresh (m : Arena) (banks : List ReleaseDirectory.Bank) : Table :=
  ⟨m,banks.map descriptor⟩

theorem fresh_view (m : Arena) (bs : List ReleaseDirectory.Bank) :
    (Table.fresh m bs).view = bs.map ReleaseInterpreter.freshBank := by
  simp only [Table.fresh, Table.view, List.map_map]
  apply List.map_congr_left
  intro b _
  rfl

private theorem planned {start last : Nat} {bs : List ReleaseDirectory.Bank}
    (h : Plan start bs last) : ∀ b ∈ bs, b.admitted := by
  induction bs generalizing start with
  | nil => simp
  | cons a as ih =>
    intro b hb
    rcases List.mem_cons.mp hb with rfl | mem
    · exact h.2.1
    · exact ih h.2.2 b mem

private theorem end_pos (b : ReleaseDirectory.Bank) (ok : b.admitted) :
    (descriptor b).endPos = b.endOffset := by
  change b.offset + b.capacity*b.shape.stride = b.offset+b.stride*b.capacity
  rw [ok.2.2.2.1, Nat.mul_comm]

/-- A newly admitted program has valid banks in any prior arena. Empty
banks never read an uninitialized length word. -/
theorem fresh_valid {program : Bytes} {directory : Directory} {cost : Nat}
    (ok : parse program = some (directory,cost)) (m : Arena) :
    (Table.fresh m directory.banks).valid := by
  have plan := parse_plan ok
  have sorted := List.pairwise_iff_getElem.mp (plan_pairwise plan)
  constructor
  · intro d hd
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hd
    have good := planned plan b hb
    exact ⟨⟨good.2.2.1,Nat.zero_le _,good.2.1⟩,empty_sane _ _ rfl⟩
  · constructor
    · intro i j hi hj ne
      have hi' : i < directory.banks.length := by simpa [Table.fresh] using hi
      have hj' : j < directory.banks.length := by simpa [Table.fresh] using hj
      simp only [Table.fresh, List.getElem_map]
      unfold Separate
      rw [end_pos _ (planned plan _ (List.getElem_mem hi')),end_pos _ (planned plan _ (List.getElem_mem hj'))]
      rcases Nat.lt_or_gt_of_ne ne with lt | gt
      · exact Or.inl (sorted i j hi' hj' lt)
      · exact Or.inr (sorted j i hj' hi' gt)
    · intro d hd
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hd
      have admitted := planned plan b hb
      have endOk := admitted.2.2.2.2
      have width := admitted.1
      have stride : 0 < b.stride := by
        rw [← admitted.2.2.2.1]
        simp only [BankStorage.Shape.stride,Bank.shape]
        omega
      have bound := Nat.mul_le_mul_right b.capacity stride
      change b.capacity ≤ 520000
      unfold Bank.endOffset at endOk
      omega


end RegScript.CSource.DeclaredBanks
