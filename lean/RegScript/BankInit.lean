import RegScript.BankPlan
import RegScript.BankIsolation
import RegScript.ReleaseInterpreter

namespace RegScript.CSource.DeclaredBanks
open BankStorage ReleaseDirectory

def descriptor (b : ReleaseDirectory.Bank) : Descriptor := ⟨b.offset,b.shape,0,b.count⟩

def Table.fresh (m : Arena) (banks : List ReleaseDirectory.Bank) : Table :=
  ⟨if banks.any Bank.array then fun _ => 0 else m,banks.map descriptor⟩

private theorem zeroBytes (n : Nat) : (List.ofFn fun _ : Fin n => (0 : UInt8))=List.replicate n 0 := by
  apply List.ext_getElem <;> simp

theorem fresh_view (m : Arena) (bs : List ReleaseDirectory.Bank) :
    (Table.fresh m bs).view = bs.map ReleaseInterpreter.freshBank := by
  unfold Table.view Table.fresh
  simp only [List.map_map];apply List.map_congr_left
  intro b member
  change (⟨b.shape,((descriptor b).ring _).view b.shape⟩ : ReleaseMachine.Bank)=_
  apply congrArg (ReleaseMachine.Bank.mk b.shape)
  cases filled : b.array
  · simp [descriptor,Descriptor.ring,Descriptor.resident,Resident.view,Ring.view,
      Bank.count,Bank.initialValues,filled]
  · have any_ : bs.any Bank.array=true := List.any_eq_true.mpr ⟨b,member,filled⟩
    apply List.ext_getElem
    · simp [descriptor,Descriptor.ring,Descriptor.resident,Resident.view,Bank.initialValues]
    · intro i hi hj
      simp only [get_view,Bank.initialValues,List.getElem_replicate]
      unfold Ring.atForward
      cases flag : b.variable <;>
        simp [descriptor,Descriptor.ring,Descriptor.resident,Resident.view,project,any_,Bank.shape,
          readValue,storedSize,Bank.zeroValue,flag,zeroBytes]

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

/-- A newly admitted program has valid banks in any prior arena. Initially live
entries decode from the zero-backed allocation. -/
theorem fresh_valid {program : Bytes} {directory : Directory} {cost : Nat}
    (ok : parse program = some (directory,cost)) (m : Arena) :
    (Table.fresh m directory.banks).valid := by
  have plan := parse_plan ok
  have sorted := List.pairwise_iff_getElem.mp (plan_pairwise plan)
  constructor
  · intro d hd
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hd
    have good := planned plan b hb
    refine ⟨⟨good.2.2.1,?_,good.2.1⟩,?_⟩
    · change b.count≤b.capacity;unfold Bank.count;split <;> omega
    · have banks := fresh_view m directory.banks
      have ix := List.getElem_of_mem hb
      obtain ⟨i,hi,eq⟩ := ix
      have entry := congrArg (fun xs : List ReleaseMachine.Bank => xs[i]?) banks
      simp only [Table.view,Table.fresh,List.getElem?_map,List.getElem?_eq_getElem hi,Option.map_some] at entry
      rw [eq] at entry
      have values := congrArg ReleaseMachine.Bank.values (Option.some.inj entry)
      intro x inside
      change x∈((descriptor b).view (if directory.banks.any Bank.array then fun _ => 0 else m)).values at inside
      rw [values] at inside
      have same : x=b.zeroValue := (List.mem_replicate.mp inside).2
      subst x
      cases flag : b.variable <;> simp [descriptor,Bank.shape,Bank.zeroValue,BankStorage.Shape.accepts,flag]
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
