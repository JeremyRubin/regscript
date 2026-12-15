import RegScript.ReleaseDirectory
import RegScript.BankStorage

/-! Byte layout induced by the directory, before reading any bank payload. -/
namespace RegScript.ReleaseDirectory

def Bank.shape (b : Bank) : BankStorage.Shape := ⟨b.width,b.capacity,b.variable⟩
def Bank.endOffset (b : Bank) := b.offset + b.stride*b.capacity

def Bank.admitted (b : Bank) : Prop :=
  0 < b.width ∧ b.width ≤ 520 ∧ 0 < b.capacity ∧ b.shape.stride = b.stride ∧
    b.endOffset ≤ 520000

def Plan (start : Nat) : List Bank → Nat → Prop
  | [], last => start = last ∧ last ≤ 520000
  | b :: bs, last => b.offset = start ∧ b.admitted ∧ Plan b.endOffset bs last

private theorem place_ok {used code cap : Nat} {b : Bank} (ok : place used code cap = some b) :
    b.offset = used ∧ b.capacity = cap ∧ b.admitted := by
  by_cases bounds : 0 < code ∧ code ≤ 1040 ∧ 0 < cap
  · by_cases fixed : code ≤ 520
    · by_cases space : used+cap*code ≤ 520000
      · simp [place, guard, bounds, fixed, space] at ok
        subst b
        simp [Bank.admitted, Bank.shape, Bank.variable, BankStorage.Shape.stride, Bank.endOffset,
          bounds, fixed]
        simpa [Nat.mul_comm] using space
      · simp [place, guard, failure, bounds, fixed, space] at ok
    · by_cases space : used+cap*(code-520+2) ≤ 520000
      · simp [place, guard, bounds, fixed, space] at ok
        subst b
        simp [Bank.admitted, Bank.shape, Bank.variable, BankStorage.Shape.stride, Bank.endOffset,
          Nat.mul_comm, bounds, space]
        omega
      · simp [place, guard, failure, bounds, fixed, space] at ok
  · simp [place, guard, failure, bounds] at ok

theorem bankTable_plan (read : Read) (n start : Nat) (wire : Wire) (bs : List Bank) (endPos : Nat)
    (rest : Wire) (startOk : start ≤ 520000)
    (ok : bankTable read place n start wire = some (bs,endPos,rest)) : Plan start bs endPos := by
  induction n generalizing start wire bs endPos rest with
  | zero =>
    simp [bankTable] at ok
    obtain ⟨rfl,rfl,rfl⟩ := ok
    exact ⟨rfl,startOk⟩
  | succ n ih =>
    simp only [bankTable, bind, Option.bind_eq_some_iff] at ok
    obtain ⟨⟨code,w⟩,_,⟨⟨cap,w'⟩,_,⟨b,hb,⟨⟨tail,last,rem⟩,ht,eq⟩⟩⟩⟩ := ok
    rcases Option.some.inj eq with ⟨⟩
    obtain ⟨off,capEq,good⟩ := place_ok hb
    refine ⟨off,good,?_⟩
    have following : b.endOffset = start+cap*b.stride := by simp [Bank.endOffset,off,capEq,Nat.mul_comm]
    rw [following]
    exact ih _ _ _ _ _ (following ▸ good.2.2.2.2) ht

theorem parse_plan {program : List UInt8} {d : Directory} {cost : Nat}
    (ok : parse program = some (d,cost)) : Plan 0 d.banks d.bankBytes := by
  simp only [parse, layout, bind, Option.bind_eq_some_iff] at ok
  obtain ⟨⟨h,w⟩,_,⟨⟨bs,used,w'⟩,table,⟨⟨n,w''⟩,_,⟨_,_,⟨⟨sizes,body⟩,_,⟨⟨defs,main⟩,_,eq⟩⟩⟩⟩⟩⟩ := ok
  rcases Option.some.inj eq with ⟨⟩
  exact bankTable_plan _ _ _ _ _ _ _ (by decide) table

private theorem plan_lower {bs : List Bank} {start last : Nat} (h : Plan start bs last) :
    ∀ b ∈ bs, start ≤ b.offset := by
  induction bs generalizing start with
  | nil => simp
  | cons a as ih =>
    intro b hb
    rcases List.mem_cons.mp hb with rfl | mem
    · exact Nat.le_of_eq h.1.symm
    · have after := ih h.2.2 b mem
      have eq := h.1
      unfold Bank.endOffset at after
      omega

theorem plan_pairwise {bs : List Bank} {start last : Nat} (h : Plan start bs last) :
    bs.Pairwise (fun a b => a.endOffset ≤ b.offset) := by
  induction bs generalizing start with
  | nil => exact .nil
  | cons a as ih => exact .cons (plan_lower h.2.2) (ih h.2.2)

end RegScript.ReleaseDirectory
