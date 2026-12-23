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

theorem place_ok {used raw cap : Nat} {b : Bank} (placed : place used raw cap = some b) :
    b.offset = used ∧ b.capacity = cap ∧ b.admitted ∧ b.widthWord ≤ 1544 := by
  let base := raw % 4096
  let code := if base≥2048 then base-2048 else base
  let array := decide (base≥2048)
  obtain ⟨bank,ok,rfl⟩ := Option.map_eq_some_iff.mp placed
  change placeBank used code cap array = some bank at ok
  let w := if code≤520 then code else code-520
  let stride := if code≤520 then w else w+2
  have legal : 0<code ∧ code≤1040 ∧ 0<cap := by
    apply Classical.byContradiction; intro h; simp [placeBank,guard,h,failure] at ok
  have width : 0<w ∧ w≤520 := by dsimp [w];split <;> omega
  change (do
    guard (0<code ∧ code≤1040 ∧ 0<cap)
    guard (used+cap*stride≤520000)
    pure (⟨used,cap,w+(if array then 1024 else 0),stride,0⟩ : Bank)) = some bank at ok
  by_cases space : used+cap*stride≤520000
  · simp [guard,legal,space] at ok
    subst bank
    have endOk : used+stride*cap≤520000 := by simpa only [Nat.mul_comm stride cap] using space
    have narrow : w%1024=w := Nat.mod_eq_of_lt (by omega)
    cases array <;> simp [Bank.admitted,Bank.width,Bank.shape,Bank.variable,BankStorage.Shape.stride,
      Bank.endOffset,narrow,width,legal.2.2,endOk] <;>
      dsimp [stride] at * <;> split <;> simp_all <;> omega
  · simp [guard,legal,space,failure] at ok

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
    obtain ⟨off,capEq,good,_⟩ := place_ok hb
    refine ⟨off,good,?_⟩
    have following : b.endOffset = start+cap*b.stride := by simp [Bank.endOffset,off,capEq,Nat.mul_comm]
    rw [following]
    exact ih _ _ _ _ _ (following ▸ good.2.2.2.2) ht

theorem parse_plan {program : List UInt8} {d : Directory} {cost : Nat}
    (ok : parse program = some (d,cost)) : Plan 0 d.banks d.bankBytes := by
  simp only [parse, layout, bind, Option.bind_eq_some_iff] at ok
  obtain ⟨⟨h,w⟩,_,⟨⟨bs,used,w'⟩,table,⟨_,_,⟨⟨sizes,body⟩,_,⟨⟨defs,main⟩,_,eq⟩⟩⟩⟩⟩ := ok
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
