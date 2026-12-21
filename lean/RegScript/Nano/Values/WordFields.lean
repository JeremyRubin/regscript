import RegScript.Nano.Payload.Word

namespace RegScript.NanoBase.WalkPayload
open VM

structure NumberField where
  tagBytes : Nat
  width : Nat
  value : Nat
  fee : Nat

def numberField (compact : Bool) (xs : Bytes) : Option NumberField := do
  if compact then
    let (n,remaining) ← readCompact xs
    let used := xs.length-remaining.length
    if n≤252 then return ⟨0,1,n,1⟩
    return ⟨1,used-1,n,if used=9 then 2 else 1⟩
  guard (4≤xs.length)
  return ⟨0,4,littleEndian (xs.take 4),1⟩

theorem compactLayout (xs rest : Bytes) (n : Nat) (parsed : readCompact xs=some (n,rest)) :
    let used := xs.length-rest.length
    (n≤252 → used=1 ∧ littleEndian (xs.take 1)=n) ∧
    (252<n → littleEndian ((xs.drop 1).take (used-1))=n) ∧
    (used=9 ↔ 4294967295<n) ∧ xs.drop used=rest ∧ used≤xs.length ∧ 0<used := by
  let used := xs.length-rest.length
  have facts := compactBounds xs rest n parsed
  have size : used=Wire.compactWidth n := by
    obtain ⟨pre,size,rfl⟩ := Wire.compact_prefix _ _ _ parsed
    simpa [used] using size
  intro byteCount
  have tag : (byteCount=9 ↔ 4294967295<n) := by
    change used=9 ↔ _
    rw [size,Wire.compactWidth];split <;> first | omega | split <;> first | omega | split <;> omega
  refine ⟨?_,?_,tag,facts.2.2,by dsimp [byteCount];omega,by dsimp [byteCount];omega⟩
  · intro small
    constructor
    · change used=1;rw [size,Wire.compactWidth,if_pos (by omega)]
    · cases xs with
      | nil => contradiction
      | cons b tail =>
        have widths := Wire.CPolicyFrame.prefix_width b tail rest n parsed
        rw [Wire.compactWidth,if_pos (by omega)] at widths
        have short : b<253 := by
          by_cases tiny : b<253
          · exact tiny
          exfalso
          have field : (Wire.CPolicyFrame.fieldWidth b).toNat≠0 := by
            unfold Wire.CPolicyFrame.fieldWidth
            rw [if_neg tiny];split <;> first | decide | split <;> decide
          omega
        simp [readCompact,short] at parsed
        obtain ⟨rfl,rfl⟩ := parsed
        simp [littleEndian]
  · intro large
    cases xs with
    | nil => contradiction
    | cons b tail =>
      have widths := Wire.CPolicyFrame.prefix_width b tail rest n parsed
      have fieldSize : byteCount-1=(Wire.CPolicyFrame.fieldWidth b).toNat := by
        change used-1=_;rw [size,widths.1];omega
      rw [fieldSize]
      by_cases short : b<253
      · simp [readCompact,short] at parsed
        have toNat : b.toNat<253 := short
        omega
      · have value (w lo : Nat) (read : (do
              guard ((tail.take w).length=w)
              guard (lo≤littleEndian (tail.take w))
              pure (littleEndian (tail.take w),tail.drop w) : Option (Nat × Bytes))=some (n,rest)) :
              littleEndian (tail.take w)=n := by
          obtain ⟨_,_,next⟩ := Option.bind_eq_some_iff.mp read
          obtain ⟨_,_,out⟩ := Option.bind_eq_some_iff.mp next
          exact congrArg Prod.fst (Option.some.inj out)
        by_cases two : b=253
        · subst b;exact value 2 253 parsed
        by_cases four : b=254
        · subst b;exact value 4 65536 parsed
        have last : b=255 := UInt8.toNat_inj.mp (by
          have below := b.toNat_lt
          have low : 253≤b.toNat := Nat.le_of_not_gt short
          have a : b.toNat≠253 := by intro h;exact two (UInt8.toNat_inj.mp h)
          have c : b.toNat≠254 := by intro h;exact four (UInt8.toNat_inj.mp h)
          change b.toNat=255;omega)
        subst b;exact value 8 4294967296 parsed

theorem fieldView (compact : Bool) (xs : Bytes) (field : NumberField) (parsed : numberField compact xs=some field) :
    field.tagBytes+field.width≤xs.length ∧ field.value=littleEndian ((xs.drop field.tagBytes).take field.width) ∧ field.fee≤2 := by
  cases compact with
  | false =>
    simp only [numberField,Bool.false_eq_true,if_false,guard,bind] at parsed
    split at parsed <;> try contradiction
    cases Option.some.inj parsed;simp_all
  | true =>
    simp only [numberField,if_true,bind,Option.bind_eq_some_iff] at parsed
    obtain ⟨⟨n,rest⟩,got,out⟩ := parsed
    obtain ⟨short,long,_,_,room,live⟩ := compactLayout _ _ _ got
    by_cases tiny : n≤252
    · rw [if_pos tiny] at out;cases Option.some.inj out
      have h := short tiny;simp only [Nat.zero_add,List.drop_zero];exact ⟨by omega,h.2.symm,by decide⟩
    · rw [if_neg tiny] at out;cases Option.some.inj out
      change 1+(xs.length-rest.length-1)≤xs.length ∧ _ ∧ (if xs.length-rest.length=9 then 2 else 1)≤2
      exact ⟨by omega,(long (by omega)).symm,by split <;> decide⟩

def numberResult (compact : Bool) (dst : Nat) (st : ReleaseMachine.State) : Option ReleaseMachine.State := do
  let field ← numberField compact st.stream
  let paid ← WalkMeter.chargeState {st with code:=[]} field.fee 0
  return (← ReleaseMachine.write dst (ReleaseWords.word field.value)
    {paid with stream:=st.stream.drop (field.tagBytes+field.width)}).2

end RegScript.NanoBase.WalkPayload
