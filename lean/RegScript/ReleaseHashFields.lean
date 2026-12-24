import RegScript.Wire

namespace RegScript.ReleaseHashFields

/-- The selector limit belongs to execution. Scanning only checks
minimal encoding and whether the selectors fit the enclosing range. -/
def read {σ : Type} (byte : StateT σ Option UInt8) : StateT σ Option (Nat × Nat) := do
  let field ← byte
  let width := (field.toNat &&& 31) + 1
  let count := field.toNat >>> 5
  if count ≠ 0 then return (width,count)
  let extended := (← byte).toNat
  guard (extended = 0 ∨ extended > 7)
  return (width,extended)

theorem split_eq (field : UInt8) :
    ((field.toNat &&& 31) + 1, field.toNat >>> 5) =
      (field.toNat % 32 + 1, field.toNat / 32) := by
  have all : ∀ i : Fin 256, ((i.val &&& 31) + 1, i.val >>> 5) =
      (i.val % 32 + 1, i.val / 32) := by decide +kernel
  exact all ⟨_,field.toNat_lt⟩

def byte : StateT (List UInt8) Option UInt8
  | [] => none
  | b::bs => some (b,bs)

theorem inline (field : UInt8) (rest : List UInt8) (short : 32 ≤ field.toNat) :
    read byte (field::rest) = some ((field.toNat % 32 + 1,field.toNat / 32),rest) := by
  have eq := split_eq field
  simp only [Prod.mk.injEq] at eq
  simp [read,bind,StateT.bind,byte,eq.1,eq.2,show field.toNat / 32 ≠ 0 by omega]
  rfl

theorem extended (field count : UInt8) (rest : List UInt8) (long : field.toNat < 32) :
    read byte (field::count::rest) =
      if count.toNat = 0 ∨ 7 < count.toNat then some ((field.toNat + 1,count.toNat),rest)
      else none := by
  have eq := split_eq field
  simp only [Prod.mk.injEq] at eq
  by_cases ok : count.toNat = 0 ∨ 7 < count.toNat <;>
    simp [read,bind,StateT.bind,byte,eq.1,eq.2,Nat.mod_eq_of_lt long,Nat.div_eq_of_lt long,
      guard,ok,failure,StateT.failure] <;> rfl

def headerSize (count : Nat) := if 1 ≤ count ∧ count ≤ 7 then 1 else 2

theorem consumed {wire tail : List UInt8} {width count : Nat}
    (hit : read byte wire = some ((width,count),tail)) :
    headerSize count ≤ wire.length ∧ tail = wire.drop (headerSize count) := by
  cases wire with
  | nil => contradiction
  | cons field rest =>
    by_cases short : 32 ≤ field.toNat
    · rw [inline _ _ short] at hit
      cases hit
      have bound := field.toNat_lt
      simp [headerSize,show 1 ≤ field.toNat / 32 ∧ field.toNat / 32 ≤ 7 by omega]
    · have long := Nat.lt_of_not_ge short
      cases rest with
      | nil =>
        have eq := (Prod.mk.inj (split_eq field)).2
        simp [read,bind,StateT.bind,byte,eq,Nat.div_eq_of_lt long] at hit
      | cons n xs =>
        rw [extended _ _ _ long] at hit
        split at hit <;> try contradiction
        cases hit
        simp [headerSize,show ¬(1 ≤ n.toNat ∧ n.toNat ≤ 7) by omega]

def frame (wire : List UInt8) : Option Wire.Frame := do
  let ((_,count),_) ← read byte wire
  Wire.fixed (headerSize count + count) wire

theorem inline_frame (field : UInt8) (selectors rest : List UInt8)
    (short : 32 ≤ field.toNat) (size : selectors.length = field.toNat / 32) :
    frame ((field :: selectors) ++ rest) = some (.op (field :: selectors) rest) := by
  have bound := field.toNat_lt
  have fits : 1 ≤ field.toNat / 32 ∧ field.toNat / 32 ≤ 7 := by omega
  rw [List.cons_append,frame,inline _ _ short]
  simp only [bind,Option.bind_some,headerSize,if_pos fits,Wire.fixed]
  rw [← List.cons_append,Wire.span_append _ _ _ (by simp [size,Nat.add_comm])]
  rfl

theorem extended_frame (field count : UInt8) (selectors rest : List UInt8)
    (long : field.toNat < 32) (size : selectors.length = count.toNat) :
    frame ((field :: count :: selectors) ++ rest) =
      if count.toNat = 0 ∨ 7 < count.toNat then some (.op (field :: count :: selectors) rest)
      else none := by
  rw [List.cons_append,List.cons_append,frame,extended _ _ _ long]
  split
  · rename_i ok
    have large : ¬(1 ≤ count.toNat ∧ count.toNat ≤ 7) := by omega
    simp only [bind,Option.bind_some,headerSize,if_neg large,Wire.fixed]
    rw [← List.cons_append,← List.cons_append,Wire.span_append _ _ _ (by simp; omega)]
    rfl
  · rfl

#guard (frame []).isNone
#guard (frame [31]).isNone
#guard (frame [224,1,2,3,4,5,6]).isNone
#guard (frame [0,8,1,2,3,4,5,6,7]).isNone

theorem partitions (wire args rest : List UInt8) (ok : frame wire = some (.op args rest)) :
    wire = args ++ rest := by
  obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp ok
  suffices ∀ n, Wire.fixed n wire = some (.op args rest) → wire = args ++ rest from this _ hit
  intro n found
  obtain ⟨_,span,eq⟩ := Option.bind_eq_some_iff.mp found
  simp only [Wire.span] at span
  split at span <;> try contradiction
  cases span
  cases eq
  exact (List.take_append_drop _ _).symm

end RegScript.ReleaseHashFields
