import RegScript.CPolicyFrame

namespace RegScript.Wire.CPolicyFrame

private theorem fixed_nonempty {n : Nat} {bs rest : Bytes} (positive : 0 < n) :
    fixed n bs ≠ some (.op [] rest) := by
  rw [fixed_prefix]
  split
  · rename_i fits
    intro h
    injection h with h
    injection h with h _
    have len := congrArg List.length h
    simp only [List.length_take,List.length_nil,Nat.min_eq_left fits] at len
    omega
  · simp

private theorem has_kind (shape : Nat) (k : UInt8) (bs rest : Bytes) :
    framed shape k bs ≠ some (.op [] rest) := by
  intro bad
  unfold framed at bad
  split at bad
  · simp only [bind,Option.bind_eq_some_iff,Prod.exists] at bad
    obtain ⟨n,r,_,h⟩ := bad
    exact fixed_nonempty (by omega) h
  · cases bs <;> simp [Option.bind_eq_some_iff] at bad
  · cases bs with
    | nil => cases bad
    | cons b bs =>
      dsimp only at bad
      split at bad
      · exact fixed_nonempty (by omega) bad
      · simp only [bind,Option.bind_eq_some_iff,Prod.exists] at bad
        obtain ⟨n,r,_,h⟩ := bad
        split at h
        · cases h
        · exact fixed_nonempty (by omega) h
  · exact fixed_nonempty (by split <;> decide) bad
  · cases bad
  · exact fixed_nonempty (by omega) bad

/-- Every ordinary policy frame includes its selector in the operand bytes,
including instructions that take no further operands. -/
theorem op_has_kind {h : UInt8} {bytes args rest : Bytes} (family : h.toNat / 16 = 11)
    (parsed : frame h bytes = some (.op args rest)) : args ≠ [] := by
  rintro rfl
  cases bytes with
  | nil => simp [frame,family,policyFrame] at parsed
  | cons k bs =>
    rw [instruction_eq _ _ _ family] at parsed
    split at parsed
    · cases parsed
    · exact has_kind _ _ _ _ parsed

end RegScript.Wire.CPolicyFrame
