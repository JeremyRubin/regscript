import RegScript.ReleaseDirectory

namespace RegScript.ReleaseDirectory

private theorem descriptor_arity {wire rest : Wire} {row : Descriptor}
    (h : descriptor Header.readU32 octet wire = some (row,rest)) : row.arity ≤ 15 := by
  simp only [descriptor,bind,Option.bind_eq_some_iff,Prod.exists] at h
  obtain ⟨tag,_,_,h⟩ := h
  split at h
  · cases h
    dsimp
    omega
  · simp only [Option.bind_eq_some_iff,Prod.exists] at h
    obtain ⟨ext,_,_,_,_,h⟩ := h
    split at h
    · cases h
      dsimp
      omega
    · simp only [Option.bind_eq_some_iff,Prod.exists] at h
      obtain ⟨_,_,_,_,_,_,_,_,h⟩ := h
      cases h
      dsimp
      omega

private theorem entries_arity {wire rest : Wire} {entries : List Descriptor} {count : Nat}
    (h : lengths (descriptor Header.readU32 octet) count wire = some (entries,rest))
    (row : Descriptor) (member : row ∈ entries) : row.arity ≤ 15 := by
  induction count generalizing wire entries with
  | zero => cases h; contradiction
  | succ count ih =>
    simp only [lengths,bind,Option.bind_eq_some_iff,Prod.exists] at h
    obtain ⟨entry,_,first,rows,_,tail,eq⟩ := h
    cases eq
    rcases List.mem_cons.mp member with rfl | later
    · exact descriptor_arity first
    · exact ih tail later

/-- Both the compact signature and the extended return-mask encoding
select a prefix of the fifteen named argument registers. -/
theorem arity_bound {program : Bytes} {d : Directory} {cost : Nat}
    (ok : parse program = some (d,cost)) (n : Nat) (member : n ∈ d.arities) : n ≤ 15 := by
  simp only [parse,layout,bind,Option.bind_eq_some_iff,Prod.exists] at ok
  obtain ⟨_,_,_,_,_,_,_,_,_,rows,_,read,_,_,_,eq⟩ := ok
  cases eq
  obtain ⟨row,h,rfl⟩ := List.mem_map.mp member
  exact entries_arity read row h

end RegScript.ReleaseDirectory
