import RegScript.Compute

namespace RegScript.NanoBase.SizedHeader

def extra (h : Compute.Header) :=
  if h.banks ≥ 8 ∨ h.routines ≥ 8 ∨ (h.banks ≥ 7 ∧ h.routines ≥ 7) then 1 else 0

def base (h : Compute.Header) : Nat :=
  1+(h.declared.map (fun n => (Compute.uleb n).length)).getD 0

def consumed (h : Compute.Header) := base h + extra h

private theorem counts_drop {code : Nat} {declared : Option Nat} {wire tail : List Compute.Byte}
    {h : Compute.Header} (ok : Compute.readCounts code declared wire = some (h,tail)) :
    wire.drop (extra h) = tail ∧ h.declared = declared ∧ wire.length = extra h + tail.length := by
  unfold Compute.readCounts at ok
  split at ok
  · cases ok
    simp only [extra]
    split
    · omega
    · simp
  · cases wire with
    | nil => contradiction
    | cons n rest =>
      simp [guard,failure] at ok
      split at ok
      · obtain ⟨rfl,rfl⟩ := ok
        simp only [extra]
        split
        · simp [Nat.add_comm]
        · omega
      · contradiction

theorem tail_eq (wire : List Compute.Byte) (h : Compute.Header) (tail : List Compute.Byte)
    (ok : Compute.readHeader wire = some (h,tail)) :
    wire.drop (consumed h) = tail ∧ wire.length = consumed h + tail.length := by
  cases wire with
  | nil => contradiction
  | cons b bs =>
    simp only [Compute.readHeader] at ok
    split at ok
    · obtain ⟨drop,decl,size⟩ := counts_drop ok
      simp [consumed,base,decl,Nat.add_comm 1,drop,size,Nat.add_assoc]
    · simp only [bind,Option.bind_eq_some_iff] at ok
      obtain ⟨⟨n,rest⟩,read,ok⟩ := ok
      split at ok
      · contradiction
      · obtain ⟨drop,decl,size⟩ := counts_drop ok
        have canon := Compute.read_canonical read
        subst bs
        simp only [consumed,base,decl,Option.map_some,Option.getD_some]
        constructor
        · rw [← List.drop_drop,Nat.add_comm 1,List.drop_succ_cons,List.drop_left,drop]
        · simp at size; simp only [List.length_cons,List.length_append]; omega

end RegScript.NanoBase.SizedHeader
