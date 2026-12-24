import RegScript.Nano.Directory.Position

namespace RegScript.NanoBase.DirectoryPosition
open ReleaseDirectory

/-- A canonical u32 consumes at least one live byte. Both the returned
cursor and the decoded number fit their corresponding physical words. -/
theorem read_limits (wire : Wire) (pos v next : Nat) (ok : read wire pos=some (v,next)) :
    pos<next ∧ next≤wire.length ∧ v<2^32 := by
  unfold read at ok
  obtain ⟨⟨n,rest⟩,field,eq⟩ := Option.map_eq_some_iff.mp ok
  cases eq
  unfold Header.readU32 at field
  cases h : Compute.readUleb 5 (wire.drop pos) with
  | none => simp [h] at field
  | some p =>
    obtain ⟨x,r⟩ := p
    by_cases small : x<2^32
    · simp [h,Option.filter_some,small] at field
      obtain ⟨rfl,rfl⟩ := field
      have used := congrArg List.length (Compute.read_canonical h)
      have len : 0 < (Compute.uleb x).length := by
        rw [Compute.uleb]; split <;> simp
      simp only [List.length_drop,List.length_append] at used
      exact ⟨by omega,Nat.sub_le ..,small⟩
    · simp [h,Option.filter_some,small] at field

/-- The circuit specializes its maximum bank loop to the backing
capacity. Each successfully parsed row occupies at least two bytes. -/
theorem banks_space (wire : Wire) (k used pos : Nat) (slots : List Bank) (arena next : Nat)
    (ok : banks wire k used pos=some (slots,arena,next)) : pos+2*k ≤ next := by
  induction k generalizing used pos slots arena next with
  | zero => cases ok; simp
  | succ k ih =>
    simp only [banks,bind,Option.bind_eq_some_iff] at ok
    obtain ⟨⟨a,i⟩,one,⟨b,j⟩,two,slot,_,⟨ss,e,u⟩,rec,final⟩ := ok
    cases final
    have one_ := (read_limits _ _ _ _ one).1
    have two_ := (read_limits _ _ _ _ two).1
    have tail := ih _ _ _ _ _ rec
    change pos+2*(k+1) ≤ u
    omega

theorem banks_limit (wire : Wire) (k used pos : Nat) (slots : List Bank) (arena next : Nat)
    (ok : banks wire k used pos=some (slots,arena,next)) (start : pos≤wire.length) : next≤wire.length := by
  induction k generalizing used pos slots arena next with
  | zero => cases ok; exact start
  | succ k ih =>
    simp only [banks,bind,Option.bind_eq_some_iff] at ok
    obtain ⟨⟨_,_⟩,_,⟨_,_⟩,two,_,_,⟨_,_,_⟩,rec,final⟩ := ok
    cases final
    exact ih _ _ _ _ _ rec (read_bound _ _ _ _ two)

theorem sizes_space (wire : Wire) (k pos : Nat) (ns : List Descriptor) (next : Nat)
    (ok : sizes wire k pos=some (ns,next)) : pos+k ≤ next := by
  induction k generalizing pos ns next with
  | zero => cases ok; simp
  | succ k ih =>
    simp only [sizes,bind,Option.bind_eq_some_iff] at ok
    obtain ⟨⟨_,i⟩,field,⟨_,_⟩,rec,final⟩ := ok
    cases final
    simp only [item,bind,Option.bind_eq_some_iff] at field
    obtain ⟨⟨_,p⟩,word,⟨_,rest⟩,opt,done⟩ := field
    cases done
    obtain ⟨one_,end_,_⟩ := read_limits _ _ _ _ word
    have suff := (DirectorySpans.extension_suffix opt).length_le
    rw [List.length_drop] at suff
    have tail := ih _ _ _ rec
    dsimp only at *
    omega

end RegScript.NanoBase.DirectoryPosition
