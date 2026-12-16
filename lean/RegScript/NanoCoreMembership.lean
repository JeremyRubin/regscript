import RegScript.NanoPolicyMembership
import RegScript.NanoScannedAtoms

namespace RegScript.NanoBase.RawSpend
open ScannedOperands ReleaseControl

private theorem one (xs : Bytes) (width : xs.length=1) : ∃ b,xs=[b] := by
  cases xs with
  | nil => simp at width
  | cons b tail => obtain rfl := List.length_eq_zero_iff.mp (show tail.length=0 by simp_all);exact ⟨_,rfl⟩

private theorem three (xs : Bytes) (width : xs.length=3) : ∃ a b c,xs=[a,b,c] := by
  rcases xs with _|⟨a,_|⟨b,tail⟩⟩ <;> simp at width
  obtain ⟨c,rfl⟩ := one tail (by omega);exact ⟨_,_,_,rfl⟩

private theorem four (xs : Bytes) (width : xs.length=4) : ∃ a b c d,xs=[a,b,c,d] := by
  rcases xs with _|⟨a,tail⟩ <;> simp at width
  obtain ⟨b,c,d,rfl⟩ := three tail width;exact ⟨_,_,_,_,rfl⟩

private theorem five (xs : Bytes) (width : xs.length=5) : ∃ a b c d e,xs=[a,b,c,d,e] := by
  rcases xs with _|⟨a,tail⟩ <;> simp at width
  obtain ⟨b,c,d,e,rfl⟩ := four tail width;exact ⟨_,_,_,_,_,rfl⟩

/-- Reconstruct each typed instruction directly from the committed
operand count. A vector may declare any byte count, including counts
which the instruction subsequently rejects. -/
theorem coreMembership (h : UInt8) (args : Bytes) (form : Core h args)
    (vector : ∀ size count tags,h.toNat/16=1 → count.toNat=tags.length → DataAtom (.ordinary h (size::count::tags)))
    (path : ∀ a b c d e,h.toNat/16=7 → DataAtom (.ordinary h [a,b,c,d,e]))
    (chain : ∀ a b c d count tags,h.toNat/16=14 → count.toNat=tags.length → DataAtom (.ordinary h (a::b::c::d::count::tags))) :
    DataAtom (.ordinary h args) := by
  cases form with
  | one family width =>
    obtain ⟨k,rfl⟩ := one args width
    rcases family with g|g
    · exact .read h k g
    · exact .transaction (.sighash h k g)
  | fixed4 family width =>
    obtain ⟨a,b,c,d,rfl⟩ := four args width
    rcases family with g|g|g
    · exact .slice h a b c d g
    · exact .joinBits h a b c d g
    · exact .digits h a b c d g
  | sum g width =>
    obtain ⟨a,b,c,rfl⟩ := three args width
    exact .sum h a b c g
  | path g width =>
    obtain ⟨a,b,c,d,e,rfl⟩ := five args width
    exact path a b c d e g
  | equal g _ rhs eq => subst args;exact .equal h rhs g
  | vector base count family at_ width =>
    rcases family with ⟨g,rfl⟩|⟨g,rfl⟩|⟨g,rfl⟩
    · rcases args with _|⟨a,_|⟨b,tail⟩⟩ <;> simp at at_
      subst b;exact vector _ _ _ g (by simp only [List.length_cons] at width;omega)
    · rcases args with _|⟨b,tail⟩ <;> simp at at_
      subst b;exact .join _ _ _ g (by simp only [List.length_cons] at width;omega)
    · rcases args with _|⟨a,_|⟨b,_|⟨c,_|⟨d,_|⟨e,tail⟩⟩⟩⟩⟩ <;> simp at at_
      subst e;exact chain _ _ _ _ _ _ g (by simp only [List.length_cons] at width;omega)

end RegScript.NanoBase.RawSpend
