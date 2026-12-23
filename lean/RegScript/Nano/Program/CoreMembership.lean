import RegScript.Nano.Program.DataProgram
import RegScript.Nano.Admission.ScannedAtoms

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
theorem coreMembership (h : UInt8) (args : Bytes) (form : Core h args) :
    DataAtom (.ordinary h args) := by
  cases form with
  | one family width =>
    obtain ⟨k,rfl⟩ := one args width
    rcases family with g|g
    · exact .read h k g
    · exact .transaction (.sighash h k g)
  | literal family shape =>
    cases shape with
    | constant b rest plain => exact .constant h b rest family plain
    | special id valid => exact .special h id family valid
  | slice fields family size decoded =>
    exact .slice h args (.short args fields family size decoded)
  | joinBits g width =>
    obtain ⟨a,b,c,d,rfl⟩ := four args width
    exact .joinBits h a b c d g
  | digits g width =>
    obtain ⟨a,b,c,rfl⟩ := three args width
    exact .digits h a b c g
  | reduction g width =>
    obtain ⟨a,b,c,rfl⟩ := three args width
    exact .reduction h a b c g
  | path g width =>
    obtain ⟨a,b,c,d,e,rfl⟩ := five args width
    exact .path h a b c d e g
  | equal g _ rhs eq => subst args;exact .equal h rhs g
  | hash field tail tags family shape eq => subst args; exact .vector h field tail tags family shape
  | vector base count family at_ width =>
    rcases family with ⟨g,rfl⟩|⟨g,rfl⟩
    · rcases args with _|⟨b,tail⟩ <;> simp at at_
      subst b;exact .join _ _ _ g (by simp only [List.length_cons] at width;omega)
    · rcases args with _|⟨a,_|⟨b,_|⟨c,_|⟨d,_|⟨e,tail⟩⟩⟩⟩⟩ <;> simp at at_
      subst e;exact .chain h _ _ _ _ _ _ g (by simp only [List.length_cons] at width;omega)

end RegScript.NanoBase.RawSpend
