import RegScript.Nano.Program.FixedOpcodes
import RegScript.Nano.Program.DataProgram

namespace RegScript.NanoBase.RawSpend
open ScannedOperands ReleaseControl Wire.CPolicyFrame

private theorem oneByte (xs : Bytes) (width : xs.length=1) : ∃ b,xs=[b] := by
  cases xs with
  | nil => simp at width
  | cons b tail => have := List.length_eq_zero_iff.mp (show tail.length=0 by simp_all);subst tail;exact ⟨_,rfl⟩

private theorem threeBytes (xs : Bytes) (width : xs.length=3) : ∃ a b c,xs=[a,b,c] := by
  cases xs with
  | nil => simp at width
  | cons a xs =>
    cases xs with
    | nil => simp at width
    | cons b xs =>
      obtain ⟨c,rfl⟩ := oneByte xs (by simp_all)
      exact ⟨a,b,c,rfl⟩

theorem policyMembership (h k : UInt8) (args : Bytes) (group : h.toNat/16=11) (form : Policy k args)
    (live : policyMarker k.toNat=false) : DataAtom (.ordinary h (k::args)) := by
  cases form with
  | slice form fields selected size decoded =>
    exact .slice h (k::args) (.extended k args form fields group selected size decoded)
  | product ordinary selected size => exact .product h k args group ordinary selected size
  | fixed ordinary plain shape width =>
    cases fixedOpcode k live ordinary plain shape with
    | value op code => subst k;exact .value op h args group
    | arithmetic valid => exact .numeric h k args group valid
    | argument eq =>
      subst k;have empty := List.length_eq_zero_iff.mp (show args.length=0 from width)
      subst args
      exact .argument h group
    | schnorr eq =>
      subst k
      obtain ⟨a,b,c,rfl⟩ := threeBytes args width
      exact .schnorr h a b c group
  | boundary lo hi width =>
    by_cases input : k.toNat≤43
    · have empty := List.length_eq_zero_iff.mp (width.trans (if_pos input))
      subst args
      have eq : k=42 ∨ k=43 := by
        by_cases n : k.toNat=42
        · exact .inl (UInt8.toNat_inj.mp n)
        · exact .inr (UInt8.toNat_inj.mp (show k.toNat=43 by omega))
      rcases eq with rfl|rfl
      · exact .readNumber h false group
      · exact .readNumber h true group
    · exact .encoding h k args group (by omega) hi (width.trans (if_neg input))
  | namedCurve eq _ _ | curve eq _ _ _ _ _ => subst k;contradiction

theorem curveMembership (args : Bytes) (form : Policy 35 args) :
    DataAtom (.ordinary 85 args) := by
  cases form with
  | namedCurve _ id bytes => subst args;exact .namedCurve id
  | curve _ w fields pos size bytes =>
    subst args
    by_cases fit : w.toNat≤66
    · exact .explicitCurve w fields pos fit size
    · exact .wideCurve w fields (by omega)
  | slice form fields selected _ _ => cases selected
  | product _ selected _ => contradiction
  | fixed _ _ shape _ => exact (show ¬(format 35).toNat<4 by decide) shape |>.elim
  | boundary lo _ _ => exact (show ¬42≤(35:UInt8).toNat by decide) lo |>.elim

/-- Dispatch the effect selected by the header with exactly the
operands retained by the scanner. -/
theorem effectMembership (h k : UInt8) (args : Bytes) (kind : ReleaseEffectFields.kind h=some k)
    (shape : (k≠35 ∧ args.length=1) ∨ (k=35 ∧ Policy k args)) :
    DataAtom (.ordinary h args) := by
  rcases shape with ⟨plain,size⟩ | ⟨rfl,curve⟩
  · obtain ⟨sel,rfl⟩ := oneByte args size
    unfold ReleaseEffectFields.kind at kind
    split at kind <;> cases kind
    · exact .verify sel
    · contradiction
    · exact .transaction (.lock sel .height)
    · exact .transaction (.lock sel .blocks)
    · exact .transaction (.lock sel .time)
    · exact .transaction (.lock sel .intervals)
    · exact .reserved _ sel (.inl rfl)
    · exact .reserved _ sel (.inr rfl)
  · unfold ReleaseEffectFields.kind at kind
    split at kind <;> cases kind
    exact curveMembership args curve

end RegScript.NanoBase.RawSpend
