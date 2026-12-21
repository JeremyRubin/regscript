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
    (allowed : k≠12 ∧ k≠13 ∧ k≠15) : DataAtom (.ordinary h (k::args)) := by
  cases form with
  | fixed shape width =>
    cases fixedOpcode k shape allowed.1 allowed.2.1 allowed.2.2 with
    | value op code => subst k;exact .value op h args group
    | arithmetic valid => exact .numeric h k args group valid
    | argument eq =>
      subst k;have empty := List.length_eq_zero_iff.mp (show args.length=0 from width)
      exact .literal h false args group (fun _ => empty)
    | hash eq =>
      subst k;obtain ⟨a,rfl⟩ := oneByte args width;exact .hash256 h a group
    | timelock mode eq =>
      subst k
      have len : args.length=1 := width.trans (by cases mode <;> rfl)
      obtain ⟨a,rfl⟩ := oneByte args len
      exact .transaction (.lock h a mode group)
    | depth eq => subst k;exact .depth h args group
    | pick take eq => subst k;exact .pick h take args group
    | toAlt eq => subst k;exact .toAlt h args group
    | fromAlt eq => subst k;exact .fromAlt h args group
    | reserved high eq =>
      subst k
      have len : args.length=1 := width.trans (by cases high <;> rfl)
      obtain ⟨a,rfl⟩ := oneByte args len
      exact .reserved h a high group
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
  | literal eq _ _ _ _ _ _ _ _ =>
    subst k;exact .literal h true args group (by intro impossible;contradiction)
  | namedCurve eq id bytes =>
    subst k;subst args;exact .namedCurve h id group
  | curve eq w fields pos size bytes =>
    subst k;subst args
    by_cases fit : w.toNat≤66
    · exact .explicitCurve h w fields group pos fit size
    · exact .wideCurve h w fields group (by omega)
  | site eq value bytes =>
    subst k
    rcases bytes with ⟨rfl,operand⟩|rfl
    · by_cases here_ : value=255
      · subst value;exact .transaction (.here h group)
      · have a : value.toNat≠254 := fun e => operand (UInt8.toNat_inj.mp e)
        have b : value.toNat≠255 := fun e => here_ (UInt8.toNat_inj.mp e)
        exact .transaction (.selectSite h value group (by have := value.toNat_lt;omega))
    · exact .transaction (.save h value group)

end RegScript.NanoBase.RawSpend
