import RegScript.ReleaseScan
import RegScript.FrameGeometry

namespace RegScript.ReleaseControl

/-- An ordinary or special instruction advances over a single contiguous
prefix; conditional and repeat bodies delimit their physical spans. -/
def Frame.physical (tail : Bytes) : Frame → Wire.Frame
  | .ordinary f => f
  | .special _ rest => .op (tail.take (tail.length-rest.length)) rest

private theorem partition_suffix {input rest : Bytes} (hs : rest <:+ input) :
    input = input.take (input.length-rest.length) ++ rest := by
  obtain ⟨pre, rfl⟩ := hs
  simp

private def BankSuffix (wire : Bytes) : Frame → Prop
  | .ordinary _ => False
  | .special _ rest => rest <:+ wire

private theorem bank_suffix {bindings : Bytes} (dst kind : Nat) (wire : Bytes) (f : Frame)
    (ok : bankFrame bindings dst kind wire = some f) :
    BankSuffix wire f := by
  have parsed (id : Nat) (bs : Bytes) (hs : bs <:+ wire) (h : bankBody bindings dst kind id bs ReleaseBatch.u32 = some f) :
      BankSuffix wire f := by
    by_cases read : kind / 16 = 4 || (kind = 0xa0 || kind = 166)
    · cases bs with
      | nil => simp [bankBody, read] at h
      | cons age tail =>
        have tailSuffix := (List.suffix_cons age tail).trans hs
        by_cases packed : 240 ≤ age.toNat ∧ age.toNat ≤ 247
        · cases tail with
          | nil => simp [bankBody,read,packed] at h
          | cons upper rest =>
            simp [bankBody,read,packed] at h
            subst f
            exact (List.suffix_cons upper rest).trans tailSuffix
        by_cases cursor : age = 0xf8
        · cases r1 : ReleaseBatch.u32 tail with
          | none => simp [bankBody,read,cursor,r1] at h
          | some pair =>
            obtain ⟨selector,mid⟩ := pair
            cases r2 : ReleaseBatch.u32 mid with
            | none => simp [bankBody,read,cursor,r1,r2] at h
            | some pair =>
              obtain ⟨arg,rest⟩ := pair
              simp [bankBody,read,cursor,r1,r2,Option.bind_eq_some_iff] at h
              obtain ⟨_,rfl⟩ := h
              exact (ReleaseBatch.u32_suffix r2).trans ((ReleaseBatch.u32_suffix r1).trans tailSuffix)
        by_cases big : age = 0xff
        · cases u : ReleaseBatch.u32 tail with
          | none => simp [bankBody, read, big, u] at h
          | some pair =>
            obtain ⟨n, rest⟩ := pair
            simp [bankBody, read, big, u] at h
            subst f
            exact (ReleaseBatch.u32_suffix u).trans tailSuffix
        · simp [bankBody, read, packed, cursor, big] at h
          subst f
          exact tailSuffix
    · simp [bankBody, read] at h
      subst f
      exact hs
  by_cases reg : dst < 15
  · by_cases ext : kind ≥ 0xa0
    · cases wire with
      | nil => simp [bankFrame, reg, ext, guard] at ok
      | cons id bs =>
        exact parsed id.toNat bs (List.suffix_cons id bs) (by cases bs <;> simpa [bankFrame, reg, ext, guard] using ok)
    · exact parsed (kind%16) wire (List.suffix_refl _) (by cases wire <;> simpa [bankFrame, reg, ext, guard] using ok)
  · simp [bankFrame, reg, guard, failure] at ok

theorem bankFrame_ne_ordinary {bindings : Bytes} (dst kind : Nat) (wire : Bytes) (f : Wire.Frame) :
    bankFrame bindings dst kind wire ≠ some (.ordinary f) := fun h => bank_suffix dst kind wire _ h

private theorem fixed_parts (n : Nat) (tail : Bytes) (f : Wire.Frame)
    (ok : Wire.fixed n tail = some f) : f.partitions tail := by
  rw [Wire.CPolicyFrame.fixed_prefix] at ok
  split at ok <;> cases ok
  exact (List.take_append_drop n tail).symm

theorem direct_shape {d : Directory} {definition : Option Nat} {restore : Bool}
    {tail : Bytes} {f : Frame} (got : directFrame d definition restore tail = some f) :
    f = .ordinary .success ∨ ∃ dir rest, f = .special (.call dir) rest ∧
      dir.target.id < d.routines.length ∧ dir.banks = d.cursorBanks ∧
      callMarker d definition dir.target.id = false ∧
      ReleaseBatch.record (arities d) d.cursorBanks.length tail = some (dir.target,rest) := by
  simp only [directFrame,bind,Option.bind_eq_some_iff,Prod.exists] at got
  obtain ⟨_,_,call,rest,read,_,valid,h⟩ := got
  split at h
  · left; cases h; rfl
  · obtain ⟨mask,_,result⟩ := Option.bind_eq_some_iff.mp h
    cases result
    right
    refine ⟨_,_,rfl,?_,rfl,?_,read⟩
    case refine_2 => simp_all only [Bool.not_eq_true]
    unfold guard at valid
    split at valid
    · assumption
    · contradiction

theorem batch_shape {d : Directory} {definition : Option Nat}
    {tail : Bytes} {f : Frame} (got : batchFrame d definition tail = some f) :
    f = .ordinary .success ∨ ∃ b rest, f = .special (.batch b) rest ∧
      ReleaseBatch.read (arities d) d.cursorBanks (callMarker d definition) tail =
        some (.parsed b rest) := by
  obtain ⟨result,read,hit⟩ := Option.bind_eq_some_iff.mp got
  cases result with
  | marker => cases hit; exact .inl rfl
  | parsed batch rest => cases hit; exact .inr ⟨_,_,rfl,read⟩

theorem frame_parts (d : Directory) (definition : Option Nat) (loops : Nat) (h : UInt8) (tail : Bytes)
    (f : Frame) (ok : frame d definition loops h tail = some f) : (f.physical tail).partitions tail := by
  unfold frame at ok
  by_cases call : h = 0x5c ∨ h = 0x5e <;> simp only [call, if_true, if_false] at ok
  · rcases direct_shape ok with rfl | ⟨dir,rest,rfl,_,_,_,got⟩
    · trivial
    · exact partition_suffix (ReleaseBatch.record_suffix got)
  by_cases batch : h = 0x5d <;> simp only [batch, if_true, if_false] at ok
  · rcases batch_shape ok with rfl | ⟨b,rest,rfl,got⟩
    · trivial
    · exact partition_suffix (ReleaseBatch.read_suffix got)
  by_cases conditional : h = 0x53 <;> simp only [conditional, if_true, if_false] at ok
  · cases tail with
    | nil => cases ok
    | cons cond lengths =>
      simp [branch,Option.bind_eq_some_iff] at ok
      obtain ⟨_,⟨t,afterT,ht,fLen,bodies,hf,yes,afterYes,hy,no,rest,hn,rfl⟩,rfl⟩ := ok
      obtain ⟨tp,tw,rfl⟩ := Wire.compact_prefix _ _ _ ht
      obtain ⟨fp,fw,rfl⟩ := Wire.compact_prefix _ _ _ hf
      refine ⟨cond :: tp ++ fp, ?_, ?_⟩
      · simp; omega
      · simp [Wire.span] at hy hn
        obtain ⟨_,rfl,rfl⟩ := hy
        obtain ⟨_,rfl,rfl⟩ := hn
        simp [-List.drop_drop]
  by_cases hash : h.toNat / 16 = 1 <;> simp only [hash,if_true,if_false] at ok
  · simp only [ReleaseHashFields.frame,bind,Option.bind_assoc] at ok
    obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,fixed,eq⟩ := Option.bind_eq_some_iff.mp hit
    cases eq
    exact fixed_parts _ _ _ fixed
  by_cases constant : h.toNat / 16 = 2 <;> simp only [constant,if_true,if_false] at ok
  · simp [Option.bind_eq_some_iff] at ok
    obtain ⟨g,read,rfl⟩ := ok
    exact ReleaseConstantFields.partitions read
  by_cases digits : h.toNat / 16 = 9 <;> simp only [digits,if_true,if_false] at ok
  · simp [Option.bind_eq_some_iff] at ok
    obtain ⟨g,read,rfl⟩ := ok
    rw [Wire.CPolicyFrame.fixed_prefix] at read
    split at read <;> cases read
    exact (List.take_append_drop ..).symm
  by_cases reduction : h.toNat / 16 = 10 <;> simp only [reduction,if_true,if_false] at ok
  · simp [Option.bind_eq_some_iff] at ok
    obtain ⟨g,read,rfl⟩ := ok
    exact ReleaseReductionFields.partitions read
  by_cases equal : h.toNat / 16 = 12 <;> simp only [equal,if_true,if_false] at ok
  · simp [Option.bind_eq_some_iff] at ok
    obtain ⟨g,read,rfl⟩ := ok
    exact ReleaseEqualFields.partitions read
  by_cases slice : h.toNat / 16 = 3 <;> simp only [slice,if_true,if_false] at ok
  · simp [Option.bind_eq_some_iff] at ok
    obtain ⟨g,read,rfl⟩ := ok
    obtain ⟨_,_,_,rfl,eq,_⟩ := ReleaseSliceFields.operands read
    exact eq
  split at ok
  · obtain ⟨g,read,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    unfold ReleaseEffectFields.control at read
    split at read
    · cases read; trivial
    unfold ReleaseEffectFields.frame at read
    split at read
    · exact fixed_parts _ _ _ read
    split at read
    · split at read
      · exact fixed_parts _ _ _ read
      simp only [bind,Option.bind_eq_some_iff] at read
      obtain ⟨⟨id,rest⟩,_,hit⟩ := read
      split at hit
      · cases hit;trivial
      exact fixed_parts _ _ _ hit
    · contradiction
  by_cases family : h.toNat / 16 != 11
  · simp [family, Option.bind_eq_some_iff] at ok
    obtain ⟨g, framed, rfl⟩ := ok
    exact Wire.frame_partitions _ _ _ framed
  · have pol : h.toNat / 16 = 11 := by simpa using family
    cases tail with
    | nil => simp [family] at ok
    | cons k bs =>
      simp only [family, Bool.false_eq_true, if_false] at ok
      split at ok
      · cases ok
        trivial
      split at ok
      · have part := bank_suffix _ _ _ _ ok
        cases f with
        | ordinary => contradiction
        | special a rest => exact partition_suffix (part.trans (List.suffix_cons k bs))
      simp [Option.bind_eq_some_iff] at ok
      obtain ⟨a, ok, rfl⟩ := ok
      change a.partitions (k::bs)
      unfold policy at ok
      split at ok
      · obtain ⟨_,_,_,rfl,eq,_⟩ := ReleaseSliceFields.operands ok
        exact congrArg (k :: ·) eq
      split at ok
      · exact fixed_parts _ _ _ ok
      split at ok
      · exact fixed_parts _ _ _ ok
      · exact Wire.frame_partitions h _ _ (by simpa [Wire.frame, pol] using ok)

end RegScript.ReleaseControl
