import RegScript.RepeatFrameBounds
import RegScript.ReleasePartitions

namespace RegScript.ReleaseControl

theorem loop_operands (d : Directory) (defn : Option Nat) (n : Nat) (h count : UInt8) (tail body rest : Bytes)
    (read : frame d defn n h tail = some (.ordinary (.loop count body rest))) : tail.head?=some count ∧ body.length < 256 := by
  unfold frame at read
  by_cases call : h = 0x5c ∨ h = 0x5e <;> simp only [call, if_true, if_false] at read
  · rcases direct_shape read with bad | ⟨_,_,bad,_⟩ <;> cases bad
  by_cases batch : h = 0x5d <;> simp only [batch, if_true, if_false] at read
  · rcases batch_shape read with bad | ⟨_,_,bad,_⟩ <;> cases bad
  by_cases cond : h = 0x53 <;> simp only [cond,if_true,if_false] at read
  · cases tail <;> simp [branch,Option.bind_eq_some_iff] at read
  by_cases hash : h.toNat / 16 = 1 <;> simp only [hash,if_true,if_false] at read
  · simp [ReleaseHashFields.frame,Wire.fixed,Option.bind_eq_some_iff] at read
  by_cases constant : h.toNat / 16 = 2 <;> simp only [constant,if_true,if_false] at read
  · simp [Option.bind_eq_some_iff] at read
    rcases ReleaseConstantFields.scanned read with bad | ⟨_,_,bad,_⟩ <;> cases bad
  by_cases digits : h.toNat / 16 = 9 <;> simp only [digits,if_true,if_false] at read
  · simp [Wire.fixed,Option.bind_eq_some_iff] at read
  by_cases reduction : h.toNat / 16 = 10 <;> simp only [reduction,if_true,if_false] at read
  · simp [Option.bind_eq_some_iff] at read
    rcases ReleaseReductionFields.scanned read with bad | ⟨_,_,bad,_⟩ <;> cases bad
  by_cases equal : h.toNat / 16 = 12 <;> simp only [equal,if_true,if_false] at read
  · simp [Option.bind_eq_some_iff] at read
    rcases ReleaseEqualFields.scanned read with bad | ⟨_,_,bad,_⟩ <;> cases bad
  by_cases slice : h.toNat / 16 = 3 <;> simp only [slice,if_true,if_false] at read
  · simp [ReleaseSliceFields.frame,Option.bind_eq_some_iff] at read
  split at read
  · simp [Option.bind_eq_some_iff] at read
    unfold ReleaseEffectFields.control at read
    split at read
    · cases read
    unfold ReleaseEffectFields.frame at read
    split at read
    · exact False.elim (CSource.ExecuteControl.never_fixed_loop _ _ _ _ _ read)
    split at read
    · split at read
      · exact False.elim (CSource.ExecuteControl.never_fixed_loop _ _ _ _ _ read)
      simp only [bind,Option.bind_eq_some_iff] at read
      obtain ⟨⟨id,rest⟩,_,hit⟩ := read
      split at hit
      · cases hit
      exact False.elim (CSource.ExecuteControl.never_fixed_loop _ _ _ _ _ hit)
    · contradiction
  by_cases family : h.toNat / 16 != 11
  · simp [family, Option.bind_eq_some_iff] at read
    exact CSource.ExecuteControl.loop_operands read
  · have pol : h.toNat / 16 = 11 := by simpa using family
    cases tail with
    | nil => simp [family] at read
    | cons k bs =>
      simp only [family, Bool.false_eq_true, if_false] at read
      split at read
      · cases read
      split at read
      · exact False.elim (bankFrame_ne_ordinary _ _ _ _ read)
      simp [Option.bind_eq_some_iff] at read
      unfold policy at read
      split at read
      · simp [ReleaseSliceFields.frame,Option.bind_eq_some_iff] at read
      split at read
      · exact False.elim (CSource.ExecuteControl.never_fixed_loop _ _ _ _ _ read)
      split at read
      · exact False.elim (CSource.ExecuteControl.never_fixed_loop _ _ _ _ _ read)
      · exact CSource.ExecuteControl.loop_operands (header := h) (tail := k::bs)
          (by simpa [Wire.frame, pol] using read)

theorem loop_bytes (d : Directory) (defn : Option Nat) (n : Nat) (h count : UInt8) (tail body rest : Bytes)
    (read : frame d defn n h tail = some (.ordinary (.loop count body rest))) : body.length < 256 :=
  (loop_operands d defn n h count tail body rest read).2

/-- Properties of a frame reader used by both stack walks. In a routine,
the absolute start fixes the permitted calls even when an outer caller
contributes more repeat frames. -/
class FrameGrammar (read : FrameReader) : Prop where
  parts : ∀ d defn n h tail f, read d defn n h tail = some f → (f.physical tail).partitions tail
  loop : ∀ d defn n h count tail body rest,
    read d defn n h tail = some (.ordinary (.loop count body rest)) → body.length < 256
  inherited : ∀ d start a b h tail, read d (some start) a h tail = read d (some start) b h tail

instance : FrameGrammar frame := ⟨frame_parts,loop_bytes,fun _ _ _ _ _ _ => rfl⟩

end RegScript.ReleaseControl
