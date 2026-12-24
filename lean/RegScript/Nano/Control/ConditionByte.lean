import RegScript.Nano.Control.TapeBytes

namespace RegScript.NanoBase.TapeBytes
open ProgramTokens ReleaseControl

private theorem fixed (n : Nat) (wire : Bytes) (sel : UInt8) (h : Nat) (yes no rest : Bytes) :
    Wire.fixed n wire≠some (.branch sel h yes no rest) := by
  rw [Wire.CPolicyFrame.fixed_prefix]
  split <;> simp

private theorem policy (shape : Nat) (kind cond : UInt8) (args : Bytes) (width : Nat) (yes no rest : Bytes)
    (hit : Wire.CPolicyFrame.framed shape kind args=some (.branch cond width yes no rest)) : shape = 5 := by
  unfold Wire.CPolicyFrame.framed at hit
  split at hit <;> first | exact False.elim (fixed _ _ _ _ _ _ _ hit) | contradiction | skip
  · cases rc : VM.readCompact args <;> simp [rc,fixed] at hit
  · rfl
  · cases args with
    | nil => contradiction
    | cons width args =>
      dsimp only at hit
      split at hit
      · exact False.elim (fixed _ _ _ _ _ _ _ hit)
      · cases rc : VM.readCompact args with
        | none => simp [rc] at hit
        | some pair =>
          obtain ⟨id,tail⟩ := pair
          simp only [bind,rc,Option.bind_some] at hit
          split at hit
          · cases hit
          · exact False.elim (fixed _ _ _ _ _ _ _ hit)

  · cases hit

private theorem wire (h sel : UInt8) (tail : Bytes) (width : Nat) (yes no rest : Bytes)
    (family : h.toNat/16 ≠ 11)
    (hit : Wire.frame h tail=some (.branch sel width yes no rest)) : False := by
  have vector (n : Nat) : Wire.vector n tail ≠ some (.branch sel width yes no rest) := by
    unfold Wire.vector
    split <;> first | exact fixed _ _ _ _ _ _ _ | simp
  unfold Wire.frame at hit
  dsimp only at hit
  split at hit <;> first | contradiction | exact fixed _ _ _ _ _ _ _ hit | exact vector _ hit | (solve | cases hit) | skip
  · split at hit
    · cases hit
    rcases tail with _ | ⟨_,_ | ⟨_,_⟩⟩ <;> simp [Option.bind_eq_some_iff] at hit
  · split at hit
    · cases hit
    cases tail with
    | nil => cases hit
    | cons rhs tail =>
      dsimp only at hit
      split at hit
      · exact fixed _ _ _ _ _ _ _ hit
      cases tail with
      | nil => cases hit
      | cons => exact fixed _ _ _ _ _ _ _ hit

private theorem release (d : Directory) (defn : Option Nat) (n : Nat) (h sel : UInt8) (tail : Bytes) (width : Nat) (yes no rest : Bytes)
    (read : frame d defn n h tail=some (.ordinary (.branch sel width yes no rest))) : tail[0]?=some sel := by
  unfold frame at read
  by_cases call : h = 92 ∨ h = 94 <;> simp only [call,if_true,if_false] at read
  · rcases direct_shape read with bad | ⟨_,_,bad,_⟩ <;> cases bad
  by_cases batch : h = 93 <;> simp only [batch,if_true,if_false] at read
  · rcases batch_shape read with bad | ⟨_,_,bad,_⟩ <;> cases bad
  by_cases cond : h = 83 <;> simp only [cond,if_true,if_false] at read
  · cases tail with
    | nil => cases read
    | cons =>
      simp [branch,Option.bind_eq_some_iff] at read
      grind
  by_cases hash : h.toNat/16 = 1 <;> simp only [hash,if_true,if_false] at read
  · simp [ReleaseHashFields.frame,Wire.fixed,Option.bind_eq_some_iff] at read
  by_cases constant : h.toNat/16 = 2 <;> simp only [constant,if_true,if_false] at read
  · simp [Option.bind_eq_some_iff] at read
    rcases ReleaseConstantFields.scanned read with bad | ⟨_,_,bad,_⟩ <;> contradiction
  by_cases digits : h.toNat/16 = 9 <;> simp only [digits,if_true,if_false] at read
  · simp [Wire.fixed,Option.bind_eq_some_iff] at read
  by_cases reduction : h.toNat/16 = 10 <;> simp only [reduction,if_true,if_false] at read
  · simp [Option.bind_eq_some_iff] at read
    rcases ReleaseReductionFields.scanned read with bad | ⟨_,_,bad,_⟩ <;> contradiction
  by_cases equal : h.toNat/16 = 12 <;> simp only [equal,if_true,if_false] at read
  · simp [Option.bind_eq_some_iff] at read
    rcases ReleaseEqualFields.scanned read with bad | ⟨_,_,bad,_⟩ <;> contradiction
  by_cases slice : h.toNat / 16 = 3 <;> simp only [slice,if_true,if_false] at read
  · simp [ReleaseSliceFields.frame,Option.bind_eq_some_iff] at read
  split at read
  · simp [Option.bind_eq_some_iff] at read
    unfold ReleaseEffectFields.control at read
    split at read
    · cases read
    unfold ReleaseEffectFields.frame at read
    split at read
    · exact (fixed _ _ _ _ _ _ _ read).elim
    split at read
    · split at read
      · exact (fixed _ _ _ _ _ _ _ read).elim
      simp only [bind,Option.bind_eq_some_iff] at read
      obtain ⟨⟨id,after⟩,_,hit⟩ := read
      split at hit
      · cases hit
      exact (fixed _ _ _ _ _ _ _ hit).elim
    · contradiction
  by_cases family : h.toNat/16 != 11
  · simp [family,Option.bind_eq_some_iff] at read
    exact False.elim (wire _ _ _ _ _ _ _ (by simpa using family) read)
  cases tail with
  | nil => simp [family] at read
  | cons k args =>
    simp only [family,Bool.false_eq_true,if_false] at read
    split at read
    · cases read
    · rename_i live
      split at read
      · exact False.elim (ReleaseControl.bankFrame_ne_ordinary _ _ _ _ read)
      simp [Option.bind_eq_some_iff] at read
      unfold ReleaseControl.policy at read
      split at read
      · simp [ReleaseSliceFields.frame,Option.bind_eq_some_iff] at read
      split at read
      · exact False.elim (fixed _ _ _ _ _ _ _ read)
      split at read
      · exact False.elim (fixed _ _ _ _ _ _ _ read)
      rw [Wire.CPolicyFrame.frame_eq] at read
      split at read
      · cases read
      have fmt := policy _ _ _ _ _ _ _ _ read
      have table : ∀ i : Fin 256, (Wire.CPolicyFrame.format i.val.toUInt8).toNat=5 →
          ReleaseControl.policyMarker i.val = true := by decide +kernel
      exact False.elim (live (by simpa using table k.toFin (by simpa using fmt)))

/-- Every scanned IF obtains its conditional source selector from
exactly the second physical program byte in its own interval. -/
theorem conditionByte (d : Directory) (mode : Option Nat) (bytes : Bytes) (pc len depth : Nat) (c : UInt8) (h y z : Nat)
    (hit : source d mode bytes pc len depth=.branch c h y z) : bytes[pc+1]?=some c := by
  have local_ : ((bytes.drop pc).take len)[1]?=some c := by
    cases part : (bytes.drop pc).take len with
    | nil => simp [source,part] at hit
    | cons hdr tail =>
      simp only [source,part] at hit
      cases read : CompiledScan.read d mode depth hdr tail with
      | none => simp [read,token] at hit
      | some f =>
        cases f with
        | special => simp [read,token] at hit
        | ordinary data =>
          cases data <;> simp [read,token] at hit
          obtain ⟨rfl,_,_,_⟩ := hit
          rw [CompiledScan.read_eq,Scanner.frame_eq] at read
          exact release _ _ _ _ _ _ _ _ _ _ read
  rw [List.getElem?_take] at local_
  split at local_
  · simpa only [List.getElem?_drop] using local_
  · contradiction

end RegScript.NanoBase.TapeBytes
