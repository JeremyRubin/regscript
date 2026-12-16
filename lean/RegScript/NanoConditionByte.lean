import RegScript.NanoTapeBytes

namespace RegScript.NanoBase.TapeBytes
open ProgramTokens ReleaseControl

private theorem fixed (n : Nat) (wire : Bytes) (sel : UInt8) (h : Nat) (yes no rest : Bytes) :
    Wire.fixed n wire≠some (.branch sel h yes no rest) := by
  rw [Wire.CPolicyFrame.fixed_prefix]
  split <;> simp

private theorem policy (shape : Nat) (kind cond : UInt8) (args : Bytes) (width : Nat) (yes no rest : Bytes)
    (hit : Wire.CPolicyFrame.framed shape kind args=some (.branch cond width yes no rest)) : args.head?=some cond := by
  unfold Wire.CPolicyFrame.framed at hit
  split at hit <;> first | exact False.elim (fixed _ _ _ _ _ _ _ hit) | contradiction | skip
  · cases rc : VM.readCompact args <;> simp [rc,fixed] at hit
  · cases args with
    | nil => contradiction
    | cons sel sizes =>
      simp [Option.bind_eq_some_iff] at hit
      grind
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
    (hit : Wire.frame h tail=some (.branch sel width yes no rest)) : tail[1]?=some sel := by
  rw [←Wire.CHeader.fromAction_eq] at hit
  unfold Wire.CHeader.fromAction at hit
  split at hit
  · contradiction
  · cases hit
  · exact False.elim (fixed _ _ _ _ _ _ _ hit)
  · cases tail with
    | nil => contradiction
    | cons n tail =>
      cases tail with
      | nil => contradiction
      | cons len data => simp [Option.bind_eq_some_iff] at hit
  · cases tail with
    | nil => contradiction
    | cons k args => simpa [List.head?_eq_getElem?] using policy _ _ _ _ _ _ _ _ hit

private theorem release (d : Directory) (defn : Bool) (n : Nat) (h sel : UInt8) (tail : Bytes) (width : Nat) (yes no rest : Bytes)
    (read : frame d defn n h tail=some (.ordinary (.branch sel width yes no rest))) : tail[1]?=some sel := by
  unfold frame at read
  by_cases family : h.toNat/16 != 11
  · simp [family,Option.bind_eq_some_iff] at read
    exact wire _ _ _ _ _ _ _ read
  · have pol : h.toNat/16=11 := by simpa using family
    cases tail with
    | nil => simp [family] at read
    | cons k args =>
      simp only [family,Bool.false_eq_true,if_false] at read
      split at read
      · split at read <;> cases read
      split at read
      · simp [Option.bind_eq_some_iff] at read
      split at read
      · simp [Option.bind_eq_some_iff] at read
      split at read
      · exact False.elim (ReleaseControl.bankFrame_ne_ordinary _ _ _ _ read)
      split at read <;> first | contradiction | skip
      simp [Option.bind_eq_some_iff] at read
      unfold ReleaseControl.policy at read
      split at read
      · exact False.elim (fixed _ _ _ _ _ _ _ read)
      · exact wire h sel (k::args) _ _ _ _ (by simpa [Wire.frame,pol] using read)

/-- Every scanned IF obtains its conditional source selector from
exactly the third physical program byte in its own interval. -/
theorem conditionByte (d : Directory) (mode : Bool) (bytes : Bytes) (pc len depth : Nat) (c : UInt8) (h y z : Nat)
    (hit : source d mode bytes pc len depth=.branch c h y z) : bytes[pc+2]?=some c := by
  have local_ : ((bytes.drop pc).take len)[2]?=some c := by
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
