import WalkDescriptorParser

/-! Match a single linked descriptor to the release parser, with the
  first-width check moved ahead of extension reads. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

open Native.Scan CSource.ReleaseScan

variable {domain : Nat → Prop} {v r w t u : Registers} {s : Cpu} {m a z : RAM}
  {text bytes : List Nat} {origin len site fuel dest pc reader slot i j n value size : Nat}
  {xs ys tail : ReleaseDirectory.Wire} {b : Compute.Byte}
  {result : Option (Nat × ReleaseDirectory.Wire)} {word byte addr : Nat}
  {program : List UInt8} {dir : ReleaseControl.Directory}
  {field : ReleaseDirectory.Descriptor} {fields : List ReleaseDirectory.Descriptor}
variable {first : Bool} {part : FieldPart}
variable {lo hi : Compute.Byte}
variable {answer : Option (ReleaseDirectory.Descriptor × ReleaseDirectory.Wire)}

open NanoBase.DirectorySpans

theorem DescriptorCode.fromWord (code : DescriptorCode text site)
    (bounds : FieldBounds domain v origin len) (p : Position v w first i)
    (input : FieldReader v m origin len xs)
    (hit : Link.AtPC text domain s fuel (FieldPart.header.resume site first) w m)
    (loaded : readLE m 4 (v 2+10560) = n) :
    Decoded text domain s v w m site first i origin len
      (if first = true ∧ n/16 = 0 then none else NanoBase.DirectorySpans.extension n xs) := by
  obtain ⟨_, t, step, same⟩ := code.tag.run code.image bounds p hit loaded
  unfold tagRAM tagDest at step
  by_cases alias : first = true ∧ n/16 = 0
  · rw [if_pos alias, if_pos alias] at step
    rw [if_pos alias]
    exact Decoded.reject step same (fun _ _ _ => rfl)
  rw [if_neg alias, if_neg alias] at step
  rw [if_neg alias, tagExtension]
  have small : n < 2^32 := loaded ▸ read_fits m 4 _
  have stored := writeTag.cells (v := v) (i := i) (m := m) small
  have change : WithinRow v i (writeTag v m i n) m := writeTag.outside
  have next := change.keepReader p.small bounds input
  unfold tagPC at step
  split at step
  · rename_i short
    rw [if_pos short]
    exact Decoded.done step same change.descriptor stored next
  · rename_i escape
    rw [if_neg escape]
    exact (code.extended bounds (p.after same) next stored step).prior same change.descriptor

theorem DescriptorCode.decode (code : DescriptorCode text site)
    (bounds : FieldBounds domain v origin len) (p : Position v w first i)
    (input : FieldReader v m origin len xs)
    (hit : Link.AtPC text domain s fuel (FieldPart.header.entry site first) w m) :
    Decoded text domain s v w m site first i origin len (checkedDescriptor first xs) := by
  obtain ⟨_, _, calls, uleb, octet⟩ := code.calls
  obtain ⟨_, _, _, step, same, result⟩ := calls.read code.image uleb octet bounds p.sp input hit
  have change := result.temps.descriptor (i := i)
  change Link.AtPC _ _ _ _ (if (RegScript.Header.readU32 xs).isSome then _ else _) _ _ at step
  cases parsed : RegScript.Header.readU32 xs with
  | none =>
    rw [checkedDescriptor, descriptor_eq, parsed]
    rw [parsed] at step
    exact Decoded.reject step same change
  | some pair =>
    obtain ⟨n, rest⟩ := pair
    rw [checkedWord parsed]
    rw [parsed] at step
    obtain ⟨next, loaded⟩ := result.success n rest parsed
    exact (code.fromWord bounds (p.after same) next step loaded).prior same change

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
