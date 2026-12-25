import WalkDescriptorMask

/-! One descriptor ends at the row increment or the common failure site.
  Keep the parser suffix, all three stored fields and the write bound. -/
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

structure DescriptorCode (text : List Nat) (site : Nat) : Prop where
  image : Link.Image text
  calls : ∃ word byte, FieldCalls (loadLinked text 0) site word byte ∧
    Link.Leaf text word ulebBytes ∧ Link.Leaf text byte rsByteBytes
  tag : TagCode (loadLinked text 0) site
  extension : ExtensionCode (loadLinked text 0) site
  mask : MaskCode (loadLinked text 0) site

def Decoded (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v w : Registers) (m : RAM)
    (site : Nat) (first : Bool) (i origin len : Nat)
    (answer : Option (ReleaseDirectory.Descriptor × ReleaseDirectory.Wire)) : Prop :=
  ∃ steps t a, Link.AtPC text domain s steps
      (if answer.isSome then descriptorDone site first else site+135) t a ∧
    Restores w t ∧ DescriptorWrites v i a m ∧
    ∀ field rest, answer = some (field,rest) →
      DescriptorCells v a i field ∧ FieldReader v a origin len rest

theorem Decoded.prior (done : Decoded text domain s v t a site first i origin len answer)
    (same : Restores w t) (change : DescriptorWrites v i a m) :
    Decoded text domain s v w m site first i origin len answer := by
  obtain ⟨_, _, _, hit, regs, writes, success⟩ := done
  exact ⟨_, _, _, hit, composeSaved same regs, writes.chain change, success⟩

theorem Decoded.reject (hit : Link.AtPC text domain s fuel (site+135) t a)
    (same : Restores w t) (change : DescriptorWrites v i a m) :
    Decoded text domain s v w m site first i origin len none :=
  ⟨_, _, _, hit, same, change, by intro _ _ bad; cases bad⟩

theorem Decoded.done (hit : Link.AtPC text domain s fuel (descriptorDone site first) t a)
    (same : Restores w t) (change : DescriptorWrites v i a m)
    (stored : DescriptorCells v a i field) (input : FieldReader v a origin len xs) :
    Decoded text domain s v w m site first i origin len (some (field,xs)) :=
  ⟨_, _, _, hit, same, change, by intro _ _ ok; cases ok; exact ⟨stored, input⟩⟩

theorem DescriptorCode.finishMask (code : DescriptorCode text site)
    (bounds : FieldBounds domain v origin len) (p : Position v w first i)
    (input : FieldReader v m origin len xs)
    (stored : DescriptorCells v m i field)
    (hit : Link.AtPC text domain s fuel (maskPC site first) w m)
    (mask : w 10 = n) (small : n < 32768) :
    Decoded text domain s v w m site first i origin len (some ({ field with returns := n }, xs)) := by
  have done := code.extension.storeMask code.image bounds p hit mask small
  obtain ⟨cells, change⟩ := setMask stored small
  exact Decoded.done done (Restores.refl w) change.descriptor cells
    (change.keepReader p.small bounds input)

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
