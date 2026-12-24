import WalkDescriptorExplicit
import WalkDescriptorExtension

/-! Decode an escaped tag through the arity reload, count split and
  either return mask path, retaining the original body width. -/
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

def maskResult (field : ReleaseDirectory.Descriptor) (count : Nat) (xs : ReleaseDirectory.Wire) :=
  if count ≠ 15 then some ({ field with returns := 2^count-1 }, xs)
  else explicitMask field xs

def extendedField (field : ReleaseDirectory.Descriptor) :
    ReleaseDirectory.Wire → Option (ReleaseDirectory.Descriptor × ReleaseDirectory.Wire)
  | [] => none
  | b::xs => if b.val < 15 then none
    else maskResult { field with arity := b.val%16 } (b.val/16) xs

theorem DescriptorCode.readMask (code : DescriptorCode text site)
    (bounds : FieldBounds domain v origin len) (p : Position v w first i)
    (input : FieldReader v m origin len xs)
    (stored : DescriptorCells v m i field)
    (hit : Link.AtPC text domain s fuel
      (if n ≠ 15 then prefixPC site first else FieldPart.low.entry site first) w m)
    (count : w (extReg first) = n) (small : n ≤ 15) :
    Decoded text domain s v w m site first i origin len (maskResult field n xs) := by
  unfold maskResult
  split at hit
  · rename_i short
    rw [if_pos short]
    obtain ⟨_, _, ready, same, mask, fits⟩ :=
      code.extension.prefix code.image p hit count (by omega)
    exact (code.finishMask bounds (p.after same) input stored ready mask fits).prior
      same (fun _ _ _ => rfl)
  · rename_i explicit
    rw [if_neg explicit]
    exact code.explicit bounds p input stored hit

theorem DescriptorCode.extendByte (code : DescriptorCode text site)
    (bounds : FieldBounds domain v origin len) (p : Position v w first i)
    (input : FieldReader v m origin len xs)
    (stored : DescriptorCells v m i field)
    (hit : Link.AtPC text domain s fuel (FieldPart.extension.resume site first) w m)
    (loaded : readLE m 1 (v 2+18392) = b.val) :
    Decoded text domain s v w m site first i origin len (extendedField field (b::xs)) := by
  obtain ⟨_, _, step, saved, value, limit⟩ :=
    code.extension.loadArity code.image bounds p hit loaded
  rw [extendedField]
  split at step
  · rename_i bad
    rw [if_pos bad]
    exact Decoded.reject step saved (fun _ _ _ => rfl)
  · rename_i ok
    rw [if_neg ok]
    obtain ⟨_, next, same, count⟩ :=
      code.extension.decodeArity code.image bounds (p.after saved) step value limit
    obtain ⟨cells, change⟩ := setArity stored b.val
    have regs := composeSaved saved same
    exact (code.readMask bounds (p.after regs) (change.keepReader p.small bounds input)
      cells next count (by omega)).prior regs change.descriptor

theorem DescriptorCode.extended (code : DescriptorCode text site)
    (bounds : FieldBounds domain v origin len) (p : Position v w first i)
    (input : FieldReader v m origin len xs)
    (stored : DescriptorCells v m i field)
    (hit : Link.AtPC text domain s fuel (FieldPart.extension.entry site first) w m) :
    Decoded text domain s v w m site first i origin len (extendedField field xs) := by
  obtain ⟨_, _, calls, uleb, octet⟩ := code.calls
  obtain ⟨_, _, _, step, same, result⟩ := calls.read code.image uleb octet bounds p.sp input hit
  have temps := result.temps
  cases xs with
  | nil => exact Decoded.reject step same temps.descriptor
  | cons b xs =>
    obtain ⟨next, loaded⟩ := result.success b.val xs rfl
    exact (code.extendByte bounds (p.after same) next (temps.cells p.small stored)
      (b := b) step loaded).prior same temps.descriptor

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
