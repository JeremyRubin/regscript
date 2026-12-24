import WalkDescriptorResult

/-! Read both octets before checking the mask. A short read returns
  failure, and the second read preserves the first octet in RAM. -/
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

def explicitMask (field : ReleaseDirectory.Descriptor) :
    ReleaseDirectory.Wire → Option (ReleaseDirectory.Descriptor × ReleaseDirectory.Wire)
  | lo::hi::xs =>
    let n := lo.val+256*hi.val
    if validMask n then some ({ field with returns := n }, xs) else none
  | _ => none

theorem DescriptorCode.checkedMask (code : DescriptorCode text site)
    (bounds : FieldBounds domain v origin len) (p : Position v w first i)
    (input : FieldReader v m origin len xs)
    (stored : DescriptorCells v m i field)
    (hit : Link.AtPC text domain s fuel (FieldPart.high.resume site first) w m)
    (high : readLE m 1 (v 2+8) = hi.val) (low : readLE m 1 (v 2+10088) = lo.val) :
    Decoded text domain s v w m site first i origin len (explicitMask field (lo::hi::xs)) := by
  obtain ⟨_, _, step, same, value⟩ := code.mask.validate code.image bounds p hit high low
  rw [explicitMask]
  by_cases ok : validMask (lo.val+256*hi.val)
  · rw [if_pos ok] at step ⊢
    exact (code.finishMask bounds (p.after same) input stored step (value ok) ok.1).prior
      same (fun _ _ _ => rfl)
  rw [if_neg ok] at step ⊢
  exact Decoded.reject step same (fun _ _ _ => rfl)

theorem DescriptorCode.highByte (code : DescriptorCode text site)
    (bounds : FieldBounds domain v origin len) (p : Position v w first i)
    (input : FieldReader v m origin len xs)
    (stored : DescriptorCells v m i field)
    (hit : Link.AtPC text domain s fuel (FieldPart.high.entry site first) w m)
    (low : readLE m 1 (v 2+10088) = lo.val) :
    Decoded text domain s v w m site first i origin len (explicitMask field (lo::xs)) := by
  obtain ⟨_, _, calls, uleb, octet⟩ := code.calls
  obtain ⟨_, _, _, step, same, result⟩ := calls.read code.image uleb octet bounds p.sp input hit
  have temps := result.temps
  cases xs with
  | nil => exact Decoded.reject step same temps.descriptor
  | cons hi xs =>
    obtain ⟨next, high⟩ := result.success hi.val xs rfl
    have saved := (read_same _ _ (fun k l h => result.writes k (by omega)
      (by change k < v 2+8 ∨ v 2+8+1 ≤ k; omega))).trans low
    exact (code.checkedMask bounds (p.after same) next (temps.cells p.small stored)
      (hi := hi) step high saved).prior same temps.descriptor

theorem DescriptorCode.explicit (code : DescriptorCode text site)
    (bounds : FieldBounds domain v origin len) (p : Position v w first i)
    (input : FieldReader v m origin len xs)
    (stored : DescriptorCells v m i field)
    (hit : Link.AtPC text domain s fuel (FieldPart.low.entry site first) w m) :
    Decoded text domain s v w m site first i origin len (explicitMask field xs) := by
  obtain ⟨_, _, calls, uleb, octet⟩ := code.calls
  obtain ⟨_, _, _, step, same, result⟩ := calls.read code.image uleb octet bounds p.sp input hit
  have temps := result.temps
  cases xs with
  | nil => exact Decoded.reject step same temps.descriptor
  | cons lo xs =>
    obtain ⟨next, low⟩ := result.success lo.val xs rfl
    exact (code.highByte bounds (p.after same) next (temps.cells p.small stored)
      (lo := lo) step low).prior same temps.descriptor

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
