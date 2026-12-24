import WalkDescriptorRun

/-! Relate the peeled iteration to the ordinary descriptor list with
  the first-width check applied once to the parsed list. -/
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
variable {caller : Registers} {total : Nat}
variable {batch : Option (List ReleaseDirectory.Descriptor × ReleaseDirectory.Wire)}

def checkedFields (n : Nat) (xs : ReleaseDirectory.Wire) :=
  (rawFields n xs).filter fun entry =>
    decide ((entry.1.map ReleaseDirectory.Descriptor.size).head? ≠ some 0)

theorem checkedFields.eq (n : Nat) (xs : ReleaseDirectory.Wire) :
    checkedFields (n+1) xs = (checkedDescriptor true xs).bind fun (field,rest) =>
      prependField field (rawFields n rest) := by
  rw [checkedFields, moreFields, checkedDescriptor]
  unfold rawField
  cases ReleaseDirectory.descriptor RegScript.Header.readU32 ReleaseDirectory.octet xs with
  | none => rfl
  | some pair =>
    obtain ⟨field, rest⟩ := pair
    rw [Option.bind_some]
    by_cases empty : field.size = 0 <;> cases tail : rawFields n rest <;>
      simp [Option.filter_some, empty, prependField, tail]

theorem DescriptorLoop.leading (loop : DescriptorLoop (loadLinked text 0) site)
    (code : DescriptorCode text site) (bounds : FieldBounds domain v origin len)
    (input : FieldReader v m origin len xs)
    (p : Position v w true 0) (count : w 18 = n+1) (test : w 21 = n+1)
    (small : n+1 ≤ 255) (hit : Link.AtPC text domain s fuel (site-140) w m) :
    RowsDecoded text domain s v w m site 0 (n+1) origin len (checkedFields (n+1) xs) := by
  have result := code.decode bounds p input hit
  rw [checkedFields.eq]
  cases parsed : checkedDescriptor true xs with
  | none =>
    rw [parsed] at result
    obtain ⟨_, _, _, fail, same, change, _⟩ := result
    exact RowsDecoded.reject fail same change p.small
  | some pair =>
    obtain ⟨field, ys⟩ := pair
    rw [parsed] at result
    obtain ⟨_, _, _, ready, same, change, success⟩ := result
    obtain ⟨stored, next⟩ := success field ys rfl
    obtain ⟨_, _, step, saved, index⟩ :=
      loop.startTail code.image bounds (p.after same)
        ((same 18 (by decide) rfl).trans count) ((same 21 (by decide) rfl).trans test) small ready
    exact (loop.run code bounds next step index (by omega)).cons
      ((FieldSaved.ofRestores same).trans saved) change p.small stored

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
