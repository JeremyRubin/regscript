import WalkDescriptorRows

/-! Run the remaining descriptors in lockstep with lengths. Every
  iteration in this loop admits aliases, including its first. -/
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

abbrev rawField := ReleaseDirectory.descriptor RegScript.Header.readU32 ReleaseDirectory.octet
abbrev rawFields := ReleaseDirectory.lengths rawField

theorem laterField (xs : ReleaseDirectory.Wire) : checkedDescriptor false xs = rawField xs := by
  unfold checkedDescriptor rawField
  cases ReleaseDirectory.descriptor RegScript.Header.readU32 ReleaseDirectory.octet xs <;> rfl

theorem moreFields (n : Nat) (xs : ReleaseDirectory.Wire) :
    rawFields (n+1) xs = (rawField xs).bind fun (field,rest) =>
      prependField field (rawFields n rest) := by
  simp only [rawFields, ReleaseDirectory.lengths, bind]
  cases rawField xs with
  | none => rfl
  | some pair =>
    obtain ⟨field, rest⟩ := pair
    simp only [Option.bind_some]
    cases ReleaseDirectory.lengths rawField n rest with
    | none => rfl
    | some pair => cases pair; rfl

theorem DescriptorLoop.run (loop : DescriptorLoop (loadLinked text 0) site)
    (code : DescriptorCode text site) (bounds : FieldBounds domain v origin len)
    (input : FieldReader v m origin len xs)
    (hit : Link.AtPC text domain s fuel (fieldPC site n) w m)
    (index : FieldIndex v w i n total) (small : i+n ≤ 255) :
    RowsDecoded text domain s v w m site i total origin len (rawFields n xs) := by
  induction n generalizing i w m fuel xs with
  | zero =>
    refine ⟨_, _, _, hit, FieldSaved.refl _, fun _ _ _ => rfl, ?_⟩
    intro fields rest eq
    cases eq
    exact ⟨index.count, by intro j field found; simp at found, input⟩
  | succ n ih =>
    have p := (index.active (Nat.succ_ne_zero n)).1
    have result := code.decode bounds p input hit
    rw [laterField] at result
    rw [moreFields]
    cases parsed : rawField xs with
    | none =>
      rw [parsed] at result
      obtain ⟨_, _, _, fail, same, change, _⟩ := result
      exact RowsDecoded.reject fail same change p.small
    | some pair =>
      obtain ⟨field, ys⟩ := pair
      rw [parsed] at result
      obtain ⟨_, _, _, ready, same, change, success⟩ := result
      obtain ⟨stored, next⟩ := success field ys rfl
      obtain ⟨_, step, saved, advance⟩ :=
        loop.advance code.image bounds (index.after same) small ready
      exact (ih next step advance (by omega)).cons
        ((FieldSaved.ofRestores same).trans saved) change p.small stored

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
