import WalkDescriptorStart

/-! Inductive memory contract for the descriptor loop. The suffix can
  only change its own rows and the shared reader scratch locations. -/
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

def FieldRows (v : Registers) (m : RAM) (i : Nat) (fields : List ReleaseDirectory.Descriptor) :=
  ∀ j field, fields[j]? = some field → DescriptorCells v m (i+j) field

def FieldsWritten (v : Registers) (i : Nat) (a m : RAM) :=
  ∀ k, ¬ ScratchByte v k →
    (∀ j, i ≤ j → j < 255 → k < row v j+8 ∨ row v j+27 ≤ k) → a k = m k

theorem FieldsWritten.prepend (tail : FieldsWritten v (i+1) z a)
    (head : DescriptorWrites v i a m) (small : i < 255) : FieldsWritten v i z m :=
  fun k h d => (tail k h (fun j low => d j (by omega))).trans (head k h (d i (by omega) small))

theorem FieldsWritten.keep (change : FieldsWritten v (i+1) z a) (small : i < 255)
    (stored : DescriptorCells v a i field) : DescriptorCells v z i field := by
  refine ⟨(read_same _ _ ?_).trans stored.width, (read_same _ _ ?_).trans stored.mask,
    (read_same _ _ ?_).trans stored.arity⟩
  all_goals
    intro k lo hi
    unfold row at lo hi
    exact change k (by unfold ScratchByte; omega) (by intro j lt bound; unfold row; omega)

theorem FieldRows.cons (head : DescriptorCells v m i field)
    (tail : FieldRows v m (i+1) fields) : FieldRows v m i (field::fields) := by
  intro j item found
  cases j with
  | zero => cases found; exact head
  | succ j =>
    rw [show i+(j+1) = i+1+j by omega]
    exact tail j _ found

def RowsDecoded (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v w : Registers) (m : RAM)
    (site i total origin len : Nat)
    (batch : Option (List ReleaseDirectory.Descriptor × ReleaseDirectory.Wire)) : Prop :=
  ∃ steps t a, Link.AtPC text domain s steps (if batch.isSome then site-66 else site+135) t a ∧
    FieldSaved w t ∧ FieldsWritten v i a m ∧
    ∀ fields rest, batch = some (fields,rest) →
      t 19 = total ∧ FieldRows v a i fields ∧ FieldReader v a origin len rest

theorem RowsDecoded.reject (hit : Link.AtPC text domain s fuel (site+135) t a)
    (regs : Restores w t) (change : DescriptorWrites v i a m) (small : i < 255) :
    RowsDecoded text domain s v w m site i total origin len none :=
  ⟨_, _, _, hit, .ofRestores regs, fun k h d => change k h (d i (by omega) small),
    by intro _ _ bad; cases bad⟩

def prependField (field : ReleaseDirectory.Descriptor)
    (tail : Option (List ReleaseDirectory.Descriptor × ReleaseDirectory.Wire)) :=
  tail.map fun (rest, xs) => (field::rest, xs)

theorem RowsDecoded.cons (tail : RowsDecoded text domain s v t a site (i+1) total origin len batch)
    (regs : FieldSaved w t) (change : DescriptorWrites v i a m)
    (small : i < 255) (stored : DescriptorCells v a i field) :
    RowsDecoded text domain s v w m site i total origin len (prependField field batch) := by
  obtain ⟨_, _, _, hit, keep, writes, success⟩ := tail
  unfold prependField
  rw [RowsDecoded, Option.isSome_map]
  refine ⟨_, _, _, hit, regs.trans keep, writes.prepend change small, ?_⟩
  intro fields rest equal
  obtain ⟨⟨items, xs⟩, parsed, eq⟩ := Option.map_eq_some_iff.mp equal
  obtain ⟨count, rows, input⟩ := success items xs parsed
  cases eq
  exact ⟨count, FieldRows.cons (writes.keep small stored) rows, input⟩

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
