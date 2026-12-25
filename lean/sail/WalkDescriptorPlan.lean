import WalkDescriptorReturn

/-! Factor parsing at the end of the bank table. Rejecting a leading
  alias before entering the body loop leaves the parse result unchanged. -/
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
variable {take cost : Nat} {plan : NanoBase.DirectorySpans.Plan}
variable {hdr : Compute.Header} {banks : List ReleaseDirectory.Bank} {used : Nat}

open NanoBase.DirectorySpans

structure BankPrefix (program : List UInt8) (hdr : Compute.Header)
    (banks : List ReleaseDirectory.Bank) (used : Nat) (xs : ReleaseDirectory.Wire) : Prop where
  parsed : ∃ rest, Compute.readHeader (program.map UInt8.toFin) = some (hdr,rest) ∧
    ReleaseDirectory.bankTable RegScript.Header.readU32 ReleaseDirectory.place hdr.banks 0 rest =
      some (banks, used, xs)
  cursors : (banks.map ReleaseDirectory.Bank.cursorCount).sum ≤ 255

def finishFields (len : Nat) (hdr : Compute.Header) (banks : List ReleaseDirectory.Bank)
    (used : Nat) (batch : Option (List ReleaseDirectory.Descriptor × ReleaseDirectory.Wire)) :
    Option (Plan × Nat) := do
  let (fields,rest) ← batch
  let (spans,main) ← split len (len-rest.length) (fields.map ReleaseDirectory.Descriptor.size)
  return (⟨hdr,banks,used,spans,main,fields⟩,hdr.banks+hdr.routines)

private theorem firstAlias {sizes : List Nat} (bad : sizes.head? = some 0) (len pos : Nat) :
    split len pos sizes = none := by
  cases sizes with
  | nil => cases bad
  | cons n sizes =>
    cases bad
    simp [split, ReleaseDirectory.inheritBody, bind]

theorem BankPrefix.parse (before : BankPrefix program hdr banks used xs) :
    ReleaseLocations.parse program = finishFields program.length hdr banks used (checkedFields hdr.routines xs) := by
  obtain ⟨rest, header, table⟩ := before.parsed
  have plain : ReleaseLocations.parse program =
      finishFields program.length hdr banks used (rawFields hdr.routines xs) := by
    simp only [ReleaseLocations.parse, NanoBase.DirectorySpans.parse, header,
      bind, Option.bind_some, table, guard, before.cursors, ↓reduceIte, List.length_map]
    rfl
  rw [plain, checkedFields]
  cases read : rawFields hdr.routines xs with
  | none => rfl
  | some pair =>
    obtain ⟨items, tail⟩ := pair
    rw [Option.filter_some]
    by_cases bad : (items.map ReleaseDirectory.Descriptor.size).head? = some 0
    · simp only [bad, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte,
        finishFields, bind, Option.bind_some, firstAlias bad, Option.bind_none]
    rw [if_pos (decide_eq_true bad)]


theorem BankPrefix.success (before : BankPrefix program hdr banks used xs)
    (parsed : ReleaseLocations.parse program = some (plan,cost)) :
    plan.header = hdr ∧ plan.banks = banks ∧ plan.bankBytes = used ∧
    ∃ rest, checkedFields hdr.routines xs = some (plan.descriptors,rest) ∧
      program.length-rest.length = bodyStart plan ∧
      plan.descriptors.length = hdr.routines := by
  rw [before.parse] at parsed
  simp only [finishFields, bind, Option.bind_eq_some_iff] at parsed
  obtain ⟨⟨fields,rest⟩, read, ⟨spans,main⟩, splitOK, eq⟩ := parsed
  cases eq
  refine ⟨rfl, rfl, rfl, rest, read, ?_, fieldCount (Option.filter_eq_some_iff.mp read).1⟩
  dsimp only [bodyStart, widthsOf]
  rw [← (splitCount splitOK).2, Nat.add_sub_cancel]

theorem BankPrefix.failure (before : BankPrefix program hdr banks used xs)
    (parsed : ReleaseLocations.parse program = none)
    (read : checkedFields hdr.routines xs = some (fields,ys)) :
    split program.length (program.length-ys.length)
      (fields.map ReleaseDirectory.Descriptor.size) = none := by
  rw [before.parse, finishFields, read] at parsed
  simp only [bind, Option.bind_some] at parsed
  cases h : split program.length (program.length-ys.length)
      (fields.map ReleaseDirectory.Descriptor.size) with
  | none => rfl
  | some pair => rw [h] at parsed; cases pair; cases parsed

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
