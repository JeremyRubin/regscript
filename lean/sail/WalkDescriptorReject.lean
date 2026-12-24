import WalkDescriptorEntry

/-! A failed parse after a valid bank prefix returns false, whether
  the descriptor list or the split of the actual bodies failed. -/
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

theorem AtFields.reject (entry : AtFields text domain s v w m site origin program.length hdr.routines xs)
    (loop : DescriptorLoop (loadLinked text 0) site) (code : DescriptorCode text site)
    (bodies : BodySpans (loadLinked text 0) site take) (exit : DequeExit (loadLinked text 0) site)
    (leaf : Link.Leaf text take rsTakeBytes)
    (frame : DequeFrame domain v w caller pc m)
    (before : BankPrefix program hdr banks used xs) (parsed : ReleaseLocations.parse program = none) :
    ∃ steps t a, Link.AtPC text domain s steps pc t a ∧
      Preserved caller t ∧ t 10 = 0 ∧
      ∃ z, FieldsWritten v 0 z m ∧ SpanWrites v 0 a z := by
  have positive : hdr.routines ≠ 0 := by
    intro empty
    rw [before.parse, empty] at parsed
    cases parsed
  have rows := entry.nonempty loop code positive
  cases read : checkedFields hdr.routines xs with
  | none =>
    rw [read] at rows
    obtain ⟨_, _, _, done, abi, zero, writes⟩ := rows.falseReturn loop exit code.image frame
    exact ⟨_, _, _, done, abi, zero, _, writes, fun _ _ _ => rfl⟩
  | some pair =>
    obtain ⟨fields, ys⟩ := pair
    exact rows.shortReturn bodies exit code.image leaf frame entry.args entry.bounds
      entry.small read (before.failure parsed read)

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
