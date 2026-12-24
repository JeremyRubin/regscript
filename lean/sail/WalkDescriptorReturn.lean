import WalkDescriptorLeading
import WalkSpanReject

/-! Both malformed descriptors and truncated bodies return through
  the same epilogue. The saved words are above all scratch slots. -/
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

theorem FieldsWritten.saved (write : FieldsWritten v i a m)
    (k : Nat) (high : v 2+20544 ≤ k) : a k = m k :=
  write k (by unfold ScratchByte; omega) (by intro j _ bound; unfold row; omega)

theorem FieldRows.widths (all : FieldRows v m 0 fields) :
    Widths v m 0 (fields.map ReleaseDirectory.Descriptor.size) := by
  intro j n found
  rw [List.getElem?_map] at found
  obtain ⟨field, atIndex, rfl⟩ := Option.map_eq_some_iff.mp found
  exact (all j field atIndex).width

theorem fieldCount (parsed : rawFields n xs = some (fields,ys)) : fields.length = n := by
  induction n generalizing fields xs ys with
  | zero => cases parsed; rfl
  | succ n ih =>
    rw [moreFields] at parsed
    obtain ⟨⟨field,rest⟩, _, eq⟩ := Option.bind_eq_some_iff.mp parsed
    obtain ⟨⟨items,tail⟩, next, result⟩ := Option.map_eq_some_iff.mp eq
    have count := ih next
    cases result
    exact congrArg Nat.succ count

theorem RowsDecoded.falseReturn (out : RowsDecoded text domain s v w m site i total origin len none)
    (loop : DescriptorLoop (loadLinked text 0) site) (exit : DequeExit (loadLinked text 0) site)
    (image : Link.Image text) (frame : DequeFrame domain v w caller pc m) :
    ∃ steps t a, Link.AtPC text domain s steps pc t a ∧
      Preserved caller t ∧ t 10 = 0 ∧ FieldsWritten v i a m := by
  obtain ⟨_, u, _, hit, same, change, _⟩ := out
  have step := hit.then_tail image (by decide) (loop.reject rv u)
  have saved := (same.write 10 (rv.plus 0 0) (by decide)).frame frame
  obtain ⟨_, abi, value, done⟩ := exit.finish image step (saved.keepSaved change.saved)
  exact ⟨_, _, _, done, abi, value, change⟩

theorem RowsDecoded.shortReturn (out : RowsDecoded text domain s v w m site 0 n origin len (checkedFields n xs))
    (bodies : BodySpans (loadLinked text 0) site take) (exit : DequeExit (loadLinked text 0) site)
    (image : Link.Image text) (leaf : Link.Leaf text take rsTakeBytes)
    (frame : DequeFrame domain v w caller pc m) (args : TableArgs domain v w)
    (bounds : FieldBounds domain v origin len) (small : n ≤ 255)
    (parsed : checkedFields n xs = some (fields,ys))
    (short : NanoBase.DirectorySpans.split len (len-ys.length)
      (fields.map ReleaseDirectory.Descriptor.size) = none) :
    ∃ steps t a, Link.AtPC text domain s steps pc t a ∧
      Preserved caller t ∧ t 10 = 0 ∧
      ∃ z, FieldsWritten v 0 z m ∧ SpanWrites v 0 a z := by
  rw [parsed] at out
  obtain ⟨_, _, _, hit, same, change, ok⟩ := out
  obtain ⟨count, stored, input⟩ := ok fields ys rfl
  obtain ⟨read, first⟩ := Option.filter_eq_some_iff.mp parsed
  have length : (fields.map ReleaseDirectory.Descriptor.size).length = n :=
    (List.length_map _).trans (fieldCount read)
  obtain ⟨_, _, _, done, abi, zero, writes⟩ := bodies.rejectReturn exit image leaf
    (same.args args hit) bounds.spans hit ((same.frame frame).keepSaved change.saved)
    (count.trans length.symm) (by omega) (FieldReader.cursor input) stored.widths
    (of_decide_eq_true first) short
  exact ⟨_, _, _, done, abi, zero, _, change, writes⟩

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
