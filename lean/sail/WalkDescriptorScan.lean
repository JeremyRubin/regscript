import WalkDescriptorImage

/-! From the branch at the end of bank decoding, execute the descriptor
  pass, resolve the spans and classify the routines and main program. -/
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

structure DirectoryCode (text : List Nat) (site addr : Nat) (bytes : List Nat) : Prop where
  field : DescriptorCode text site
  loop : DescriptorLoop (loadLinked text 0) site
  exit : DequeExit (loadLinked text 0) site
  spans : ∃ take, Link.Leaf text take rsTakeBytes ∧ BodySpans (loadLinked text 0) site take ∧
    MainSpan (loadLinked text 0) site take
  directory : DirectoryLoop (loadLinked text 0) site
  scans : ∃ start, RoutineCode (loadLinked text 0) site start ∧
    Main (loadLinked text 0) (site+33) start ∧ Code text bytes addr start

def FieldsScanned (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v w : Registers)
    (m : RAM) (site : Nat) (program : List UInt8) (origin addr : Nat) (bytes : List Nat)
    (plan : NanoBase.DirectorySpans.Plan) : Prop :=
  ∃ t a, FieldSaved w t ∧ FieldsWritten v 0 a m ∧ FieldRows v a 0 plan.descriptors ∧
    SpansScanned text domain s v t a site program origin addr bytes
      (ReleaseLocations.directory program plan)

theorem DirectoryCode.preflight (code : DirectoryCode text site addr bytes)
    (entry : AtFields text domain s v w m site origin program.length hdr.routines xs)
    (data : BankImage domain v m program origin addr bytes hdr.routines
      (ReleaseLocations.directory program plan).cursorBanks)
    (before : BankPrefix program hdr banks used xs) (parsed : ReleaseLocations.parse program = some (plan,cost)) :
    FieldsScanned text domain s v w m site program origin addr bytes plan := by
  obtain ⟨_, t, a, hit, same, change, count, rows, input⟩ :=
    entry.success code.loop code.field before parsed
  have args := same.args entry.args hit
  have bodies : AtBodies text domain s v t a site program origin addr bytes plan :=
    ⟨args, data.layout entry.bounds change rows before parsed, ⟨_, hit⟩, count,
      (same 9 rfl (by decide)).trans entry.length, input, rows.widths⟩
  obtain ⟨_, leaf, spans, rest⟩ := code.spans
  obtain ⟨_, routines, main, scanner⟩ := code.scans
  exact ⟨_, _, same, change, rows, bodies.preflight code.field.image leaf spans rest
    code.directory routines main scanner parsed⟩

theorem DirectoryCode.reject (code : DirectoryCode text site addr bytes)
    (entry : AtFields text domain s v w m site origin program.length hdr.routines xs)
    (frame : DequeFrame domain v w caller pc m)
    (before : BankPrefix program hdr banks used xs) (parsed : ReleaseLocations.parse program = none) :
    ∃ steps t a, Link.AtPC text domain s steps pc t a ∧
      Preserved caller t ∧ t 10 = 0 ∧
      ∃ z, FieldsWritten v 0 z m ∧ SpanWrites v 0 a z := by
  obtain ⟨_, leaf, spans, _⟩ := code.spans
  exact entry.reject code.loop code.field spans code.exit leaf frame before parsed

theorem FieldsScanned.earlyReturn (out : FieldsScanned text domain s v w m site program origin addr bytes plan)
    (code : DirectoryCode text site addr bytes) (frame : DequeFrame domain v w caller pc m)
    (parsed : ReleaseLocations.parse program = some (plan,cost))
    (early : classification (ReleaseLocations.directory program plan) ≠ .complete) :
    ∃ steps t z, Preserved caller t ∧
      t 10 = (if classification (ReleaseLocations.directory program plan) = .marker then 1 else 0) ∧
      Link.AtPC text domain s steps pc t z ∧
      ∃ a b c, FieldsWritten v 0 a m ∧ SpanWrites v 0 b a ∧ SpanChanges v (v 2+8) c b ∧
        RowChanges v 0 (ReleaseLocations.directory program plan).routines.length z (installed v c) := by
  obtain ⟨_, _, same, writes, _, scan⟩ := out
  obtain ⟨_, _, _, abi, bit, hit, _, _, bodies, main, rows⟩ :=
    scan.earlyReturn code.exit code.field.image ((same.frame frame).keepSaved writes.saved)
      (planParse parsed) early
  exact ⟨_, _, _, abi, bit, hit, _, _, _, writes, bodies, main, rows⟩

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
