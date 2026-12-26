import WalkLayoutOutcome

/-! From the end of successful bank parsing the descriptor and scan
  outcomes no longer require a successful parse of the whole program. -/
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
variable {implicitBank : Bool} {banksLeft offset cap codeWord cursor : Nat}
variable {workspace : Nat}
variable {action : Bool ⊕ ReleaseControl.Directory}

def bankIDs (banks : List ReleaseDirectory.Bank) :=
  banks.zipIdx.flatMap fun (b,id) => List.replicate b.cursorCount id.toUInt8

theorem DirectoryCode.outcome (code : DirectoryCode text site addr bytes)
    (entry : AtFields text domain s v w m site origin program.length hdr.routines xs)
    (data : BankImage domain v m program origin addr bytes hdr.routines (bankIDs banks))
    (frame : DequeFrame domain v w caller pc m) (before : BankPrefix program hdr banks used xs)
    (storage : BankStorage v m banks used) :
    Outcome text domain s v caller pc m site program origin addr bytes (programDecision program) := by
  cases parsed : ReleaseLocations.parse program with
  | none =>
    obtain ⟨_, _, _, done, abi, zero, _, fields, bodies⟩ := code.reject entry frame before parsed
    rw [programDecision, ← ReleaseLocations.parse_eq, parsed]
    exact ⟨_, _, _, fields.localOnly.trans bodies.localOnly, done, abi, zero⟩
  | some pair =>
    obtain ⟨plan, cost⟩ := pair
    obtain ⟨_, same, amount, _⟩ := before.success parsed
    rw [← same, ← amount] at storage
    rw [← same] at data
    exact (code.preflight entry data before parsed).outcome code frame parsed storage

theorem ImplicitBank.outcome (setup : ImplicitBank (loadLinked text 0) site)
    (endCode : BankEnd (loadLinked text 0) site) (code : DirectoryCode text site addr bytes)
    (args : TableArgs domain v w) (bounds : FieldBounds domain v origin program.length)
    (hit : Link.AtPC text domain s fuel (site-164) w m)
    (pointer : Cell domain v m 8 (v 10) workspace) (room : workspace+1066 < 2^64)
    (data : BankState domain v m program origin addr bytes hdr.routines)
    (cursors : readLE m 4 (v 2+9736) = 0) (lenReg : w 9 = program.length)
    (count : w 18 = hdr.routines) (small : hdr.routines ≤ 255)
    (input : FieldReader v m origin program.length xs)
    (frame : DequeFrame domain v w caller pc m)
    (read : Compute.readHeader (program.map UInt8.toFin) = some (hdr,xs)) (zero : hdr.banks = 0)
    (high : v 2+22576 ≤ v 10) (clear : readLE m 1 (v 2+9720) = 0) :
    Outcome text domain s v caller pc m site program origin addr bytes (programDecision program) := by
  obtain ⟨t, kept, entry, data⟩ := setup.enter endCode code.field.image args bounds hit
    pointer room data cursors lenReg count small input
  have saved := (defaultBankRAM.writes (workspace := workspace)).frame (kept.frame frame)
  have storage := defaultBankRAM.storage high pointer.read room clear
  exact (code.outcome (banks := []) entry data saved (implicitPrefix read zero) storage).prior
    defaultBankRAM.writes.localOnly

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
