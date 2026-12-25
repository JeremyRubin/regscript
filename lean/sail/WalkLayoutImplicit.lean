import WalkLayoutWrites

/-! Prepare the descriptor proof from the zero-region branch. The
  default bank is physical storage and contributes no cursor IDs. -/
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

theorem defaultBankRAM.initialized (bounds : FieldBounds domain v origin program.length)
    (data : BankState domain v m program origin addr bytes n) (cursors : readLE m 4 (v 2+9736) = 0) :
    BankImage domain v (defaultBankRAM v m workspace) program origin addr bytes n [] := by
  refine ⟨data.keep defaultBankRAM.writes bounds, (read_same _ _ ?_).trans cursors, ?_⟩
  · intro k lo hi
    apply defaultBankRAM.outside <;> omega
  intro i impossible
  cases impossible

theorem ImplicitBank.enter (code : ImplicitBank (loadLinked text 0) site)
    (endCode : BankEnd (loadLinked text 0) site) (image : Link.Image text)
    (args : TableArgs domain v w) (bounds : FieldBounds domain v origin program.length)
    (hit : Link.AtPC text domain s fuel (site-164) w m)
    (pointer : Cell domain v m 8 (v 10) workspace) (room : workspace+2046 < 2^64)
    (data : BankState domain v m program origin addr bytes n)
    (cursors : readLE m 4 (v 2+9736) = 0) (lenReg : w 9 = program.length)
    (count : w 18 = n) (small : n ≤ 255)
    (input : FieldReader v m origin program.length xs) :
    ∃ t, FieldSaved w t ∧
      AtFields text domain s v t (defaultBankRAM v m workspace) site origin program.length n xs ∧
      BankImage domain v (defaultBankRAM v m workspace) program origin addr bytes n [] := by
  obtain ⟨_, ready, keep⟩ := code.run image args bounds hit pointer room
  have held := FieldSaved.ofRestores keep
  have table := defaultBankRAM.initialized (workspace := workspace) bounds data cursors
  obtain ⟨t, same, entry⟩ := endCode.enter (implicitBank := true) image
    (held.args args ready) bounds ready (fun _ => (keep 18 (by decide) rfl).trans count)
    table.count small ((keep 9 (by decide) rfl).trans lenReg)
    (defaultBankRAM.readerInput bounds input)
  exact ⟨t, held.trans same, entry, table⟩

theorem implicitPrefix (read : Compute.readHeader (program.map UInt8.toFin) = some (hdr,xs))
    (implicitBank : hdr.banks = 0) :
    BankPrefix program hdr [] 0 xs :=
  ⟨⟨xs, read, by rw [implicitBank]; rfl⟩, by decide⟩

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
