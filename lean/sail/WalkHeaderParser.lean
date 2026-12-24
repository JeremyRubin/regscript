import WalkHeaderRead

/-! Use the release proof of the capped ULEB32 reader to expose the
  same contribution and counts in the order of the linked calls. -/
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
variable {piece : LayoutRead} {amount : Option Nat} {h : Nat}

open RestrictedC.Verifier.Walk (headerRules HeaderRules)

def declared (b : Compute.Byte) (xs : ReleaseDirectory.Wire) :
    Option (Option Nat × ReleaseDirectory.Wire) :=
  if b.val < 128 then some (none,xs)
  else ((RegScript.Header.readU32 xs).filter fun pair => pair.1 ≤ Compute.blockLimit).map
    fun (n,rest) => (some n,rest)

theorem headerParts (b : Compute.Byte) (xs : ReleaseDirectory.Wire) :
    Compute.readHeader (b::xs) =
      (declared b xs).bind fun (amount,rest) => Compute.readCounts (b.val%128) amount rest := by
  have bits : b.val &&& 128 = 0 ↔ b.val < 128 :=
    (show ∀ k : Fin 256, k.val &&& 128 = 0 ↔ k.val < 128 by decide +kernel) b
  have mask : b.val &&& 127 = b.val % 128 := Nat.and_two_pow_sub_one_eq_mod _ 7
  rw [← RegScript.Header.read_header_eq]
  simp only [RegScript.Header.nativeHeader, HeaderRules.contribution, declared,
    show headerRules.bankMask = 127 from rfl, show headerRules.declaredBit = 128 from rfl,
    mask, bits, RegScript.Header.read_u32_eq, bind]
  by_cases short : b.val < 128
  · simp [short, RegScript.Header.nativeCounts_eq]
  rw [if_neg short, if_neg short]
  cases word : RegScript.Header.readU32 xs with
  | none => rfl
  | some pair =>
    obtain ⟨n,rest⟩ := pair
    by_cases ok : n ≤ Compute.blockLimit
    · have distinct : n ≠ headerRules.sentinel := by
        change n ≠ 4294967295
        unfold Compute.blockLimit at ok
        omega
      simp [Option.filter_some, show 4000000 = Compute.blockLimit from rfl, ok,
        RegScript.Header.nativeCounts_eq, distinct]
    simp [Option.filter_some, show 4000000 = Compute.blockLimit from rfl, ok]

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
