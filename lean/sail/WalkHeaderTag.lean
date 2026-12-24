import WalkHeaderWrites

/-! A left shift by 56 places the declaration flag in the sign bit.
  The stack slot is initialized to the sentinel on both paths. -/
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
variable {portion : Option (Option Nat × ReleaseDirectory.Wire)}
variable {parsedHeader : Option (Compute.Header × ReleaseDirectory.Wire)}

def sentinelRAM (v : Registers) (m : RAM) := storeLE m 4 (v 2+32) (2^32-1)

theorem sentinelRAM.keep : HeaderStore v (sentinelRAM v m) m :=
  fun k outside => store_outside _ _ _ _ _ (by omega)

theorem sentinelRAM.tag (loaded : readLE m 1 (v 2+10560) = b.val) :
    readLE (sentinelRAM v m) 1 (v 2+10560) = b.val :=
  (read_disjoint _ _ _ _ _ _ (by omega)).trans loaded

theorem TableArgs.tagAddress (args : TableArgs domain v w) (bounds : FieldBounds domain v origin len) :
    rv.plus (w 20) 832 = v 2+10560 := by
  have := bounds.room
  rw [args.baseAddress]
  exact Nat.mod_eq_of_lt (by omega)

theorem FieldBounds.tagMapped (bounds : FieldBounds domain v origin len) :
    Mapped domain 1 (v 2+10560) := fun k lo hi => bounds.stack k (by omega) (by omega)

private theorem tagImmediate (op : Alu) (w : Registers) (n : Nat) :
    let t := firstByteRegs op w n
    Restores w t ∧ t 10 = n ∧ t 11 = op.plus 0 (2^64-1) ∧ t 12 = op.left n 56 := by
  refine ⟨?_, rfl, rfl, rfl⟩
  intro k _ quiet
  have free : k ≠ 10 ∧ k ≠ 11 ∧ k ≠ 12 := by simp [volatile] at quiet; omega
  simp only [firstByteRegs, put, free, ↓reduceIte]

private theorem tagFlag (b : Compute.Byte) :
    rv.signedKey (rv.left b.val 56) ≥ rv.signedKey 0 ↔ b.val < 128 :=
  (show ∀ k : Fin 256, rv.signedKey (rv.left k.val 56) ≥ rv.signedKey 0 ↔
    k.val < 128 by decide +kernel) b

theorem DeclarationCode.flag (code : DeclarationCode (loadLinked text 0) site) (image : Link.Image text)
    (args : TableArgs domain v w) (bounds : FieldBounds domain v origin len)
    (hit : Link.AtPC text domain s fuel (site-320) w m)
    (loaded : readLE m 1 (v 2+10560) = b.val) :
    ∃ t, Link.AtPC text domain s (fuel+5)
        (if b.val < 128 then site-303 else site-315) t (sentinelRAM v m) ∧
      Restores w t ∧ t 10 = b.val := by
  obtain ⟨same, value, sentinel, shift⟩ := tagImmediate rv w b.val
  have := bounds.room
  have slot : rv.plus (w 2) 32 = v 2+32 := by
    rw [args.sp]; exact Nat.mod_eq_of_lt (by omega)
  refine ⟨_, ?_, same, value⟩
  apply hit.then_segment image (by decide)
  rw [code.tag, args.tagAddress bounds]
  refine Link.Reaches.load bounds.tagMapped loaded ?_
  simp only [sentinel, shift, tagFlag, slot]
  refine Link.Reaches.store rfl ?_
  split <;> exact Link.Reaches.tail _ _ _ _

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
