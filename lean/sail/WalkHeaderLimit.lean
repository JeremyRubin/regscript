import WalkHeaderTag

/-! The machine reloads the declaration with a signed word load and
  compares it unsigned. A sign-extended word is always over the cap. -/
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

private theorem limitRegs (op : Alu) (w : Registers) (n : Nat) :
    let t := declaredRegs op w n
    Restores w t ∧ t 10 = op.signed 32 n ∧ t 11 = op.plus 4001792 (2^64-1792) := by
  refine ⟨?_, rfl, rfl⟩
  intro k _ quiet
  have free : k ≠ 10 ∧ k ≠ 11 := by simp [volatile] at quiet; omega
  simp only [declaredRegs, put, free, ↓reduceIte]

private theorem signedLimit (n : Nat) :
    rv.plus 4001792 (2^64-1792) < rv.signed 32 n ↔ Compute.blockLimit < n := by
  change 4000000 < sx 32 n ↔ 4000000 < n
  unfold sx
  split <;> omega

theorem DeclarationCode.checkLimit (code : DeclarationCode (loadLinked text 0) site) (image : Link.Image text)
    (args : TableArgs domain v w) (bounds : FieldBounds domain v origin len)
    (hit : Link.AtPC text domain s fuel (site-308) w m)
    (loaded : readLE m 4 (v 2+32) = n) :
    ∃ t, Link.AtPC text domain s (fuel+4)
        (if Compute.blockLimit < n then site+135 else site-304) t m ∧ Restores w t := by
  obtain ⟨same, value, limit⟩ := limitRegs rv w n
  have := bounds.room
  have slot : rv.plus (w 2) 32 = v 2+32 := by
    rw [args.sp]; exact Nat.mod_eq_of_lt (by omega)
  refine ⟨_, ?_, same⟩
  apply hit.then_segment image (by decide)
  rw [code.limit, slot]
  refine Link.Reaches.load (fun k lo hi => bounds.stack k (by omega) (by omega)) loaded ?_
  simp only [value, limit, signedLimit]
  split <;> exact Link.Reaches.tail _ _ _ _

theorem DeclarationCode.restoreTag (code : DeclarationCode (loadLinked text 0) site) (image : Link.Image text)
    (args : TableArgs domain v w) (bounds : FieldBounds domain v origin len)
    (hit : Link.AtPC text domain s fuel (site-304) w m)
    (loaded : readLE m 1 (v 2+10560) = b.val) :
    Link.AtPC text domain s (fuel+1) (site-303) (put w 10 b.val) m := by
  apply hit.then_segment image (by decide)
  rw [code.reload, args.tagAddress bounds]
  exact Link.Reaches.load bounds.tagMapped loaded (Link.Reaches.tail _ _ _ _)

theorem TableArgs.restored (args : TableArgs domain v w) (same : Restores w t)
    (hit : Link.AtPC text domain s fuel pc t m) : TableArgs domain v t :=
  (FieldSaved.ofRestores same).args args hit

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
