import WalkHeaderCounts

/-! The extended form stores the byte count and the tag minus 63.
  The first canonicality branch tests the resulting bank count. -/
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

private theorem wideFacts (op : Alu) (w : Registers) (n : Nat) :
    let t := wideCounts op w n
    FieldSaved w t ∧ t 10 = op.plus (w 18) (2^64-63) ∧ t 11 = n ∧ t 12 = op.plus 0 7 := by
  refine ⟨?_, rfl, rfl, rfl⟩
  unfold wideCounts extBase
  iterate 6 refine FieldSaved.write ?_ _ _ (by decide)
  exact FieldSaved.refl _

theorem HeaderCountCode.wideStart (code : HeaderCountCode (loadLinked text 0) site) (image : Link.Image text)
    (args : TableArgs domain v w) (bounds : FieldBounds domain v origin len)
    (hit : Link.AtPC text domain s fuel (site-180) w m)
    (tag : w 18 = h) (large : 63 ≤ h) (bound : h < 128)
    (loaded : readLE m 1 (v 2+18392) = b.val) :
    ∃ t, Link.AtPC text domain s (fuel+9) (if 7 < h-63 then site-145 else site-171)
        t (countRAM v m (h-63) b.val) ∧
      FieldSaved w t ∧ t 10 = h-63 ∧ t 11 = b.val ∧ t 12 = 7 := by
  obtain ⟨same, banks, routines, limit⟩ := wideFacts rv w b.val
  have := bounds.room
  have slot (op : Alu) : extBase op w 10 = op.plus (w 2) (op.plus 16384 2008) := rfl
  have ptr : rv.plus (extBase rv w 10) 0 = v 2+18392 := by
    rw [slot, args.sp, show rv.plus 16384 2008 = 18392 by decide,
      show rv.plus (v 2) 18392 = v 2+18392 from Nat.mod_eq_of_lt (by omega)]
    exact Nat.mod_eq_of_lt (by omega)
  rw [tag, show rv.plus h (2^64-63) = h-63 by
    change (h+(2^64-63)) % 2^64 = h-63
    omega] at banks
  rw [show rv.plus 0 7 = 7 by decide] at limit
  refine ⟨_, ?_, same, banks, routines, limit⟩
  apply hit.then_segment image (by decide)
  rw [code.wide, ptr]
  refine Link.Reaches.load (fun k lo hi => bounds.stack k (by omega) (by omega)) loaded ?_
  dsimp only
  rw [args.sp, banks, routines, limit,
    show rv.plus (v 2) 24 = v 2+24 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (v 2) 28 = v 2+28 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.store (Nat.mod_eq_of_lt (by omega : h-63 < 2^32))
    (Link.Reaches.store (Nat.mod_eq_of_lt (by omega : b.val < 2^32)) ?_)
  split <;> exact Link.Reaches.tail _ _ _ _

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
