import WalkHeaderSeven
import WalkHeaderCompact

/-! Read the extra count byte exactly when required and show that the
  canonicality branches select the result of Compute.readCounts. -/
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

private theorem wideCountsEq (large : 63 ≤ h) (amount : Option Nat) (b : Compute.Byte)
    (xs : ReleaseDirectory.Wire) :
    Compute.readCounts h amount (b::xs) =
      if wideOK (h-63) b.val then some (⟨h-63,b.val,amount⟩,xs) else none := by
  unfold Compute.readCounts
  rw [if_neg (Nat.not_lt.mpr large)]
  by_cases ok : wideOK (h-63) b.val
  · rw [if_pos ok]
    unfold wideOK at ok
    simp [guard, ok]
  rw [if_neg ok]
  unfold wideOK at ok
  simp only [guard, ok, ↓reduceIte]
  rfl

theorem HeaderCountCode.long (code : HeaderCountCode (loadLinked text 0) site) (image : Link.Image text)
    (args : TableArgs domain v w) (bounds : FieldBounds domain v origin len)
    (hit : Link.AtPC text domain s fuel (site-180) w m)
    (tag : w 18 = h) (large : 63 ≤ h) (bound : h < 128)
    (loaded : readLE m 1 (v 2+18392) = b.val)
    (stored : readLE m 4 (v 2+32) = amount.getD (2^32-1)) (input : FieldReader v m origin len xs) :
    HeaderRead text domain s v w m site origin len (Compute.readCounts h amount (b::xs)) := by
  obtain ⟨_, next, saved, regions, routines, limit⟩ :=
    code.wideStart image args bounds hit tag large bound loaded
  obtain ⟨_, _, done, kept, result⟩ := code.chooseWide image next regions routines limit
  rw [wideCountsEq large]
  by_cases ok : wideOK (h-63) b.val
  · rw [if_pos ok] at done ⊢
    obtain ⟨a, r⟩ := result ok
    exact HeaderRead.done done (saved.trans kept) a r (by omega) (by omega) stored bounds input
  rw [if_neg ok] at done ⊢
  exact HeaderRead.reject done (saved.trans kept) countRAM.keep.writes

theorem HeaderCode.extended (code : HeaderCode text site) (args : TableArgs domain v w) (bounds : FieldBounds domain v origin len)
    (input : FieldReader v m origin len xs)
    (hit : Link.AtPC text domain s fuel (site-189) w m)
    (tag : w 18 = h) (large : 63 ≤ h) (bound : h < 128)
    (stored : readLE m 4 (v 2+32) = amount.getD (2^32-1)) :
    HeaderRead text domain s v w m site origin len (Compute.readCounts h amount xs) := by
  obtain ⟨_, _, calls, uleb, octet⟩ := code.calls
  obtain ⟨_, t, a, step, same, result⟩ :=
    calls.read code.image uleb octet bounds args.sp input (piece := .routines) hit
  have change := result.headerWrites (by simp)
  cases xs with
  | nil =>
    unfold Compute.readCounts
    rw [if_neg (Nat.not_lt.mpr large)]
    exact HeaderRead.reject step (.ofRestores same) change
  | cons b xs =>
    obtain ⟨next, loaded⟩ := result.success b.val xs rfl
    have keep : readLE a 4 (v 2+32) = amount.getD (2^32-1) := by
      refine (read_same _ _ ?_).trans stored
      intro k lo hi
      exact result.writes k (by omega) (by left; change k < v 2+18392; omega)
    exact (code.counts.long code.image (args.restored same step) bounds step
      ((same 18 (by decide) rfl).trans tag) large bound (b := b) loaded keep next).prior
      (.ofRestores same) change

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
