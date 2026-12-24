import WalkHeaderExtended

/-! Execute rs_directory_header, including all failed reads and both
  count encodings, and reach the debit or the common rejection PC. -/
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

theorem HeaderCode.readCounts (code : HeaderCode text site) (args : TableArgs domain v w) (bounds : FieldBounds domain v origin len)
    (input : FieldReader v m origin len xs)
    (hit : Link.AtPC text domain s fuel (site-303) w m)
    (tag : w 10 = b.val) (stored : readLE m 4 (v 2+32) = amount.getD (2^32-1)) :
    HeaderRead text domain s v w m site origin len (Compute.readCounts (b.val%128) amount xs) := by
  obtain ⟨_, step, same, value⟩ := code.counts.choose code.image hit tag
  split at step
  · rename_i short
    exact (code.counts.short code.image (same.args args step) bounds step
      value short stored input).prior same (fun _ _ _ _ _ => rfl)
  exact (code.extended (same.args args step) bounds input step value
    (by omega) (by omega) stored).prior same (fun _ _ _ _ _ => rfl)

theorem HeaderCode.fromTag (code : HeaderCode text site) (args : TableArgs domain v w) (bounds : FieldBounds domain v origin len)
    (input : FieldReader v m origin len xs)
    (hit : Link.AtPC text domain s fuel (site-320) w m)
    (loaded : readLE m 1 (v 2+10560) = b.val) :
    HeaderRead text domain s v w m site origin len (Compute.readHeader (b::xs)) := by
  obtain ⟨_, _, _, step, same, change, success⟩ := code.declaration args bounds input hit loaded
  rw [headerParts]
  cases read : declared b xs with
  | none =>
    rw [read] at step
    exact HeaderRead.reject step (.ofRestores same) change
  | some pair =>
    obtain ⟨amount,rest⟩ := pair
    rw [read] at step
    obtain ⟨tag, next, stored⟩ := success amount rest read
    exact (code.readCounts (args.restored same step) bounds next step (b := b)
      tag stored).prior (.ofRestores same) change

theorem HeaderCode.decode (code : HeaderCode text site) (args : TableArgs domain v w) (bounds : FieldBounds domain v origin len)
    (input : FieldReader v m origin len xs)
    (hit : Link.AtPC text domain s fuel (site-329) w m) :
    HeaderRead text domain s v w m site origin len (Compute.readHeader xs) := by
  obtain ⟨_, _, calls, uleb, octet⟩ := code.calls
  obtain ⟨_, t, a, step, same, result⟩ :=
    calls.read code.image uleb octet bounds args.sp input (piece := .tag) hit
  have change := result.headerWrites (by simp)
  cases xs with
  | nil => exact HeaderRead.reject step (.ofRestores same) change
  | cons b xs =>
    obtain ⟨next, loaded⟩ := result.success b.val xs rfl
    exact (code.fromTag (args.restored same step) bounds next step (b := b)
      loaded).prior (.ofRestores same) change

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
