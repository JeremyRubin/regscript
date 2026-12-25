import WalkHeaderLimit

/-! Read the optional contribution and return to the count decoder with
  the original tag. EOF, bad ULEB and excess amounts go to rejection. -/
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

structure HeaderCode (text : List Nat) (site : Nat) : Prop where
  image : Link.Image text
  calls : ∃ word byte, LayoutCalls (loadLinked text 0) site word byte ∧
    Link.Leaf text word ulebBytes ∧ Link.Leaf text byte rsByteBytes
  tag : DeclarationCode (loadLinked text 0) site
  counts : HeaderCountCode (loadLinked text 0) site

def DeclaredRead (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v w : Registers)
    (m : RAM) (site origin len : Nat) (b : Compute.Byte)
    (portion : Option (Option Nat × ReleaseDirectory.Wire)) :=
  ∃ steps t a, Link.AtPC text domain s steps (if portion.isSome then site-303 else site+135) t a ∧
    Restores w t ∧ HeaderWrites v a m ∧
    ∀ amount rest, portion = some (amount,rest) → t 10 = b.val ∧
      FieldReader v a origin len rest ∧ readLE a 4 (v 2+32) = amount.getD (2^32-1)

theorem DeclaredRead.prior (done : DeclaredRead text domain s v t a site origin len b portion)
    (same : Restores w t) (change : HeaderWrites v a m) :
    DeclaredRead text domain s v w m site origin len b portion := by
  obtain ⟨_, _, _, hit, keep, writes, result⟩ := done
  exact ⟨_, _, _, hit, composeSaved same keep, change.trans writes, result⟩

theorem HeaderCode.contribution (code : HeaderCode text site) (args : TableArgs domain v w) (bounds : FieldBounds domain v origin len)
    (input : FieldReader v m origin len xs)
    (hit : Link.AtPC text domain s fuel (site-315) w m)
    (loaded : readLE m 1 (v 2+10560) = b.val) (flag : ¬ b.val < 128) :
    DeclaredRead text domain s v w m site origin len b (declared b xs) := by
  obtain ⟨_, _, calls, uleb, octet⟩ := code.calls
  obtain ⟨_, t, a, step, same, result⟩ :=
    calls.read code.image uleb octet bounds args.sp input (piece := .contribution) hit
  have writes := result.headerWrites (by simp)
  change Link.AtPC _ _ _ _ (if (RegScript.Header.readU32 xs).isSome then _ else _) _ _ at step
  rw [declared, if_neg flag]
  cases parsed : RegScript.Header.readU32 xs with
  | none =>
    rw [parsed] at step
    exact ⟨_, _, _, step, same, writes, by intro _ _ bad; cases bad⟩
  | some pair =>
    obtain ⟨n, rest⟩ := pair
    rw [parsed] at step
    obtain ⟨next, stored⟩ := result.success n rest parsed
    have back := args.restored same step
    obtain ⟨_, check, kept⟩ := code.tag.checkLimit code.image back bounds step stored
    rw [Option.filter_some]
    by_cases ok : n ≤ Compute.blockLimit
    · rw [if_pos (decide_eq_true ok)]
      rw [if_neg (Nat.not_lt.mpr ok)] at check
      have still : readLE a 1 (v 2+10560) = b.val := by
        refine (read_same _ _ ?_).trans loaded
        intro k lo hi
        exact result.writes k (by omega)
          (by change k < v 2+32 ∨ v 2+32+4 ≤ k; omega)
      have done := code.tag.restoreTag code.image (back.restored kept check) bounds check still
      refine ⟨_, _, _, done, composeSaved (composeSaved same kept)
        (fun k _ quiet => Preserved.put_reg _ 10 _ rfl k quiet), writes, ?_⟩
      intro amount suffix eq
      cases eq
      exact ⟨rfl, next, stored⟩
    rw [if_neg (by simpa using ok : ¬ decide (n ≤ Compute.blockLimit) = true)]
    rw [if_pos (Nat.lt_of_not_ge ok)] at check
    exact ⟨_, _, _, check, composeSaved same kept, writes, by intro _ _ bad; cases bad⟩


theorem HeaderCode.declaration (code : HeaderCode text site) (args : TableArgs domain v w) (bounds : FieldBounds domain v origin len)
    (input : FieldReader v m origin len xs)
    (hit : Link.AtPC text domain s fuel (site-320) w m)
    (loaded : readLE m 1 (v 2+10560) = b.val) :
    DeclaredRead text domain s v w m site origin len b (declared b xs) := by
  obtain ⟨t, step, same, value⟩ := code.tag.flag code.image args bounds hit loaded
  have keep : HeaderStore v (sentinelRAM v m) m := sentinelRAM.keep
  have next := keep.keepReader bounds input
  split at step
  · rename_i short
    rw [declared, if_pos short]
    refine ⟨_, _, _, step, same, keep.writes, ?_⟩
    intro amount rest eq
    cases eq
    exact ⟨value, next, read_store _ _ _ _ (by decide)⟩
  · rename_i long
    exact (code.contribution (args.restored same step) bounds next step
      (sentinelRAM.tag loaded) long).prior same keep.writes

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
