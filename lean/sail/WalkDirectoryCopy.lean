import WalkDirectoryCode

/-! The alias path copies the two adjacent descriptor words together.
  Recover each one from the eight bytes loaded from the previous row. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

open Native.Scan CSource.ReleaseScan

variable {domain : Nat → Prop} {v w t u r : Registers} {site start fuel slot d p addr origin : Nat}
  {m a z : RAM} {wire : List UInt8} {s : Cpu}
  {dir : ReleaseControl.Directory} {bytes text : List Nat}
  {i j n position : Nat} {peak : RoutineDepth.Frames} {body : Nat × List UInt8}
  {rows : List (Nat × List UInt8)} {defs : List ReleaseControl.Routine}

private theorem halves (m : RAM) (p : Nat) :
    readLE m 8 p = readLE m 4 p + 2^32 * readLE m 4 (p+4) := by
  change readLE m 8 p = readLE m 4 p + 2^32 * readLE m 4 (p+1+1+1+1)
  simp only [readLE]
  omega

theorem Peaks.copied {dst : Nat} (old : Peaks slot m peak)
    (word : readLE a 8 (dst+16) = readLE m 8 (slot+16)) : Peaks dst a peak := by
  rw [halves, halves m] at word
  have lower : readLE a 4 (dst+16) < 2^32 := read_fits _ _ _
  have upper : readLE m 4 (slot+16) < 2^32 := read_fits _ _ _
  have left : readLE a 4 (dst+16) = readLE m 4 (slot+16) := by omega
  have right : readLE a 4 (dst+16+4) = readLE m 4 (slot+16+4) := by omega
  exact ⟨left.trans old.repeatCount, right.trans old.branchCount, old.small, old.narrow⟩

theorem DirectoryLoop.inheritPeak (code : DirectoryLoop (loadLinked text 0) site)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (site-12) w m)
    (dest : w 11 = slot+32) (src : Region domain v 8 (slot+16))
    (dst : Region domain v 8 (slot+32+16)) (old : Peaks slot m peak) :
    ∃ t a, Link.AtPC text domain s (fuel+1+2) (site-21) t a ∧ Preserved w t ∧
      PeakWrites (slot+32) a m ∧ Peaks (slot+32) a peak := by
  let word := readLE m 8 (slot+16)
  let a := storeLE m 8 (slot+32+16) word
  have := dst.fits
  have before : rv.plus (slot+32) (2^64-16) = slot+16 := by
    change (slot+32+(2^64-16)) % 2^64 = slot+16
    omega
  have done : Link.AtPC text domain s (fuel+1+2) (site-21) (put w 10 word) a := by
    apply (hit.then_tail image (by decide) (code.alias w)).then_segment image (by decide)
    rw [code.copy, dest, before, show rv.plus (slot+32) 16 = slot+32+16 from
      Nat.mod_eq_of_lt (by omega)]
    exact Link.Reaches.load src.mapped (show readLE m 8 (slot+16) = word from rfl)
      (Link.Reaches.store rfl (Link.Reaches.tail _ _ _ _))
  exact ⟨_, _, done, Preserved.put_reg w 10 word rfl,
    fun i outside => store_outside _ _ _ _ _ outside, old.copied (read_store _ _ _ _ (read_fits _ _ _))⟩

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
