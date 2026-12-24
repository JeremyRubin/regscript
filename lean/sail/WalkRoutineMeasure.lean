import WalkRoutineFields
import WalkRoutineStore

/-! Read the live depths and update each descriptor word. Link the RV64
  subtraction to the number of IF frames, including mixed nesting. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

open Native.Scan CSource.ReleaseScan

open CSource.DepthWalk

variable {domain : Nat → Prop} {v w t : Registers} {pc p start d addr : Nat}
  {m a z : RAM} {wire : List UInt8} {st : State} {s : Cpu}
  {dir : ReleaseControl.Directory} {current : Option Nat} {bytes text : List Nat}
variable {site fuel : Nat} {u r : Registers} {result : Wire.PreflightResult}
variable {slot offset here value previous : Nat} {peak : RoutineDepth.Frames}
  {position : Nat}

private theorem Measure.repeats (code : Measure (loadLinked text 0) site)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (site+8) w m)
    (args : MeasureArgs domain v w slot) (input : ScanState v m st)
    (ok : Valid wire.length st) (old : Peaks slot m peak) :
    ∃ cost t a, Link.AtPC text domain s cost (site+12) t a ∧ Preserved w t ∧
      t 10 = loops st.frames ∧ PeakWrites slot a m ∧
      Peaks slot a ⟨max peak.loops (loops st.frames), peak.branches⟩ := by
  let t := put (put w 10 (loops st.frames)) 11 peak.loops
  have bound : loops st.frames ≤ 4 := ok.2.2.2
  obtain ⟨addressEq, mapped⟩ := args.dest 16 (by decide) (by decide)
  have step : Link.AtPC text domain s (fuel+3)
      (if peak.loops ≥ loops st.frames then site+12 else site+11) t m := by
    apply hit.then_segment image (by decide)
    rw [code.repeatCount, args.field 464 (by decide), addressEq]
    refine Link.Reaches.load (args.stack.field (by decide)) input.loops ?_
    refine Link.Reaches.load mapped old.repeatCount ?_
    rw [smallSigned (Nat.le_trans bound (by decide)), smallSigned (Nat.le_trans old.small (by decide))]
    exact comparePeak.reaches t peak.loops (site+11) m
  have abi : Preserved w t :=
    (Preserved.put_reg w 10 _ rfl).trans (Preserved.put_reg _ 11 _ rfl)
  have := args.fields.fits
  obtain ⟨cost, a, done, value, same⟩ := code.storeRepeat.update image step
    (args.kept abi).descriptor rfl (by omega) (by omega) old.repeatCount
  refine ⟨_, _, _, done, abi, rfl, fun i outside => same i (by omega),
    value, ?_, Nat.max_le.mpr ⟨old.small, bound⟩, old.narrow⟩
  exact (read_same _ _ fun i lo hi => same i (by omega)).trans old.branchCount

private theorem Measure.branches (code : Measure (loadLinked text 0) site)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (site+12) w m)
    (args : MeasureArgs domain v w slot) (input : ScanState v m st)
    (ok : Valid wire.length st) (old : Peaks slot m peak) (value : w 10 = loops st.frames) :
    ∃ cost t a, Link.AtPC text domain s cost (site+17) t a ∧ Preserved w t ∧
      t 11 = st.frames.length ∧ PeakWrites slot a m ∧
      Peaks slot a ⟨peak.loops, max peak.branches (ifs st.frames)⟩ := by
  let t := put (put (put w 11 st.frames.length) 12 peak.branches) 10 (ifs st.frames)
  have bound : ifs st.frames ≤ 32 ∧ loops st.frames ≤ 4 := ok.2.2
  have count := count_depth st.frames
  obtain ⟨addressEq, mapped⟩ := args.dest 20 (by decide) (by decide)
  have step : Link.AtPC text domain s (fuel+4)
      (if peak.branches ≥ ifs st.frames then site+17 else site+16) t m := by
    apply hit.then_segment image (by decide)
    rw [code.branchCount, args.field 460 (by decide), addressEq]
    refine Link.Reaches.load (args.stack.field (by decide)) input.depth ?_
    refine Link.Reaches.load mapped old.branchCount ?_
    have sub : rv.subWord st.frames.length (loops st.frames) = ifs st.frames := by
      have eq := Conditional.depthEq bound.1 bound.2
      rw [count_depth st.frames, smallSigned (show st.frames.length ≤ 36 by omega),
        smallSigned (show loops st.frames ≤ 36 by omega)] at eq
      exact eq
    rw [smallSigned (show st.frames.length ≤ 36 by omega),
      smallSigned (Nat.le_trans old.narrow (by decide)), value]
    change Link.Reaches domain (comparePeak (site+16) peak.branches
      (put (put (put w 11 st.frames.length) 12 peak.branches) 10
        (rv.subWord st.frames.length (loops st.frames)))) _ _
    rw [sub]
    exact comparePeak.reaches t peak.branches (site+16) m
  have abi : Preserved w t :=
    ((Preserved.put_reg w 11 _ rfl).trans
      (Preserved.put_reg _ 12 _ rfl)).trans (Preserved.put_reg _ 10 _ rfl)
  have := args.fields.fits
  obtain ⟨cost, a, done, peakValue, same⟩ := code.storeBranch.update image step
    (args.kept abi).descriptor rfl bound.1 (by omega) old.branchCount
  refine ⟨_, _, _, done, abi, rfl, fun i outside => same i (by omega),
    ?_, peakValue, old.small, Nat.max_le.mpr ⟨old.narrow, bound.1⟩⟩
  exact (read_same _ _ fun i lo hi => same i (by omega)).trans old.repeatCount

theorem Measure.observe (code : Measure (loadLinked text 0) site)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (site+8) w m)
    (args : MeasureArgs domain v w slot) (input : ScanState v m st)
    (ok : Valid wire.length st) (old : Peaks slot m peak) :
    ∃ cost t a, Link.AtPC text domain s cost (site+17) t a ∧ Preserved w t ∧
      t 11 = st.frames.length ∧ PeakWrites slot a m ∧ Peaks slot a (record peak st) := by
  obtain ⟨_, _, _, mid, saved, count, left, first⟩ := code.repeats image hit args input ok old
  obtain ⟨_, _, _, done, abi, depth, right, both⟩ := code.branches image mid (args.kept saved)
    (left.state args.fields input ok) ok first count
  exact ⟨_, _, _, done, saved.trans abi, depth, right.trans left, both⟩

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
