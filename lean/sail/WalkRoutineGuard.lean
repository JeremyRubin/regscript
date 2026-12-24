import WalkRoutineFields
import RegScript.NativeScanGuard

/-! A routine stops when both the reader and the frame stack are empty.
  This is the check after recording the two depths. -/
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

abbrev active (st : State) := st.frames.length ≠ 0 ∨ st.pc < st.limit

theorem exhausted (ok : Valid wire.length st) (stop : ¬ active st) :
    st.pc = st.limit ∧ st.frames = [] := by
  have := ok.window.1
  unfold active at stop
  exact ⟨by omega, List.length_eq_zero_iff.mp (by omega)⟩

theorem active.incomplete (live : active st) (g : Grammar) (wire : List UInt8) :
    g.step wire st ≠ .inl .complete := by
  intro done
  obtain ⟨pos, empty⟩ := (g.complete_iff wire st).mp done
  have rest := List.isEmpty_iff.mp empty
  simp [active, rest, pos] at live

theorem RoutineLoop.guard (code : RoutineLoop (loadLinked text 0) site start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (site+17) w m)
    (args : MeasureArgs domain v w slot) (input : ScanState v m st)
    (count : w 11 = st.frames.length) :
    ∃ cost t, Link.AtPC text domain s cost (if active st then site else site-21) t m ∧
      Preserved w t := by
  have check := code.nested w
  by_cases nested : st.frames.length ≠ 0
  · rw [if_pos (show w 11 ≠ 0 by omega)] at check
    rw [if_pos (show active st from .inl nested)]
    exact ⟨_, _, hit.then_tail image (by decide) check, Preserved.refl _⟩
  rw [if_neg (show ¬ w 11 ≠ 0 by omega)] at check
  let t := put (put w 10 st.limit) 11 st.pc
  have abi : Preserved w t :=
    (Preserved.put_reg w 10 _ rfl).trans (Preserved.put_reg _ 11 _ rfl)
  have test : Link.AtPC text domain s (fuel+1+3)
      (if st.pc < st.limit then site else site+21) t m := by
    apply (hit.then_tail image (by decide) check).then_segment image (by decide)
    rw [code.pending, args.field 8 (by decide), args.field 16 (by decide)]
    refine Link.Reaches.load (args.stack.field (by decide)) input.limit ?_
    refine Link.Reaches.load (args.stack.field (by decide)) input.cursor ?_
    split <;> exact Link.Reaches.tail _ _ _ _
  by_cases next : st.pc < st.limit
  · rw [if_pos next] at test
    rw [if_pos (show active st from .inr next)]
    exact ⟨_, _, test, abi⟩
  rw [if_neg next] at test
  rw [if_neg (show ¬active st from fun h => h.elim nested next)]
  exact ⟨_, _, test.then_tail image (by decide) (code.done t), abi⟩

theorem RoutineLoop.stop (code : RoutineLoop (loadLinked text 0) site start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (site+7) w m)
    (one : w 19 = 1) (more : w 21 = 3) (value : w 10 = statusCode result)
    (failed : result ≠ .complete) :
    Link.AtPC text domain s (fuel+1+1+1) (site+59) w m := by
  have other : w 10 ≠ w 21 := by rw [value, more]; cases result <;> decide
  have reject : w 10 ≠ w 19 := by
    rw [value, one]
    cases result <;> first | contradiction | decide
  have first := code.more w
  have final := code.final w
  rw [if_pos other] at first
  rw [if_neg reject] at final
  exact ((hit.then_tail image (by decide) first).then_tail image (by decide) final).then_tail
    image (by decide) (code.early w)

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
