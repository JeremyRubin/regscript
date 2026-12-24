import WalkSpanShort
import WalkSpanReturn

/-! Once the descriptor pass has ruled out a leading alias, a failed
  directory split returns false to the caller of run_deque_program. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

open Native.Scan CSource.ReleaseScan

open NanoBase.DirectorySpans

variable {domain : Nat → Prop} {v w t u r : Registers} {site start fuel slot d p addr origin : Nat}
  {m a z : RAM} {wire : List UInt8} {s : Cpu}
  {dir : ReleaseControl.Directory} {bytes text : List Nat}
  {i j n position : Nat} {peak : RoutineDepth.Frames} {body : Nat × List UInt8}
  {rows : List (Nat × List UInt8)} {defs : List ReleaseControl.Routine}
variable {program : List UInt8} {cost size key value : Nat}
variable {take pos len dest back : Nat}
variable {sizes : List Nat} {spans : List Span} {span last : Span} {prior : Option Span}
variable {plan : Plan}

theorem BodySpans.rejectReturn {caller : Registers} {pc : Nat}
    (code : BodySpans (loadLinked text 0) site take) (exit : DequeExit (loadLinked text 0) site)
    (image : Link.Image text) (leaf : Link.Leaf text take rsTakeBytes)
    (args : TableArgs domain v r) (bounds : SpanBounds domain v origin len)
    (hit : Link.AtPC text domain s fuel (site-66) r m)
    (frame : DequeFrame domain v r caller pc m)
    (count : r 19 = sizes.length) (small : sizes.length ≤ 255)
    (reader : ProgramReader v m origin pos len) (widths : Widths v m 0 sizes)
    (first : sizes.head? ≠ some 0) (bad : split len pos sizes = none) :
    ∃ steps t a, Link.AtPC text domain s steps pc t a ∧
      Preserved caller t ∧ t 10 = 0 ∧ SpanWrites v 0 a m := by
  have positive : sizes.length ≠ 0 := by
    intro empty
    rw [List.length_eq_zero_iff.mp empty] at bad
    cases bad
  obtain ⟨start, index⟩ := code.startLoop image args hit count
  rw [← show spanPC site sizes.length = site-50 from if_neg positive] at start
  obtain ⟨_, _, _, failed, same, zero, change⟩ := code.reject image leaf args bounds
    start index (by omega) reader widths (by intro span impossible; cases impossible)
    (fun _ => first) bad
  obtain ⟨_, saved, bit, done⟩ := exit.finish image failed
    ((frame.steady same).keepSaved change.saved)
  exact ⟨_, _, _, done, saved, bit.trans zero, change⟩

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
