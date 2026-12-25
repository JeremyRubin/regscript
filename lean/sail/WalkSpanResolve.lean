import WalkSpanPlan

/-! Connect a parsed location plan to the physical body loop, including the
  direct branch to the main span when the directory is empty. -/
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

def bodyPC (site : Nat) (plan : Plan) :=
  if (widthsOf plan).length = 0 then site-40 else site-66

theorem BodySpans.resolve (code : BodySpans (loadLinked text 0) site take)
    (image : Link.Image text) (leaf : Link.Leaf text take rsTakeBytes)
    (args : TableArgs domain v r) (parsed : ReleaseLocations.parse program = some (plan,cost))
    (fields : LayoutFields domain v m program origin addr bytes (ReleaseLocations.directory program plan))
    (hit : Link.AtPC text domain s fuel (bodyPC site plan) r m)
    (count : (widthsOf plan).length ≠ 0 → r 19 = (widthsOf plan).length)
    (reader : ProgramReader v m origin (bodyStart plan) program.length)
    (widths : Widths v m 0 (widthsOf plan)) :
    ∃ steps t a, Link.AtPC text domain s steps (site-40) t a ∧ Steady r t ∧ t 9 = r 9 ∧
      ProgramReader v a origin plan.main.start program.length ∧
      Resolved domain v a program origin addr bytes (ReleaseLocations.directory program plan) ∧
      SpanWrites v 0 a m := by
  obtain ⟨parts, length⟩ := planSplit parsed
  unfold bodyPC at hit
  split at hit
  · rename_i empty
    have none := List.length_eq_zero_iff.mp (length.trans empty)
    have start : bodyStart plan = plan.main.start := by
      simp [bodyStart, List.length_eq_zero_iff.mp empty]
    rw [start] at reader
    refine ⟨_, _, _, hit, fun _ _ _ _ _ _ _ _ => rfl, rfl, reader,
      HasSpans.resolve parsed fields ?_, fun _ _ _ => rfl⟩
    intro j span found
    simp [none] at found
  · rename_i positive
    obtain ⟨first, state⟩ := code.startLoop image args hit (count positive)
    rw [← show spanPC site (widthsOf plan).length = site-50 from if_neg positive] at first
    have small := planCount parsed
    obtain ⟨_, _, _, done, kept, len, cursor, data, stored, change⟩ :=
      code.run image leaf args (NanoBase.DirectorySpans.facts (planParse parsed)) fields
        first state (by omega) reader widths (by intro span bad; cases bad) parts
    exact ⟨_, _, _, done, kept, len, cursor, HasSpans.resolve parsed data stored, change⟩

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
