import WalkSpanScan

/-! Both passes stay below the saved registers. An early scan result
  therefore returns to the original caller even after body resolution. -/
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

variable {caller : Registers} {pc : Nat}

theorem DequeFrame.keepSaved (frame : DequeFrame domain v r caller pc m)
    (same : ∀ k, v 2+20544 ≤ k → a k = m k) : DequeFrame domain v r caller pc a := by
  refine ⟨frame.sp, frame.top, frame.room, frame.link, frame.fixed, ?_⟩
  intro x mem
  obtain ⟨mapped, value⟩ := frame.saved x mem
  exact ⟨mapped, (read_same _ _ (fun k lo _ => same k (by omega))).trans value⟩

theorem SpanWrites.saved (change : SpanWrites v i a m) (k : Nat) (high : v 2+20544 ≤ k) :
    a k = m k :=
  change k (by omega) (by intro j _ lt; unfold row; omega)

theorem SpansScanned.earlyReturn (out : SpansScanned text domain s v r m site program origin addr bytes dir)
    (code : DequeExit (loadLinked text 0) site)
    (image : Link.Image text) (frame : DequeFrame domain v r caller pc m)
    (parsed : ReleaseDirectory.parse program = some (dir,cost))
    (early : classification dir ≠ .complete) :
    ∃ steps t z, Preserved caller t ∧ t 10 = (if classification dir = .marker then 1 else 0) ∧
      Link.AtPC text domain s steps pc t z ∧
      ∃ a b, SpanWrites v 0 a m ∧ SpanChanges v (v 2+8) b a ∧
        RowChanges v 0 dir.routines.length z (installed v b) := by
  obtain ⟨_, _, _, regs, args, change, written, _, scanned⟩ := out
  have ready := ((frame.steady regs).keepSaved change.saved).keepSaved
    (a := _) (fun k high => written k (by omega) (by omega))
  have small := (NanoBase.DirectorySpans.facts parsed).routines
  obtain ⟨_, _, _, abi, bit, hit, rows⟩ := scanned.earlyReturn code image args ready small early
  exact ⟨_, _, _, abi, bit, hit, _, _, change, written, rows⟩

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
