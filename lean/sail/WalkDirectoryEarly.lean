import WalkDirectoryReturn

/-! On either early outcome the status comparison produces the return
  bit. Follow both stack adjustments, all thirteen reloads and ret. -/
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

variable {caller : Registers} {pc : Nat} {result : Wire.PreflightResult}

private theorem bitValue (n : Nat) (value : n = statusCode result) (early : result ≠ .complete) :
    rv.ltU (rv.plus n (2^64-2)) 1 = (if result = .marker then 1 else 0) := by
  subst n
  cases result <;> first | contradiction | decide

private theorem markerValue (op : Alu) (w : Registers) :
    markerBit op w 10 = op.ltU (op.plus (w 10) (2^64-2)) 1 := rfl

theorem DequeExit.earlyReturn (code : DequeExit (loadLinked text 0) site)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (site+59) r m)
    (frame : DequeFrame domain v r caller pc m) (status : r 10 = statusCode result)
    (early : result ≠ .complete) :
    ∃ t, Preserved caller t ∧ t 10 = (if result = .marker then 1 else 0) ∧
      Link.AtPC text domain s (fuel+3+3+15) pc t m := by
  have first := hit.then_tail image (by decide) (code.early rv r)
  have saved : Preserved r (markerBit rv r) :=
    (Preserved.put_reg r 10 _ rfl).trans (Preserved.put_reg _ 10 _ rfl)
  have steady : Steady r (markerBit rv r) := fun i _ quiet _ _ _ _ _ => saved i quiet
  obtain ⟨t, abi, bit, done⟩ := code.finish image first (frame.steady steady)
  exact ⟨t, abi, bit.trans ((markerValue rv r).trans (bitValue _ status early)), done⟩

theorem Scanned.earlyReturn (out : Scanned text domain s v r m site n dir)
    (code : DequeExit (loadLinked text 0) site)
    (image : Link.Image text) (args : TableArgs domain v r)
    (frame : DequeFrame domain v r caller pc m) (small : n ≤ 255)
    (early : classification dir ≠ .complete) :
    ∃ cost t z, Preserved caller t ∧ t 10 = (if classification dir = .marker then 1 else 0) ∧
      Link.AtPC text domain s cost pc t z ∧ RowChanges v 0 n z (installed v m) := by
  obtain ⟨_, _, _, hit, steady, changes, status, _⟩ := out
  have exit : exitPC (site+33) (classification dir) = site+59 := by
    cases result : classification dir <;> first | rfl | exact (early result).elim
  rw [exit] at hit
  obtain ⟨_, abi, bit, done⟩ := code.earlyReturn image hit
    (frame.preflight args changes small steady) status early
  exact ⟨_, _, _, abi, bit, done, changes⟩

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
