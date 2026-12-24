import WalkExecMasks

/-! Give a byte-level postcondition for a pop. Only the call count,
  the reader triple and, on return to main, the masks can change. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

open Native.Scan CSource.ReleaseScan

open CSource.Charge

variable {domain : Nat → Prop} {v w t r u caller : Registers} {s : Cpu} {m a z : RAM}
  {text bytes : List Nat} {site fuel pc addr workspace origin slots width size count : Nat}
  {program : List UInt8} {work : Work} {dir : ReleaseControl.Directory}
variable {p n start owner storage : Nat}

variable {f : Suspended} {fs : List Suspended}

def returnRAM (v : Registers) (m : RAM) (n origin : Nat) (f : Suspended) :=
  resetMasks v (reloadRAM v (popCount v m n) origin f) n

theorem returnRAM.keep {k : Nat} (num : k < v 2+10032 ∨ v 2+10036 ≤ k)
    (masks : n ≠ 0 ∨ k < v 2+10056 ∨ v 2+10060 ≤ k)
    (reader : k < v 2+10088 ∨ v 2+10112 ≤ k) :
    returnRAM v m n origin f k = m k := by
  unfold returnRAM
  rcases masks with live | other
  · rw [resetMasks, if_pos live, reloadRAM.keep reader, popCount.keep num]
  rw [resetMasks.keep other, reloadRAM.keep reader, popCount.keep num]

theorem returnRAM.masks :
    readLE (returnRAM v m n origin f) 4 (v 2+10056) =
      if n ≠ 0 then readLE m 4 (v 2+10056) else 0 := by
  split
  · rename_i live
    exact read_same _ _ (fun k lo hi => returnRAM.keep (by omega) (.inl live) (by omega))
  rename_i last
  rw [returnRAM, resetMasks, if_neg last]
  exact read_store _ _ _ _ (by decide)

structure Resumed (v : Registers) (m : RAM) (origin : Nat) (f : Suspended) : Prop where
  pointer : readLE m 8 (v 2+10088) = origin+f.first
  length : readLE m 8 (v 2+10096) = f.len
  position : readLE m 8 (v 2+10104) = f.pos

theorem ReturnRow.resumed (row : ReturnRow v m n f) (fits : origin+f.first < 2^64) :
    Resumed v (returnRAM v m n origin f) origin f := by
  have len : f.len < 256^4 := by rw [← row.len]; exact read_fits _ _ _
  have pos : f.pos < 256^4 := by rw [← row.pos]; exact read_fits _ _ _
  constructor
  all_goals
    refine (read_same _ _ (fun k lo hi => resetMasks.keep (by omega))).trans ?_
    unfold reloadRAM
  · iterate 2 rw [read_disjoint _ _ _ _ _ _ (by omega)]
    exact read_store _ _ _ _ fits
  · rw [read_disjoint _ _ _ _ _ _ (by omega)]
    exact read_store _ _ _ _ (by omega)
  exact read_store _ _ _ _ (by omega)

theorem ReturnStack.resumed (stack : ReturnStack v m (f::fs)) (origin : Nat) :
    let a := returnRAM v m fs.length origin f
    ReturnStack v a fs ∧ ReturnRow v a fs.length f := by
  obtain ⟨remaining, row⟩ := stack.pop
  have small := stack.small
  rw [List.length_cons] at small
  have bounds := returnAddress.bound (v := v) (n := fs.length) (by omega)
  refine ⟨remaining.keep ?_ ?_, row.keep ?_⟩
  · exact fun k lo hi => (resetMasks.keep (by omega)).trans (reloadRAM.keep (by omega))
  · unfold returnBase
    exact fun k lo hi => (resetMasks.keep (by omega)).trans (reloadRAM.keep (by omega))
  · exact fun k lo hi => (resetMasks.keep (by omega)).trans (reloadRAM.keep (by omega))

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
