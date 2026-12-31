import WalkExecLoad

/-! The execution reader stores the span before its counters. Commute disjoint writes to recover the same
  reader initialization used in the earlier scan. -/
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

def execView (v : Registers) := put v 12 (v 2+10088)

def mainPointers (v : Registers) (m : RAM) :=
  storeLE (storeLE m 8 (v 2+10040) (v 2+18392)) 8 (v 2+10048) (v 2+10560)

def execRAM (v : Registers) (m : RAM) (p n : Nat) :=
  initReader (execView v) (mainPointers v m) p n 0

private theorem overwrite (n dst x k : Nat)
    (outside : k < dst ∨ dst+n ≤ k → a k = m k) :
    storeLE a n dst x k = storeLE m n dst x k := by
  induction n generalizing dst x with
  | zero => exact outside (by omega)
  | succ n ih =>
    simp only [storeLE]
    split
    · rfl
    exact ih _ _ (fun _ => outside (by omega))

private theorem swap (m : RAM) (a p x b q y : Nat) (away : q+b ≤ p) :
    storeLE (storeLE m a p x) b q y = storeLE (storeLE m b q y) a p x := by
  funext k
  by_cases high : p ≤ k
  · rw [store_outside _ b _ _ _ (by omega)]
    exact overwrite _ _ _ _ (fun _ => (store_outside _ _ _ _ _ (by omega)).symm)
  rw [store_outside _ a _ _ _ (by omega)]
  exact overwrite _ _ _ _ (fun _ => store_outside _ _ _ _ _ (by omega))

theorem execRAM.order :
    let a := storeLE (mainPointers v m) 8 (v 2+10088) p
    let a := storeLE (storeLE a 8 (v 2+10096) n) 8 (v 2+10104) 0
    let a := storeLE (storeLE a 4 (v 2+10548) 0) 4 (v 2+10552) 0
    storeLE a 1 (v 2+10556) 0 = execRAM v m p n := by
  dsimp only
  unfold execRAM initReader
  rw [show execView v 12 = v 2+10088 from rfl]
  dsimp only
  symm
  iterate 3 rw [swap _ _ _ _ 8 (v 2+10088) _ (by omega)]
  iterate 3 rw [swap _ _ _ _ 8 (v 2+10088+8) _ (by omega)]
  iterate 3 rw [swap _ _ _ _ 8 (v 2+10088+16) _ (by omega)]

theorem execRAM.keep {k : Nat} (stacks : k < v 2+10040 ∨ v 2+10056 ≤ k)
    (reader : k < v 2+10088 ∨ v 2+10560 ≤ k) :
    execRAM v m p n k = m k := by
  unfold execRAM initReader mainPointers
  rw [show execView v 12 = v 2+10088 from rfl]
  iterate 8 rw [store_outside _ _ _ _ _ (by omega)]

theorem execRAM.empty (data : ExecFields domain v m p n) :
    readLE (execRAM v m p n) 4 (v 2+10032) = 0 :=
  (read_same _ _ (fun k lo hi => execRAM.keep (by omega) (by omega))).trans data.calls

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
