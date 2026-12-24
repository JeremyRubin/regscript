import WalkExecDriver

/-! Represent suspended readers in deepest-first order. The last
  of the 255 slots ends at the first saved register on the stack. -/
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

structure Suspended where
  first : Nat
  len : Nat
  pos : Nat
  depth : Nat
  batch : Bool

def returnBase (v : Registers) := v 2+18392
def returnAddress (v : Registers) (n : Nat) := returnBase v + 16*n

structure ReturnRow (v : Registers) (m : RAM) (n : Nat) (f : Suspended) : Prop where
  first : readLE m 4 (returnAddress v n) = f.first
  len : readLE m 4 (returnAddress v n+4) = f.len
  pos : readLE m 4 (returnAddress v n+8) = f.pos
  depth : readLE m 1 (returnAddress v n+12) = f.depth
  batch : readLE m 1 (returnAddress v n+13) = f.batch.toNat

def ReturnRows (v : Registers) (m : RAM) : List Suspended → Prop
  | [] => True
  | f::fs => ReturnRow v m fs.length f ∧ ReturnRows v m fs

structure ReturnStack (v : Registers) (m : RAM) (fs : List Suspended) : Prop where
  count : readLE m 4 (v 2+10032) = fs.length
  table : readLE m 8 (v 2+10040) = returnBase v
  small : fs.length ≤ 255
  rows : ReturnRows v m fs

variable {fs : List Suspended} {f : Suspended}

theorem returnAddress.bound (small : n < 255) :
    v 2+18392 ≤ returnAddress v n ∧ returnAddress v n+16 ≤ v 2+22472 := by
  unfold returnAddress returnBase
  omega

theorem ReturnRow.keep (row : ReturnRow v m n f)
    (same : ∀ k, returnAddress v n ≤ k → k < returnAddress v n+16 → a k = m k) :
    ReturnRow v a n f := by
  refine ⟨(read_same _ _ ?_).trans row.first, (read_same _ _ ?_).trans row.len,
    (read_same _ _ ?_).trans row.pos, (read_same _ _ ?_).trans row.depth,
    (read_same _ _ ?_).trans row.batch⟩
  all_goals exact fun k lo hi => same k (by omega) (by omega)

theorem ReturnRows.keep (rows : ReturnRows v m fs)
    (same : ∀ k, returnBase v ≤ k → k < returnAddress v fs.length → a k = m k) :
    ReturnRows v a fs := by
  unfold returnAddress at same
  induction fs with
  | nil => exact True.intro
  | cons f fs ih =>
    rw [List.length_cons] at same
    rw [ReturnRows] at rows ⊢
    refine ⟨rows.1.keep ?_, ih rows.2 ?_⟩
    · unfold returnAddress; exact fun k lo hi => same k (by omega) (by omega)
    · exact fun k lo hi => same k (by omega) (by omega)

theorem ReturnStack.keep (stack : ReturnStack v m fs)
    (fields : ∀ k, v 2+10032 ≤ k → k < v 2+10048 → a k = m k)
    (rows : ∀ k, returnBase v ≤ k → k < returnAddress v fs.length → a k = m k) :
    ReturnStack v a fs :=
  ⟨(read_same _ _ (fun k lo hi => fields k (by omega) (by omega))).trans stack.count,
    (read_same _ _ (fun k lo hi => fields k (by omega) (by omega))).trans stack.table,
    stack.small, stack.rows.keep rows⟩

theorem execRAM.returns (data : ExecFields domain v m p n)
    (entry : DequeCaller domain v caller pc) : ReturnStack v (execRAM v m p n) [] := by
  have := entry.top
  have := entry.fits 2
  refine ⟨execRAM.empty data, ?_, by decide, True.intro⟩
  rw [execRAM, initReader, show execView v 12 = v 2+10088 from rfl, mainPointers]
  iterate 7 rw [read_disjoint _ _ _ _ _ _ (by omega)]
  exact read_store _ _ _ _ (by omega)

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
