import WalkExecDepth

/-! Decrement the active count once. Preserve all suspended rows,
  including the one still needed to reload the caller's reader. -/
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

variable {fs : List Suspended} {f : Suspended}

def popCount (v : Registers) (m : RAM) (n : Nat) :=
  storeLE m 4 (v 2+10032) n

theorem popCount.keep {k : Nat} (other : k < v 2+10032 ∨ v 2+10036 ≤ k) :
    popCount v m n k = m k :=
  store_outside _ _ _ _ _ other

theorem ReturnStack.pop (stack : ReturnStack v m (f::fs)) :
    let a := popCount v m fs.length
    ReturnStack v a fs ∧ ReturnRow v a fs.length f := by
  have small := stack.small
  rw [List.length_cons] at small
  have rows := stack.rows
  rw [ReturnRows] at rows
  have bounds := returnAddress.bound (v := v) (n := fs.length) (by omega)
  refine ⟨⟨read_store _ _ _ _ (by omega), (read_same _ _ ?_).trans stack.table, by omega,
    rows.2.keep ?_⟩, rows.1.keep ?_⟩
  · exact fun k lo hi => popCount.keep (by omega)
  · unfold returnBase
    exact fun k lo hi => popCount.keep (by omega)
  · exact fun k lo hi => popCount.keep (by omega)

private theorem slotValues (op : Alu) (w : Registers) :
    let t := returnSlot op w
    Restores w t ∧ t 10 = w 10 ∧ t 11 = op.plus (w 11) (op.left (op.right (w 12) 32) 4) := by
  refine ⟨?_, rfl, rfl⟩
  intro k _ quiet
  have free : k ≠ 11 ∧ k ≠ 12 := by simp [volatile] at quiet; omega
  simp only [returnSlot, put, free, ↓reduceIte]

private theorem slotAddress (small : n < 255) (room : v 2+22576 < 2^64) :
    rv.plus (returnBase v) (rv.left (rv.right (n * 2^32) 32) 4) = returnAddress v n := by
  have offset : rv.right (n * 2^32) 32 = n := by
    simp only [rv, Nat.shiftRight_eq_div_pow]
    exact Nat.mul_div_cancel _ (by decide)
  have scaled : rv.left n 4 = 16*n := by
    simp only [rv, slli, Nat.shiftLeft_eq]
    omega
  rw [offset, scaled]
  have ⟨_, bound⟩ := returnAddress.bound (v := v) small
  exact Nat.mod_eq_of_lt (by change returnAddress v n < _; omega)

theorem Driver.pop (d : Driver text domain s v w caller pc m owner (site+228))
    (code : ReturnCode (loadLinked text 0) site) (image : Link.Image text)
    (regs : PopRegs v w n) (small : n < 255) :
    ∃ t, Driver text domain s v t caller pc (popCount v m n) owner (site+232) ∧
      t 10 = n ∧ t 11 = returnAddress v n := by
  obtain ⟨fuel, hit⟩ := d.hit
  have room : v 2+22576 < 2^64 := d.frame.top.symm ▸ d.frame.room
  obtain ⟨same, idx, addr⟩ := slotValues rv w
  rw [regs.table, regs.wide, slotAddress small room] at addr
  have step : Link.AtPC text domain s (fuel+4) (site+232) (returnSlot rv w) (popCount v m n) := by
    apply hit.then_segment image (by decide)
    rw [code.pop, d.regs.pool, poolBase, regs.index,
      show rv.plus (v 2+8184) 1848 = v 2+10032 from Nat.mod_eq_of_lt (by omega),
      show rv.low n = n from Nat.mod_eq_of_lt (by omega)]
    exact Link.Reaches.store rfl (Link.Reaches.tail _ _ _ _)
  exact ⟨_, d.update step same (fun k lo hi => popCount.keep (by omega)), idx.trans regs.index, addr⟩

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
