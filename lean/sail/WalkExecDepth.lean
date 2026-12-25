import WalkExecRange

/-! Check the shared walk depth against the last suspended reader.
  The scaled word decrement indexes the return table only after
  both the nonzero count and end-of-range tests. -/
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

variable {fs : List Suspended} {f : Suspended} {depth : Nat}

structure PopRegs (v w : Registers) (n : Nat) : Prop where
  index : w 10 = n
  table : w 11 = returnBase v
  wide : w 12 = n * 2^32

private theorem indexValues (op : Alu) (w : Registers) (depth table : Nat) :
    let t := returnIndex op w depth table
    let n := op.addWord (w 10) (2^64-1)
    t 10 = n ∧ t 11 = table ∧ t 12 = op.left n 32 ∧ t 13 = op.signed 32 depth ∧
      t 14 = op.plus table (op.right (op.left n 32) 28) ∧
      ∀ x, Restores w (put t 14 x) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro x k _ quiet
  have free : k ≠ 10 ∧ k ≠ 11 ∧ k ≠ 12 ∧ k ≠ 13 ∧ k ≠ 14 := by simp [volatile] at quiet; omega
  simp only [returnIndex, put, free, ↓reduceIte]

private theorem decrement (small : n < 255) : rv.addWord (n+1) (2^64-1) = n := by
  simp only [rv, addw, sx]
  split <;> omega

private theorem widen (small : n < 255) : rv.left n 32 = n * 2^32 := by
  simp only [rv, slli, Nat.shiftLeft_eq]
  exact Nat.mod_eq_of_lt (by omega)

private theorem depthAddress (small : n < 255) (room : v 2+22576 < 2^64) :
    rv.plus (rv.plus (returnBase v) (rv.right (n * 2^32) 28)) 12 = returnAddress v n+12 := by
  have scale : rv.right (n * 2^32) 28 = 16*n := by
    simp only [rv, Nat.shiftRight_eq_div_pow]
    rw [show n * 2^32 = 16*n * 2^28 by rw [Nat.mul_comm 16, Nat.mul_assoc]]
    exact Nat.mul_div_cancel _ (by decide)
  have ⟨_, hi⟩ := returnAddress.bound (v := v) small
  rw [scale, show rv.plus (returnBase v) (16*n) = returnAddress v n from
    Nat.mod_eq_of_lt (by change returnAddress v n < _; omega)]
  exact Nat.mod_eq_of_lt (by omega)

private theorem afterLoad (h : PopRegs v t n) (x : Nat) : PopRegs v (put t 14 x) n :=
  ⟨h.index, h.table, h.wide⟩

private theorem indexAddress (num : w 10 = n+1) (small : n < 255)
    (room : v 2+22576 < 2^64) :
    let t := returnIndex rv w depth (returnBase v)
    rv.plus (t 14) 12 = returnAddress v n+12 ∧ t 13 = rv.signed 32 depth ∧
      ∀ x, Restores w (put t 14 x) ∧ PopRegs v (put t 14 x) n := by
  obtain ⟨idx, table, wide, read, ptr, kept⟩ := indexValues rv w depth (returnBase v)
  have dec : rv.addWord (w 10) (2^64-1) = n := num.symm ▸ decrement small
  rw [dec, widen small] at wide ptr
  rw [dec] at idx
  refine ⟨?_, read, fun x => ⟨kept x, afterLoad ⟨idx, table, wide⟩ x⟩⟩
  rw [ptr]
  exact depthAddress small room

private theorem depthEq (byte : n < 256) :
    rv.signed 32 depth = n ↔ depth = n := by
  simp only [rv, sx]
  split <;> omega

private theorem testLoaded (t : Registers) (read : t 13 = rv.signed 32 depth) (byte : n < 256) :
    put t 14 n 13 ≠ n ↔ depth ≠ n := by
  rw [put, if_neg (by decide), read]
  exact not_congr (depthEq byte)

theorem Driver.testDepth (d : Driver text domain s v w caller pc m owner (site+220))
    (code : ReturnCode (loadLinked text 0) site) (image : Link.Image text)
    (entry : DequeCaller domain v caller pc) (stack : ReturnStack v m (f::fs))
    (num : w 10 = fs.length+1) :
    ∃ t, Driver text domain s v t caller pc m owner
      (if readLE m 4 (v 2+10548) ≠ f.depth then site+207 else site+228) ∧
      PopRegs v t fs.length := by
  obtain ⟨fuel, hit⟩ := d.hit
  have := entry.low
  have := entry.top
  have := entry.fits 2
  have bound := stack.small
  rw [List.length_cons] at bound
  have small : fs.length < 255 := by omega
  obtain ⟨lo, hi⟩ := returnAddress.bound (v := v) small
  have row : ReturnRow v m fs.length f := (show ReturnRow v m fs.length f ∧ _ from stack.rows).1
  have byte : f.depth < 256 := by rw [← row.depth]; exact read_fits _ _ _
  let depth := readLE m 4 (v 2+10548)
  let t := returnIndex rv w depth (returnBase v)
  obtain ⟨addr, read, saved⟩ := indexAddress (v := v) (depth := depth) num small (by omega)
  have test := testLoaded t read byte
  have step : Link.AtPC text domain s (fuel+8)
      (if depth ≠ f.depth then site+207 else site+228) (put t 14 f.depth) m := by
    apply hit.then_segment image (by decide)
    rw [code.depth, d.args.baseAddress, d.regs.pool, poolBase,
      show rv.plus (v 2+9728) 820 = v 2+10548 from Nat.mod_eq_of_lt (by omega),
      show rv.plus (v 2+8184) 1856 = v 2+10040 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun k a b => entry.stack k (by omega) (by omega)) (rfl : _ = depth) ?_
    refine Link.Reaches.load (fun k a b => entry.stack k (by omega) (by omega)) stack.table ?_
    dsimp only
    rw [addr]
    refine Link.Reaches.load (fun k a b => entry.stack k (by omega) (by omega)) row.depth ?_
    by_cases h : depth ≠ f.depth
    · rw [if_pos h, if_pos (test.mpr h)]
      exact Link.Reaches.tail _ _ _ _
    rw [if_neg h, if_neg (mt test.mp h)]
    exact Link.Reaches.tail _ _ _ _
  exact ⟨_, d.advance step (saved f.depth).1, (saved f.depth).2⟩

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
