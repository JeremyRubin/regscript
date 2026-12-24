import WalkExplicitStore

/-! The accepted product cannot wrap. Store the next offset, advance
  both indices and branch to the first field read or the count reload. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

open Native.Scan CSource.ReleaseScan

variable {domain : Nat → Prop} {v r w t u caller : Registers} {s : Cpu} {m a z : RAM}
  {text bytes : List Nat} {origin len site fuel pc addr workspace n i j used left : Nat}
  {hdr : Compute.Header} {xs ys tail : ReleaseDirectory.Wire} {program : List UInt8}
  {ids : List UInt8} {banks : List ReleaseDirectory.Bank} {bank : ReleaseDirectory.Bank}
  {base layout raw cap cursors count : Nat}

def offsetRAM (v : Registers) (m : RAM) (used : Nat) :=
  storeLE m 4 (v 2+9732) used

private theorem advanceValues (op : Alu) (w : Registers) (used : Nat) (regs : BankRegs v w i (left+1)) :
    let t := nextBankRegs op w used
    BankSaved w t ∧ t 10 = op.plus (op.signed 32 used) (op.mul (w 14) (w 13)) ∧
      t 18 = op.addWord i 1 ∧ t 21 = op.plus (left+1) (2^64-1) ∧
      t 23 = op.plus (v 2+8196+24 * i) 24 := by
  refine ⟨?_, rfl, ?_, ?_, ?_⟩
  · intro k quiet free
    have scratch : k ≠ 10 ∧ k ≠ 11 := by simp [volatile] at quiet; omega
    simp at free
    simp only [nextBankRegs, put, scratch, free, ↓reduceIte]
  · exact congrArg (fun x => op.addWord x 1) regs.index
  · exact congrArg (fun x => op.plus x (2^64-1)) regs.remaining
  exact congrArg (fun x => op.plus x 24) regs.slot

private theorem advanceRegs (bounds : FieldBounds domain v origin len)
    (regs : BankRegs v w i (left+1)) (small : i+(left+1) ≤ 64)
    (stride : w 13 = strideOf base) (capacity : w 14 = cap)
    (fits : used+cap*strideOf base ≤ 520000) :
    let t := nextBankRegs rv w used
    BankSaved w t ∧ BankRegs v t (i+1) left ∧ rv.low (t 10) = used+cap*strideOf base := by
  obtain ⟨same, size, index, count, ptr⟩ := advanceValues rv w used regs
  have := bounds.room
  rw [stride, capacity, signSmall (n := used) (by omega)] at size
  refine ⟨same, ⟨index.trans ?_, count.trans ?_, regs.cursorBase, ptr.trans ?_, regs.limit,
    regs.array, regs.range, regs.arena⟩, ?_⟩
  · simp only [rv, addw, sx]; split <;> omega
  · simp only [rv, add]; omega
  · simp only [rv, add]; omega
  rw [size]
  simp only [rv, add, mul]
  omega

theorem BankPlacement.next (code : BankPlacement (loadLinked text 0) site)
    (image : Link.Image text) (args : TableArgs domain v w) (bounds : FieldBounds domain v origin len)
    (hit : Link.AtPC text domain s fuel (site-269) w m)
    (regs : BankRegs v w i (left+1)) (small : i+(left+1) ≤ 64)
    (stride : w 13 = strideOf base) (capacity : w 14 = cap)
    (loaded : readLE m 4 (v 2+9732) = used) (fits : used+cap*strideOf base ≤ 520000) :
    ∃ t, Link.AtPC text domain s (fuel+8) (if left = 0 then site-143 else site-261) t
        (offsetRAM v m (used+cap*strideOf base)) ∧
      BankSaved w t ∧ BankRegs v t (i+1) left := by
  obtain ⟨saved, live, size⟩ := advanceRegs bounds regs small stride capacity fits
  have := bounds.room
  refine ⟨_, ?_, saved, live⟩
  apply hit.then_segment image (by decide)
  rw [code.advance, args.baseAddress,
    show rv.plus (v 2+9728) 4 = v 2+9732 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (fun k lo hi => bounds.stack k (by omega) (by omega)) loaded ?_
  dsimp only
  rw [live.remaining]
  refine Link.Reaches.store size ?_
  split <;> exact Link.Reaches.tail _ _ _ _

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
