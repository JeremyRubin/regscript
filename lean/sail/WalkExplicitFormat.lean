import WalkExplicitPlaceCode

/-! The array flag becomes a full-width mask. An unsigned test
  against -1040 then accepts exactly the layout codes 1 through 1040. -/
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
  {base layout raw cap cursors width stride count : Nat}

def layoutWord (base : Nat) := if 2048 ≤ base then base-2048 else base

def arrayMask (base : Nat) := if 2048 ≤ base then 2^64-1 else 0

def validWord (base : Nat) := 0 < layoutWord base ∧ layoutWord base ≤ 1040

instance (base : Nat) : Decidable (validWord base) := by unfold validWord; infer_instance

structure Formatted (t : Registers) (base : Nat) : Prop where
  raw : t 10 = base
  array : t 11 = arrayMask base
  value : t 12 = layoutWord base

theorem signSmall (small : n < 2^31) : rv.signed 32 n = n := if_pos small

private theorem flagWord (base : Nat) :
    rv.subWord 0 (rv.ltU 2047 base) = arrayMask base := by
  change rv.subWord 0 (if 2047 < base then 1 else 0) = _
  unfold arrayMask
  split
  · rw [if_pos (by omega)]; rfl
  rw [if_neg (by omega)]; rfl

private theorem layoutValue (small : base < 4096) :
    rv.addWord base (rv.mask (arrayMask base) (2^64-2048)) = layoutWord base := by
  unfold arrayMask layoutWord
  split
  · rw [show rv.mask (2^64-1) (2^64-2048) = 2^64-2048 by decide]
    simp only [rv, addw, sx]; split <;> omega
  rw [show rv.mask 0 (2^64-2048) = 0 by decide]
  simp only [rv, addw, sx]; split <;> omega

private theorem invalidWord (small : base < 4096) :
    rv.addWord (layoutWord base) (2^64-1041) < 2^64-1040 ↔ ¬validWord base := by
  have bound : layoutWord base < 2048 := by unfold layoutWord; split <;> omega
  simp only [validWord, rv, addw, sx]
  split <;> omega

private theorem formatValues (op : Alu) (w : Registers) (count base : Nat)
    (regs : BankRegs v w i left) :
    let t := formatRegs op w count base
    BankSaved w t ∧ BankRegs v t i left ∧ t 10 = op.signed 32 base ∧
      t 11 = op.subWord 0 (op.ltU 2047 (op.signed 32 base)) ∧
      t 12 = op.addWord (t 10) (op.mask (t 11) (2^64-2048)) ∧
      t 13 = op.addWord (t 12) (2^64-1041) ∧ t 19 = op.plus (op.signed 32 count) (w 19) := by
  refine ⟨?_, ⟨regs.index, regs.remaining, regs.cursorBase, regs.slot, regs.limit, regs.array,
    regs.range, regs.arena⟩, rfl, ?_, rfl, rfl, rfl⟩
  · intro k quiet free
    have scratch : k ≠ 10 ∧ k ≠ 11 ∧ k ≠ 12 ∧ k ≠ 13 := by simp [volatile] at quiet; omega
    simp at free
    simp only [formatRegs, put, scratch, free, ↓reduceIte]
  exact congrArg (fun x => op.subWord 0 (op.ltU x (op.signed 32 base))) regs.array

def cursorRAM (v : Registers) (m : RAM) (n : Nat) := storeLE m 4 (v 2+9736) n

theorem BankPlacement.checkFormat (code : BankPlacement (loadLinked text 0) site)
    (image : Link.Image text) (bounds : FieldBounds domain v origin len)
    (ready : Ready s w (ptr (site-225))) (mem : Covers s m domain)
    (ptr : w 20 = v 2+9728) (regs : BankRegs v w i left)
    (amount : readLE m 4 (v 2+9736) = count) (stored : readLE m 4 (v 2+10560) = base)
    (request : w 19 = cursors) (fits : count+cursors ≤ 255) (small : base < 4096) :
    ∃ t, Link.AtPC text domain s 10 (if validWord base then site-215 else site+135)
        t (cursorRAM v m (count+cursors)) ∧
      BankSaved w t ∧ BankRegs v t i left ∧ Formatted t base := by
  obtain ⟨same, live, raw, mask, value, test, size⟩ := formatValues rv w count base regs
  have := bounds.room
  rw [signSmall (n := base) (by omega)] at raw mask
  rw [flagWord] at mask
  rw [raw, mask, layoutValue small] at value
  rw [value] at test
  rw [signSmall (n := count) (by omega), request,
    show rv.plus count cursors = count+cursors from Nat.mod_eq_of_lt (by omega)] at size
  refine ⟨_, ?_, same, live, raw, mask, value⟩
  apply image.segment (by decide) ready mem
  rw [code.format, ptr,
    show rv.plus (v 2+9728) 832 = v 2+10560 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (v 2+9728) 8 = v 2+9736 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (fun k lo hi => bounds.stack k (by omega) (by omega)) amount ?_
  refine Link.Reaches.load (fun k lo hi => bounds.stack k (by omega) (by omega)) stored ?_
  simp only [size, test, regs.range, invalidWord small]
  refine Link.Reaches.store (show rv.low (count+cursors) = count+cursors from
    Nat.mod_eq_of_lt (by omega)) ?_
  by_cases ok : validWord base <;> simp only [ok, not_true_eq_false, not_false_eq_true,
    ↓reduceIte] <;> exact Link.Reaches.tail _ _ _ _

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
