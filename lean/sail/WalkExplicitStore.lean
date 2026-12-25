import WalkExplicitQuota

/-! Six 32-bit words per declared bank. The array flag also sets a
  sticky byte for later initialization of the workspace. -/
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

def bankSlot (v : Registers) (i : Nat) := v 2+8184+24 * i

def bankRecord (v : Registers) (m : RAM) (i used cap base : Nat) : RAM :=
  let p := bankSlot v i
  let a := storeLE m 4 p used
  let a := storeLE a 4 (p+4) cap
  let a := storeLE a 4 (p+8) 0
  let a := storeLE a 4 (p+12) (if 2048 ≤ base then cap else 0)
  let a := storeLE a 4 (p+16) (widthOf base)
  storeLE a 4 (p+20) (strideOf base)

def placedRAM (v : Registers) (m : RAM) (i used cap base : Nat) : RAM :=
  let a := bankRecord v m i used cap base
  if 2048 ≤ base then storeLE a 1 (v 2+9720) 1 else a

private theorem initialWord (base : Nat) (fits : cap ≤ 520000) :
    rv.mask (arrayMask base) cap = if 2048 ≤ base then cap else 0 := by
  unfold arrayMask
  split
  · change (2^64-1) &&& cap = cap
    rw [Nat.and_comm, Nat.and_two_pow_sub_one_of_lt_two_pow (by omega)]
  exact Nat.zero_and _

private theorem widthWord (ok : validWord base) :
    rv.plus (layoutWord base) (rv.mask (variableMask base) (2^64-520)) = widthOf base := by
  unfold variableMask widthOf
  unfold validWord at ok
  split
  · rw [show rv.mask 0 (2^64-520) = 0 by decide]
    exact Nat.mod_eq_of_lt (by omega)
  rw [show rv.mask (2^64-1) (2^64-520) = 2^64-520 by decide]
  simp only [rv, add]; omega

private theorem arrayTest (small : base < 4096) :
    rv.shift base 11 = 0 ↔ base < 2048 := by
  simp only [rv, srlw, sx, Nat.shiftRight_eq_div_pow, show 2^(11%32) = 2048 by decide]
  split <;> omega

private theorem slotOffsets (regs : BankRegs v w i left)
    (bounds : FieldBounds domain v origin len) (small : i < 64) :
    rv.plus (w 23) (2^64-12) = bankSlot v i ∧ rv.plus (w 23) (2^64-8) = bankSlot v i+4 ∧
      rv.plus (w 23) (2^64-4) = bankSlot v i+8 ∧ rv.plus (w 23) 0 = bankSlot v i+12 ∧
      rv.plus (w 23) 4 = bankSlot v i+16 ∧ rv.plus (w 23) 8 = bankSlot v i+20 := by
  have := bounds.room
  simp only [regs.slot, rv, add, bankSlot]
  omega

private theorem storedRegs (op : Alu) (w : Registers) :
    let t := placedRegs op w
    Restores w t ∧ t 10 = op.shift (w 10) 11 ∧ t 11 = op.mask (w 11) (w 14) ∧
      t 12 = op.plus (w 12) (op.mask (w 16) (2^64-520)) ∧ t 13 = w 13 ∧ t 14 = w 14 := by
  refine ⟨?_, rfl, rfl, rfl, rfl, rfl⟩
  intro k _ quiet
  have free : k ≠ 10 ∧ k ≠ 11 ∧ k ≠ 12 ∧ k ≠ 16 := by simp [volatile] at quiet; omega
  simp only [placedRegs, put, free, ↓reduceIte]

theorem BankPlacement.record (code : BankPlacement (loadLinked text 0) site)
    (image : Link.Image text) (bounds : FieldBounds domain v origin len)
    (hit : Link.AtPC text domain s fuel (site-203) w m) (regs : BankRegs v w i left)
    (small : i < 64) (raw : base < 4096) (ok : validWord base)
    (priced : PricedBank w base used cap) (fits : used+cap*strideOf base ≤ 520000) :
    ∃ t, Link.AtPC text domain s (fuel+11) (if base < 2048 then site-269 else site-192) t
        (bankRecord v m i used cap base) ∧ Restores w t ∧
      t 13 = strideOf base ∧ t 14 = cap := by
  obtain ⟨same, test, count, width, stride, size⟩ := storedRegs rv w
  obtain ⟨p, p4, p8, p12, p16, p20⟩ := slotOffsets regs bounds small
  have capFits := capBound ok fits
  have := ok.width
  have := ok.stride
  have low (n : Nat) (h : n ≤ 520000) : rv.low n = n := Nat.mod_eq_of_lt (by omega)
  refine ⟨_, ?_, same, stride.trans priced.stride, size.trans priced.capacity⟩
  apply hit.then_segment image (by decide)
  rw [code.stores]
  dsimp only
  simp only [p, p4, p8, p12, p16, p20, test, count, width, priced.raw, priced.array,
    priced.capacity, priced.value, priced.offset, priced.mask, priced.stride,
    initialWord _ capFits, widthWord ok, arrayTest raw]
  refine Link.Reaches.store (low used (by omega)) ?_
  refine Link.Reaches.store (low cap capFits) ?_
  refine Link.Reaches.store (show rv.low 0 = 0 from rfl) ?_
  refine Link.Reaches.store (low (if 2048 ≤ base then cap else 0) (by split <;> omega)) ?_
  refine Link.Reaches.store (low (widthOf base) (by omega)) ?_
  refine Link.Reaches.store (low (strideOf base) (by omega)) ?_
  split <;> exact Link.Reaches.tail _ _ _ _

theorem BankPlacement.place (code : BankPlacement (loadLinked text 0) site)
    (image : Link.Image text) (args : TableArgs domain v w) (bounds : FieldBounds domain v origin len)
    (hit : Link.AtPC text domain s fuel (site-203) w m) (regs : BankRegs v w i left)
    (small : i < 64) (raw : base < 4096) (ok : validWord base)
    (priced : PricedBank w base used cap) (fits : used+cap*strideOf base ≤ 520000) :
    ∃ steps t, Link.AtPC text domain s steps (site-269) t (placedRAM v m i used cap base) ∧
      Restores w t ∧ t 13 = strideOf base ∧ t 14 = cap := by
  obtain ⟨t, next, same, stride, size⟩ := code.record image bounds hit regs small raw ok priced fits
  unfold placedRAM
  dsimp only
  split at next
  · rename_i deque
    rw [if_neg (by omega)]
    exact ⟨_, _, next, same, stride, size⟩
  rename_i array
  rw [if_pos (by omega)]
  have := bounds.room
  have ptr : rv.plus (t 20) (2^64-8) = v 2+9720 := by
    rw [same 20 (by decide) rfl, args.baseAddress]; simp only [rv, add]; omega
  refine ⟨fuel+11+3, put t 10 (rv.plus 0 1), ?_, ?_, stride, size⟩
  · apply next.then_segment image (k := 3) (by decide)
    rw [code.flag, ptr]
    exact Link.Reaches.store rfl (Link.Reaches.tail _ _ _ _)
  intro k ne quiet
  rw [put, if_neg (show k ≠ 10 by simp [volatile] at quiet; omega)]
  exact same k ne quiet

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
