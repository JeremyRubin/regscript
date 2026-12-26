import Zstd.Paged.LiteralGate
import Link.Memory

/-! A raw visit advances its source pointer. A repeated visit keeps
    the pointer fixed so the next page reads the same byte. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged

open Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {domain : Nat → Prop} {s : Cpu} {m a : RAM} {u v w : Registers}
  {src total tag fuel : Nat}

structure PlainInput (domain : Nat → Prop) (u : Registers) (m : RAM) (src total tag : Nat) : Prop where
  desc : Emit.Descriptor domain (u 9)
  pointer : readLE m 8 (u 9) = src
  kind : readLE m 4 (u 9+8) = tag
  count : readLE m 4 (u 9+12) = total
  plain : tag ≤ 1
  one : u 21 = 1
  live : 0 < u 20
  fits : u 20 ≤ total
  small : total < 2^31
  above : u 9+16 ≤ u 11+u 10
  room : u 11+u 10+u 20 ≤ 2^64
  target : Mapped domain (u 20) (u 11+u 10)
  source : Mapped domain (if tag = 0 then u 20 else 1) src
  raw : tag = 0 → src+u 20 < 2^64 ∧ (u 11+u 10+u 20 ≤ src ∨ src+u 20 ≤ u 11+u 10)

def plainData (u : Registers) (m : RAM) (src tag : Nat) :=
  let dst := u 11+u 10
  if tag = 0 then
    storeLE (Link.moveBytes m dst src (u 20)) 8 (u 9) (src+u 20)
  else Link.fillBytes m dst (m src).toNat (u 20)

def plainRAM (u : Registers) (m : RAM) (src total tag : Nat) :=
  storeLE (plainData u m src tag) 4 (u 9+12) (total-u 20)

theorem plainData.outside (u : Registers) (m : RAM) (src tag i : Nat)
    (ptr : i < u 9 ∨ u 9+8 ≤ i) (out : i < u 11+u 10 ∨ u 11+u 10+u 20 ≤ i) :
    plainData u m src tag i = m i := by
  unfold plainData
  split
  · rw [store_outside _ _ _ _ _ ptr,Link.moveBytes,if_neg (by omega)]
  exact if_neg (by omega)

theorem plainRAM.outside (u : Registers) (m : RAM) (src total tag i : Nat)
    (ptr : i < u 9 ∨ u 9+8 ≤ i) (length : i < u 9+12 ∨ u 9+16 ≤ i)
    (out : i < u 11+u 10 ∨ u 11+u 10+u 20 ≤ i) :
    plainRAM u m src total tag i = m i := by
  rw [plainRAM,store_outside _ _ _ _ _ length]
  exact plainData.outside _ _ _ _ _ ptr out

theorem PlainInput.read (h : PlainInput domain u m src total tag) (i : Nat) (inside : i < u 20) :
    plainRAM u m src total tag (u 11+u 10 + i) = m (src + if tag = 0 then i else 0) := by
  have := h.above
  rw [plainRAM,store_outside _ _ _ _ _ (by omega),plainData]
  split
  · rw [store_outside _ _ _ _ _ (by omega),Link.moveBytes.read i inside]
  rw [Link.fillBytes,if_pos (by omega)]
  simp

theorem PlainInput.sourceAfter (h : PlainInput domain u m src total tag) :
    readLE (plainRAM u m src total tag) 8 (u 9) = src + (if tag = 0 then u 20 else 0) := by
  have := h.above
  have := h.raw
  rw [plainRAM,read_same (other := plainData u m src tag) _ _
    (fun i lo hi => store_outside _ _ _ _ _ (by omega)),plainData]
  split
  · exact read_store _ _ _ _ (by omega)
  exact (read_same _ _ fun i lo hi => if_neg (by omega)).trans h.pointer

theorem PlainInput.countAfter (h : PlainInput domain u m src total tag) :
    readLE (plainRAM u m src total tag) 4 (u 9+12) = total-u 20 := by
  have := h.small
  exact read_store _ _ _ _ (by omega)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged
