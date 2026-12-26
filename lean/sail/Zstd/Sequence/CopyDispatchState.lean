import Zstd.Sequence.CopyDispatchCode
import Link.Effects

/-! The saved literal length occupies the upper half of the word at
    sp+32. The base comes from Output.base or Output.current, at
    the field offset selected by the distance check. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 350000

structure CopyDispatchInput (domain : Nat → Prop) (w : Registers) (m : RAM)
    (base pos n : Nat) : Prop where
  position : w 10 = pos
  count : w 22 = n
  low : pos < 2^32
  small : n < 2^32
  out : w 8+w 12 < 2^64
  output : Mapped domain 8 (w 8+w 12)
  ptr : readLE m 8 (w 8+w 12) = base
  fits : base+pos < 2^64
  top : w 2+108 < 2^64
  stack : Mapped domain 108 (w 2)

def copyCountRAM (m : RAM) (stack n : Nat) :=
  storeLE m 8 (stack+32) (n * 2^32)

def copyDispatchRAM (m : RAM) (stack n dst : Nat) :=
  storeLE (copyCountRAM m stack n) 8 (stack+24) dst

variable {domain : Nat → Prop} {w : Registers} {m : RAM} {base pos n stack dst i : Nat}

theorem copyDispatchRAM.outside (m : RAM) (stack n dst i : Nat)
    (away : i < stack+24 ∨ stack+40 ≤ i) : copyDispatchRAM m stack n dst i = m i := by
  rw [copyDispatchRAM,store_outside _ _ _ _ _ (by omega),copyCountRAM,
    store_outside _ _ _ _ _ (by omega)]

theorem copyCountRAM.count (m : RAM) (stack : Nat) (small : n < 2^32) :
    readLE (copyCountRAM m stack n) 8 (stack+32) = n * 2^32 :=
  read_store _ _ _ _ (by omega)

theorem copyDispatchRAM.count (m : RAM) (stack dst : Nat) (small : n < 2^32) :
    readLE (copyDispatchRAM m stack n dst) 8 (stack+32) = n * 2^32 := by
  unfold copyDispatchRAM
  exact (read_same _ _ (fun i lo hi => store_outside _ _ _ _ _ (by omega))).trans
    (copyCountRAM.count m stack small)

theorem copyDispatchRAM.destination (m : RAM) (stack n : Nat) (fits : dst < 2^64) :
    readLE (copyDispatchRAM m stack n dst) 8 (stack+24) = dst :=
  read_store _ _ _ _ fits

theorem copyDispatchRAM.source (m : RAM) (stack n dst : Nat) :
    readLE (copyDispatchRAM m stack n dst) 8 (stack+96) = readLE m 8 (stack+96) :=
  read_same _ _ (fun i lo hi => copyDispatchRAM.outside _ _ _ _ i (.inr (by omega)))

theorem copyDispatchRAM.tag (m : RAM) (stack n dst : Nat) :
    readLE (copyDispatchRAM m stack n dst) 4 (stack+104) = readLE m 4 (stack+104) :=
  read_same _ _ (fun i lo hi => copyDispatchRAM.outside _ _ _ _ i (.inr (by omega)))

theorem CopyDispatchInput.values (h : CopyDispatchInput domain w m base pos n) :
    let t := copyEnter rv w base
    t 10 = n * 2^32 ∧ t 12 = base+pos ∧ ∀ i, i ∉ [10,12] → t i = w i := by
  have := h.small
  have := h.low
  refine ⟨?_,?_,?_⟩
  · change slli (w 22) 32 = _
    rw [h.count,slli,Nat.shiftLeft_eq,Nat.mod_eq_of_lt (by omega)]
  · change rv.plus base (slli (w 10) 32 >>> 32) = _
    rw [h.position,slli,Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow,
      show pos * 2^32 % 2^64 / 2^32 = pos by omega]
    exact Nat.mod_eq_of_lt h.fits
  intro i free
  simp at free
  simp only [copyEnter,put,free,↓reduceIte]

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block
