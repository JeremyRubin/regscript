import Zstd.Huffman.NibblesCode
import ZstdFseValueBits

/-! The loop overwrites a prefix of the weight array. Every untouched
    byte, including every pair of source weights, keeps its entry value. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block.Nibbles

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 450000

def weight (m : RAM) (src i : Nat) :=
  let pair := (m (src + i/2)).toNat
  if i%2 = 0 then pair/16 else pair%16

def unpack (t : Registers) (m : RAM) (n : Nat) : RAM := fun p =>
  if t 2+212 ≤ p ∧ p < t 2+212+n then (weight m (t 22) (p-(t 2+212))).toUInt8
  else m p

def steps (i : Nat) := 10 * i+(i+1)/2

structure Layout (domain : Nat → Prop) (t : Registers) (n : Nat) : Prop where
  top : t 2+212+n < 2^64
  target : Mapped domain n (t 2+212)
  bound : t 22+t 23 ≤ 2^64
  source : Mapped domain (t 23) (t 22)
  apart : t 22+t 23 ≤ t 2+212 ∨ t 2+212+n ≤ t 22

structure State (t r : Registers) (n i : Nat) : Prop where
  count : r 11 = n
  index : r 12 = i
  limit : r 15 = n
  dst : r 16 = t 2+212 + i
  bytes : r 21 = (n+1)/2
  keep : ∀ j, j ∉ [5,11,12,15,16,17,21] → r j = t j

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {t r : Registers} {m : RAM}
  {start fuel n i header : Nat}

theorem weight.small (m : RAM) (src i : Nat) : weight m src i < 16 := by
  have := (m (src + i/2)).toNat_lt
  simp only [weight]
  split <;> omega

theorem unpack.read (t : Registers) (m : RAM) (inside : i < n) :
    (unpack t m n (t 2+212 + i)).toNat = weight m (t 22) i := by
  rw [unpack,if_pos (by omega),Nat.add_sub_cancel_left]
  exact Nat.mod_eq_of_lt (Nat.lt_trans (weight.small m (t 22) i) (by decide))

theorem unpack.outside (t : Registers) (m : RAM) (n p : Nat)
    (away : p < t 2+212 ∨ t 2+212+n ≤ p) : unpack t m n p = m p :=
  if_neg (by omega)

theorem unpack.empty (t : Registers) (m : RAM) : unpack t m 0 = m := by
  funext p
  exact outside _ _ _ _ (by omega)

theorem unpack.next (t : Registers) (m : RAM) (i : Nat) :
    unpack t m (i+1) = storeLE (unpack t m i) 1 (t 2+212 + i) (weight m (t 22) i) := by
  funext p
  by_cases eq : p = t 2+212 + i
  · subst p
    rw [unpack,if_pos (by omega),Nat.add_sub_cancel_left]
    simp only [storeLE,if_true]
  rw [store_outside _ _ _ _ _ (by omega)]
  unfold unpack
  split <;> split <;> first | rfl | omega

theorem Layout.load (layout : Layout domain t n) (inside : i < n)
    (enough : (n+1)/2 ≤ t 23) :
    t 22 + i/2 < 2^64 ∧ Mapped domain 1 (t 22 + i/2) ∧
    readLE (unpack t m i) 1 (t 22 + i/2) = (m (t 22 + i/2)).toNat := by
  have := layout.bound
  have := layout.apart
  refine ⟨by omega,fun p lo hi => layout.source p (by omega) (by omega),?_⟩
  rw [readLE,unpack.outside _ _ _ _ (by omega)]
  simp [readLE]


end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block.Nibbles
