import VerifierFetch
import Zstd.Sequence.ResolveVerifier
import Zstd.Sequence.StatesBits
import Link.Effects

/-! The offset symbol is an exponent. At symbol 17 the leading bit
already has value 2^17, so this sum needs up to eighteen bits. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block

open Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {domain : Nat → Prop} {s : Cpu} {w : Registers} {m : RAM} {input : ByteArray}
  {left off fuel : Nat}

theorem resolveLinked : ResolveCode (loadLinked text 0) ZstdPC.block := zstd_sequence_resolve

def offsetValue (input : ByteArray) (left off : Nat) :=
  2^off + Zstd.bitRead input (left-off) off

theorem offsetValue.bounds (input : ByteArray) (left : Nat) (small : off ≤ 17) :
    0 < offsetValue input left off ∧ offsetValue input left off < 2^18 := by
  have cap : 2^off ≤ 2^17 := Nat.pow_le_pow_right (by decide) small
  have pos : 0 < 2^off := Nat.pow_pos (by decide)
  have := Zstd.bitRead_bound input (left-off) off
  unfold offsetValue
  omega

private theorem resolveValue.eq (symbol : w 10 = off) (word : w 13 = window input left 0)
    (small : off ≤ 17) (enough : off ≤ left) :
    resolveValue rv w 23 = offsetValue input left off := by
  have shifts : ∀ i : Fin 18, sllw 1 i.val = 2 ^ i.val ∧
      (i.val ^^^ (2^64-1)) % 64 = subw 63 i.val % 64 := by decide +kernel
  obtain ⟨power,count⟩ := shifts ⟨off,by omega⟩
  change sllw 1 off = 2^off at power
  change (off ^^^ (2^64-1)) % 64 = subw 63 off % 64 at count
  have read := window.read (used := 0) (width := off) (left := left) input (by omega) (by omega)
  rw [Nat.zero_add] at read
  change addw (sllw 1 (w 10))
    (rv.right (rv.right (w 13) 1) (((w 10) ^^^ (2^64-1)) % 64)) = _
  rw [symbol,word,power,count,show subw 63 off = rv.subWord 63 off from rfl,read]
  have := (offsetValue.bounds input left small).2
  unfold offsetValue at *
  rw [addw,Nat.mod_eq_of_lt (by omega),sx,if_pos (by omega)]

theorem zstdResolveOffset (hit : Link.AtPC text domain s fuel (ZstdPC.block+1144) w m)
    (stack : w 2+48 < 2^64) (symbol : w 10 = off) (word : w 13 = window input left 0)
    (small : off ≤ 17) (enough : off ≤ left) :
    ∃ r, r 23 = offsetValue input left off ∧
      (∀ i, i ∉ [10,11,13,23] → r i = w i) ∧
      Link.AtPC text domain s (fuel+9) (if 3 < r 23 then ZstdPC.block+1162 else ZstdPC.block+1153) r
        (storeLE m 8 (w 2+40) (w 31)) := by
  refine ⟨resolveValue rv w,resolveValue.eq symbol word small enough,?_,?_⟩
  · intro i free
    simp at free
    simp only [resolveValue,put,free,↓reduceIte]
  apply hit.then_segment verifier_image (by decide)
  rw [resolveLinked.offset,show rv.plus (w 2) 40 = w 2+40 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.store rfl ?_
  rw [show resolveValue rv w 10 = 3 from rfl]
  split <;> exact Link.Reaches.tail _ _ _ _

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block
