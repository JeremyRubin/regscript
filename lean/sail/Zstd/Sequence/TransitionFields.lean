import VerifierFetch
import Zstd.Sequence.TransitionFieldsRun
import Zstd.Sequence.TransitionFieldsVerifier
import Zstd.Sequence.StatesBits

/-! A fresh window starts at the remaining cursor. When reusing the
old word, the cursor is the original bit count minus the extra fields.
Both paths yield the same three backward reads. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block

open Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {domain : Nat → Prop} {s : Cpu} {w : Registers} {m : RAM} {input : ByteArray}
  {fuel left used width base n ll off ml llBase offBase mlBase : Nat}

theorem zstdTransitionReuse (hit : Link.AtPC text domain s fuel (ZstdPC.block+1100) w m)
    (small : w 1 < 2^31) (word : w 28 = window input left used)
    (shift : w 6 = width) (bound : width < 64) :
    ∃ r, r 6 = window input left (used+width) ∧ r 31 = w 1 ∧
      (∀ i, i ∉ [6,31] → r i = w i) ∧
      Link.AtPC text domain s (fuel+3) (ZstdPC.block+1123) r m := by
  refine ⟨transitionReuse rv w,?_,Nat.mod_eq_of_lt (show w 1 < 2^64 by omega),?_,
    hit.then_tail verifier_image (by decide) (zstd_sequence_transition_fields.reuse rv w)⟩
  · change rv.left (w 28) (w 6 % 64) = _
    rw [word,shift,window.advance input left used bound]
  intro i free
  simp at free
  simp only [transitionReuse,put,free,↓reduceIte]

theorem zstdTransitionAlign (hit : Link.AtPC text domain s fuel (ZstdPC.block+1119) w m)
    (pos : w 1 = left) (small : left < 2^31)
    (word : w 6 = readLE m (min n 8) (base+(n-8)) * 256^(8-n))
    (bytes : ∀ i, i < input.size → (m (base + i)).toNat = Zstd.byteAt input i)
    (count : (left+7)/8 = n) (bound : n ≤ input.size) :
    ∃ r, r 6 = window input left 0 ∧ r 31 = w 1 ∧
      (∀ i, i ∉ [6,7,31] → r i = w i) ∧
      Link.AtPC text domain s (fuel+4) (ZstdPC.block+1123) r m := by
  refine ⟨transitionAlign rv w,?_,Nat.mod_eq_of_lt (show w 1 < 2^64 by omega),?_,
    hit.then_tail verifier_image (by decide) (zstd_sequence_transition_fields.align rv w)⟩
  · change rv.left (w 6) (rv.mask (rv.subWord 0 (w 1)) 7 % 64) = _
    rw [word,pos]
    exact window.loaded bytes count bound (by omega) rfl
  intro i free
  simp at free
  simp only [transitionAlign,put,free,↓reduceIte]

private theorem index_eq (input : ByteArray) (b : base < 2^16)
    (fits : used+width ≤ 57) (ok : used+width ≤ left) :
    transitionIndex rv (window input left used) width base =
      base + Zstd.bitRead input (left-(used+width)) width := by
  have inv : width ^^^ (2^64-1) = 2^64-1-width := by
    have eq := congrArg BitVec.toNat (BitVec.xor_allOnes (x := BitVec.ofNat 64 width))
    simpa only [BitVec.toNat_xor, BitVec.toNat_allOnes, BitVec.toNat_not, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : width < 2^64)] using eq
  have shift : rv.xor width (2^64-1) % 64 = rv.subWord 63 width % 64 := by
    rw [wordDifference (by omega) (by decide)]
    change (width ^^^ (2^64-1)) % 64 = _
    rw [inv]
    omega
  have cap : 2^width ≤ 2^57 := Nat.pow_le_pow_right (by decide) (by omega)
  have := Zstd.bitRead_bound input (left-(used+width)) width
  rw [transitionIndex,shift,window.read input fits ok]
  change add _ _ = _
  unfold add
  omega

theorem zstdTransitionFields (hit : Link.AtPC text domain s fuel (ZstdPC.block+1123) w m)
    (stack : w 2+88 < 2^64)
    (llAddr : w 15 < 2^64) (llRow : Mapped domain 2 (w 15)) (llRead : readLE m 2 (w 15) = llBase)
    (offAddr : w 12 < 2^64) (offRow : Mapped domain 2 (w 12)) (offRead : readLE m 2 (w 12) = offBase)
    (mlAddr : w 14 < 2^64) (mlRow : Mapped domain 2 (w 14)) (mlRead : readLE m 2 (w 14) = mlBase)
    (word : w 6 = window input left used) (cursor : w 31 = left-used)
    (small : w 31 < 2^31) (step : w 11 = ll+off+ml)
    (lit : w 5 = ll) (offset : w 17 = off) (mat : w 16 = ml)
    (fits : used+ll+ml+off ≤ 57) (enough : used+ll+ml+off ≤ left) :
    let l := llBase + Zstd.bitRead input (w 31-ll) ll
    let d := mlBase + Zstd.bitRead input (w 31-(ll+ml)) ml
    let o := offBase + Zstd.bitRead input (w 31-(ll+ml+off)) off
    ∃ r, r 15 = l ∧ r 14 = d ∧ r 12 = o ∧ r 31 = w 31-(ll+ml+off) ∧
      (∀ i, i ∉ [5,6,7,12,14,15,16,17,28,31] → r i = w i) ∧
      Link.AtPC text domain s (fuel+21) (ZstdPC.block+1144) r (transitionRAM m (w 2) l o d) := by
  have lBound : llBase < 2^16 := llRead ▸ read_fits m 2 _
  have dBound : mlBase < 2^16 := mlRead ▸ read_fits m 2 _
  have oBound : offBase < 2^16 := offRead ▸ read_fits m 2 _
  obtain ⟨l,d,o,pos,same⟩ := transitionRegs.values rv w llBase offBase mlBase
  rw [word,lit,index_eq input lBound (by omega) (by omega),show left-(used+ll) = w 31-ll by omega] at l
  rw [word,lit,mat,window.advance input left used (by omega),
    index_eq input dBound (by omega) (by omega),show left-(used+ll+ml) = w 31-(ll+ml) by omega] at d
  rw [word,lit,mat,offset,window.advance input left used (by omega),
    window.advance input left (used+ll) (by omega),
    index_eq input oBound fits enough,show left-(used+ll+ml+off) = w 31-(ll+ml+off) by omega] at o
  rw [step,wordDifference (by omega) small,show ll+off+ml = ll+ml+off by omega] at pos
  have run := zstd_sequence_transition_fields.run verifier_image hit stack
    llAddr llRow llRead offAddr offRow offRead mlAddr mlRow mlRead
  dsimp only at run
  rw [l,d,o] at run
  exact ⟨transitionRegs rv w llBase offBase mlBase,l,d,o,pos,same,run⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block
