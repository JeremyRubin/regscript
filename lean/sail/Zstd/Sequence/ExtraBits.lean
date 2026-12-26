import Zstd.Sequence.Widths

/-! The extra fields use the complement of the width as a shift
    count. RV64 masks this to six bits, giving the same two shifts
    as the initial state reader, including at width zero. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {width base left used work : Nat} {input : ByteArray}
  {q : SequenceStart} {u v r : Registers} {a : RAM} {l o d : Zstd.Entry}

theorem rawWindow.align (slots : StateSlots u work a q.input q.tables q.ll q.off q.ml)
    (bounds : q.Bounds) (small : q.left < 2^32) :
    rv.left (rawWindow u a q) (rv.mask (rv.subWord 0 q.left) 7 % 64) =
      window q.input q.left 0 := by
  have := bounds.remaining
  exact window.loaded slots.cursor.bytes rfl (by unfold nextBytes; omega) small rfl

private theorem complement (small : width ≤ 17) :
    rv.xor width (2^64-1) % 64 = rv.subWord 63 width % 64 := by
  rw [wordDifference (by omega) (by decide)]
  have values : ∀ i : Fin 18, (i.val ^^^ (2^64-1)) % 64 = (63 - i.val) % 64 := by
    decide +kernel
  exact values ⟨width,by omega⟩

theorem signedSmall {n : Nat} (small : n < 2^31) : rv.signed 32 n = n :=
  if_pos small

theorem lengthSum (b : base < 2^17) (w : width ≤ 17) :
    base + Zstd.bitRead input (left-(used+width)) width < 2^31 := by
  have max : 2^width ≤ 2^17 := Nat.pow_le_pow_right (by decide) w
  have := Zstd.bitRead_bound input (left-(used+width)) width
  omega

theorem window.extra (input : ByteArray) (b : base < 2^17) (small : width ≤ 17)
    (fits : used+width ≤ 57) (ok : used+width ≤ left) :
    rv.addWord (rv.signed 32 base)
      (rv.right (rv.right (window input left used) 1) (rv.xor width (2^64-1) % 64)) =
      base + Zstd.bitRead input (left-(used+width)) width := by
  rw [signedSmall (by omega),complement small,window.read input fits ok]
  have sum := lengthSum (input := input) (left := left) (used := used) b small
  change addw _ _ = _
  rw [addw,Nat.mod_eq_of_lt (by omega),sx,if_pos sum]

theorem WidthsReady.aligned (fields : WidthsReady u v r work a q l o d)
    (slots : StateSlots u work a q.input q.tables q.ll q.off q.ml)
    (bounds : q.Bounds) (pos : v 31 = q.left) (small : q.left < 2^32) :
    rv.left (r 11) (rv.mask (rv.subWord 0 (r 31)) 7 % 64) = window q.input q.left 0 := by
  rw [fields.word,fields.kept 31 (by decide),pos]
  exact rawWindow.align slots bounds small

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block
