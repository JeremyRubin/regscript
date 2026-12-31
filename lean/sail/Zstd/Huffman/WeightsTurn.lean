import Zstd.Huffman.WeightInitRefill
import Zstd.Huffman.WeightsMemory
import Zstd.Huffman.WeightsTurnVerifier
import Zstd.Sequence.StatesBits

/-! Refill an aligned word and extract the next transition field.
    The other state becomes current. The linked counter always
    advances, including on a transition with a zero-width suffix. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block.Weights

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 250000

variable {domain : Nat → Prop} {w t u v : Registers} {a m b : RAM} {input : ByteArray}
  {table : Zstd.Table} {s : Cpu} {left first second n fuel : Nat} {e : Zstd.Entry}
  {done : List Nat}

private theorem complement {width : Nat} (small : width ≤ 6) :
    rv.xor width (2^64-1) % 64 = rv.subWord 63 width % 64 := by
  rw [wordDifference (by omega) (by decide)]
  have values : ∀ i : Fin 7, (i.val ^^^ (2^64-1)) % 64 = (63 - i.val) % 64 := by
    decide +kernel
  exact values ⟨width,by omega⟩

private theorem turnFields (op : Alu) (u : Registers) :
    let r := suffix op u
    let v := rotate op r
    let word := op.left (u 28) (op.mask (op.subWord 0 (u 5)) 7 % 64)
    let field := op.right (op.right word 1) (op.xor (u 7) (2^64-1) % 64)
    v 5 = op.subWord (u 5) (u 7) ∧ v 6 = op.plus (u 16) 0 ∧
    v 16 = op.plus (op.plus field (u 6)) 0 ∧
    v 11 = op.plus (u 11) 1 ∧ r 15 = u 15 ∧
    ∀ i, i ∉ [5,6,7,11,16,28,29] → v i = u i := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,?_⟩
  intro i free
  simp at free
  simp only [suffix,rotate,put,free,↓reduceIte]

theorem turn (hit : Link.AtPC Verifier.text domain s fuel (ZstdPC.block+713) u m)
    (h : Layout domain w t a input table) (regs : Read w t u input left second n e)
    (bytes : ∀ i, i < input.size → (m (source t input + i)).toNat = Zstd.byteAt input i)
    (size : left ≤ 8 * input.size) (enough : e.bits ≤ left) (small : e.bits ≤ table.log)
    (bound : e.base+2^e.bits ≤ 2^table.log) (other : second < 2^table.log) (room : n < 254) :
    ∃ k v, State w t v input (left-e.bits) second
      (e.base+Zstd.bitRead input (left-e.bits) e.bits) (n+1) ∧
      Link.AtPC Verifier.text domain s k (if n+1 = 254 then ZstdPC.block+502 else ZstdPC.block+704) v m := by
  have := h.capacity
  have := h.depth
  have := h.size
  have := h.short
  have := h.sourceBounds
  have := h.block.range
  have count : (u 5+7)/8 = (left+7)/8 := by rw [regs.remaining]
  obtain ⟨k,r,word,same,ready⟩ := zstdWeightRefill hit regs.limit regs.step count
    (by rw [regs.remaining]; omega) (by rw [regs.data]; omega)
    (by rw [regs.data]; exact fun i lo hi => h.sourceMapped i lo (by omega))
  have code : TurnCode (loadLinked Verifier.text 0) ZstdPC.block := zstd_huffman_weights_turn
  have entered := ready.then_tail verifier_image (by decide) (code.bits _ _)
  obtain ⟨rem,firstIdx,secondIdx,inc,threshold,keep⟩ := turnFields rv r
  rw [regs.data] at word
  rw [same 5 (by decide),regs.remaining,same 7 (by decide),regs.width,
    wordDifference enough (by omega)] at rem
  rw [same 16 (by decide),regs.secondIdx,
    show rv.plus second 0 = second from Nat.mod_eq_of_lt (by omega)] at firstIdx
  rw [same 11 (by decide),regs.index,
    show rv.plus n 1 = n+1 from Nat.mod_eq_of_lt (by omega)] at inc
  rw [same 15 (by decide),regs.cap] at threshold
  have turnStep := code.turn rv (suffix rv r)
  dsimp only at turnStep
  rw [inc,threshold] at turnStep
  have step : Link.AtPC Verifier.text domain s (k+12)
      (if n+1 = 254 then ZstdPC.block+502 else ZstdPC.block+704) (rotate rv (suffix rv r)) m := by
    split <;> rename_i branch
    · rw [if_pos branch] at turnStep
      exact entered.then_tail verifier_image (by decide) turnStep
    rw [if_neg branch] at turnStep
    exact entered.then_tail verifier_image (by decide) turnStep
  have next := Zstd.bitRead_bound input (left-e.bits) e.bits
  rw [same 7 (by decide),regs.width,same 6 (by decide),regs.base,
    same 5 (by decide),regs.remaining,word,complement (by omega),
    window.loaded bytes rfl (by omega) (by omega) rfl,
    window.read input (by omega) (by omega),Nat.zero_add] at secondIdx
  have value : rv.plus (rv.plus (Zstd.bitRead input (left-e.bits) e.bits) e.base) 0 =
      e.base+Zstd.bitRead input (left-e.bits) e.bits := by
    change add (add _ _) _ = _
    unfold add
    omega
  rw [value] at secondIdx
  refine ⟨_,_,⟨⟨regs.toSaved.keep ?_,?_,rem,secondIdx,inc,?_,?_,?_,?_,?_⟩,firstIdx⟩,step⟩
  · intro i live
    simp [Live] at live
    exact (keep i (by simp [live])).trans (same i (by simp [live]))
  all_goals rw [keep _ (by decide),same _ (by decide)]
  all_goals first | exact regs.data | exact regs.limit | exact regs.table |
    exact regs.dest | exact regs.cap | exact regs.step

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block.Weights
