import ZstdFseWire
import RegScript.ZstdEntropy

/-! A rejected field cannot contribute a frequency. The alphabet
    is full, the low field runs past the end of the input, or its
    threshold requires one bit beyond the last byte. -/
namespace RegScript.RV64.SailProof.ZstdOp.Fse

open Zstd

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {domain : Nat → Prop} {input : ByteArray} {base pos : Nat} {w t r : Registers}
  {m a : RAM} {counts : Array Int}

private theorem shortLow (short : t 9 < fieldBytes t) (cursor : BitCursor input base pos t a) :
    forward bitRead input pos (t 19+1).log2 = none := by
  have := cursor.left
  have := cursor.position
  have over : ¬pos + (t 19+1).log2 ≤ input.size * 8 := by
    unfold fieldBytes refillCount at short
    dsimp only at short
    split at short
    · omega
    split at short <;> omega
  rw [forward,guard,if_neg over]
  rfl

private theorem shortExtra (field : FieldReady t a r) (v : ValueInput r)
    (short : ValueShort r) (positive : 0 < t 21) (cursor : BitCursor input base pos t a) :
    let width := (t 19+1).log2
    forward bitRead input pos width = some (valueLow r) ∧
      ZstdFse.threshold (t 19) ≤ valueLow r ∧
      forward bitRead input (pos+width) 1 = none := by
  obtain ⟨low,after⟩ := field.lowWire v cursor
  have rem : r 19 = t 19 := by apply field.kept <;> decide
  have empty : r 9 = 0 := short.2.resolve_right (by rw [field.next]; omega)
  have endPos : pos + r 22 = input.size * 8 := by
    have eq : pos + r 22 + pendingBits r = 8 * (input.size - r 9) := after.position
    rw [empty,short.1.2] at eq
    omega
  dsimp only
  rw [← field.width]
  refine ⟨?_,by rw [← rem]; exact short.1.1,?_⟩
  · rw [forward,guard,if_pos (Nat.le_of_eq endPos),low]
    rfl
  rw [forward,guard,if_neg (by omega : ¬pos + r 22 + 1 ≤ input.size * 8)]
  rfl

theorem ReadFault.wire (fault : ReadFault t a) (h : LoopState domain w m t a (t 13))
    (live : 0 < t 19) (cursor : BitCursor input base pos t a) (len : counts.size = t 13)
    (fuel : Nat) :
    distribution bitRead input (w 14) pos (t 19) counts fuel = none := by
  cases fuel with
  | zero => rfl
  | succ fuel =>
    rw [distribution,if_neg (Nat.ne_of_gt live)]
    by_cases room : counts.size < w 14
    · rw [guard,if_pos room]
      dsimp only
      rcases fault with (full | short) | ⟨r,field,v,short⟩
      · have := h.alphabet
        omega
      · rw [shortLow short cursor]
        rfl
      obtain ⟨low,need,extra⟩ := shortExtra field v short h.pos cursor
      rw [low]
      simp only [bind,Option.bind_some,decide_eq_true need,if_true,extra]
      rfl
    rw [guard,if_neg room]
    rfl

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Fse
