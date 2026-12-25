import RegScript.RV.Verifier.OperandReader
import RegScript.RVReader

/-! Check the rs_take reader reload after
writing the span length. A failed request leaves memory unchanged.
A null output skips the span stores and still advances the reader. -/
namespace RegScript.RV64.Verifier.Take

open RVReader

set_option maxRecDepth 32768
set_option maxHeartbeats 900000

def output (m : RAM) (dst data pos n : Nat) :=
  if dst = 0 then m else storeLE (storeLE m 8 (dst+8) n) 8 dst (borrowed data pos)

def after (m : RAM) (rd dst data pos n left : Nat) :=
  if n ≤ left then storeLE (output m dst data pos n) 8 (rd+16) (pos+n) else m

variable {m : RAM} {rd dst data pos n left : Nat}

theorem memory (ptr : readLE m 8 rd = data) (size : readLE m 8 (rd+8) = pos+left)
    (idx : readLE m 8 (rd+16) = pos) (separate : dst = 0 ∨ dst+16 ≤ rd ∨ rd+24 ≤ dst) (n : Nat) :
    let es := takeSteps rd dst data pos n left
    consistent es m ∧ applyStores es m = after m rd dst data pos n left := by
  dsimp only [takeSteps, after]
  by_cases good : n ≤ left
  · rw [if_pos good, if_pos good]
    by_cases skip : dst = 0
    · simp [skip, output, consistent, applyStores, idx, size]
    have reload : readLE (storeLE m 8 (dst+8) n) 8 (rd+16) = pos :=
      (read_disjoint _ _ _ _ _ _ (by omega)).trans idx
    simp [skip, output, consistent, applyStores, ptr, size, idx, reload]
  simp [good, consistent, applyStores, size, idx]

theorem outside (m : RAM) (rd dst data pos n left p : Nat)
    (index : p < rd+16 ∨ rd+24 ≤ p) (out : dst = 0 ∨ p < dst ∨ dst+16 ≤ p) :
    after m rd dst data pos n left p = m p := by
  unfold after
  split
  · rw [store_outside _ _ _ _ _ index, output]
    split
    · rfl
    iterate 2 rw [store_outside _ _ _ _ _ (by omega)]
  rfl

theorem cursor (m : RAM) (rd dst data : Nat) (fits : pos+left < 2^64) (ok : n ≤ left) :
    readLE (after m rd dst data pos n left) 8 (rd+16) = pos+n := by
  rw [after, if_pos ok]
  exact read_store _ _ _ _ (by change _ < 2^64; omega)

theorem span (m : RAM) (data : Nat) (fits : pos+left < 2^64) (ok : n ≤ left)
    (out : dst ≠ 0) (separate : dst+16 ≤ rd ∨ rd+24 ≤ dst) :
    let a := after m rd dst data pos n left
    readLE a 8 dst = borrowed data pos ∧ readLE a 8 (dst+8) = n := by
  have word : borrowed data pos < 2^64 := by
    unfold borrowed
    split
    · decide
    exact Nat.mod_lt _ (by decide)
  dsimp only [after, output]
  rw [if_pos ok, if_neg out]
  constructor
  · rw [read_disjoint _ _ _ _ _ _ (by omega)]
    exact read_store _ _ _ _ word
  iterate 2 rw [read_disjoint _ _ _ _ _ _ (by omega)]
  exact read_store _ _ _ _ (by change _ < 2^64; omega)

end RegScript.RV64.Verifier.Take
