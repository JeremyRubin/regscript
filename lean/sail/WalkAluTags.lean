import WalkAluCheck

/-! Translate the ordinal to the policy selector, preserving the scalar bytes. -/
namespace RegScript.RV64.SailProof.WalkBatch.Grouped

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {domain : Nat → Prop} {v u w : Registers} {pc p len start site byte fuel : Nat}
  {m a : RAM} {s : Cpu} {text : List Nat} {bs : List UInt8} {b x y : UInt8}

variable {e : Nat}

private theorem ordinal {n : Nat} (small : n < 256) :
    (tag n).toNat = if n = 15 then 48 else n := by
  unfold tag
  split
  · rfl
  exact Nat.mod_eq_of_lt small

theorem ExecCode.emitTags (code : ExecCode (loadLinked text 0) site) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (site+56) w a)
    (room : w 2 + 36 < 2^64) (word : w 10 = e) (left : w 12 = lhs e x) (right : w 11 = rhs e y) :
    ∃ n t, Preserved w t ∧ t 10 = e / 256 ∧ t 11 = (tag (rhs e y)).toNat ∧
      Link.AtPC text domain s n (site+63) t
        (storeLE a 1 (w 2+36) (tag (lhs e x)).toNat) := by
  have next : ∃ k u, Preserved w u ∧ u 12 = (tag (lhs e x)).toNat ∧
      u 13 = 15 ∧ u 10 = e ∧ u 11 = rhs e y ∧
      Link.AtPC text domain s k (site+59) u a := by
    have step := code.leftOrdinal w
    have kept := Preserved.put_reg w 13 15 rfl
    rw [ordinal (show lhs e x < 256 by unfold lhs; omega)]
    split at step <;> rename_i h
    · rw [if_neg (by omega)]
      exact ⟨_, _, kept, left, rfl, word, right, hit.then_tail image (by decide) step⟩
    rw [if_pos (by omega)]
    exact ⟨_, _, kept.trans (Preserved.put_reg _ 12 48 rfl), rfl, rfl, word, right,
      (hit.then_tail image (by decide) step).then_tail image (by decide) (code.leftTag _)⟩
  obtain ⟨k, u, saved, l, limit, mode, r, call⟩ := next
  let t := put u 10 (rv.right (u 10) 8)
  have same := saved.trans (Preserved.put_reg u 10 (rv.right (u 10) 8) rfl)
  have op : t 10 = e / 256 := by
    change rv.right (u 10) 8 = _
    rw [mode]; exact Nat.shiftRight_eq_div_pow _ 8
  have tagByte : rv.byte (u 12) = (tag (lhs e x)).toNat := by
    rw [l]; exact Nat.mod_eq_of_lt (UInt8.toNat_lt _)
  have store := code.emit u
  dsimp only at store
  rw [saved 2 rfl, show rv.plus (w 2) 36 = w 2+36 from Nat.mod_eq_of_lt room, tagByte] at store
  rw [ordinal (show rhs e y < 256 by unfold rhs; omega)]
  split at store <;> rename_i compare
  · rw [if_neg (by omega)]
    refine ⟨k+3, t, same, op, r, call.then_segment image (by decide) ?_⟩
    rw [store]
    exact Link.Reaches.store rfl (.tail _ _ _ _)
  rw [if_pos (by omega)]
  have before : Link.AtPC text domain s (k+3) (site+62) t
      (storeLE a 1 (w 2+36) (tag (lhs e x)).toNat) := by
    apply call.then_segment image (by decide)
    rw [store]
    exact Link.Reaches.store rfl (.tail _ _ _ _)
  exact ⟨_, _, same.trans (Preserved.put_reg t 11 48 rfl), op, rfl,
    before.then_tail image (by decide) (code.rightTag _)⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Grouped
