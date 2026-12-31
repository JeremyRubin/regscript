import Zstd.Build.ScatterSeek

/-! Execute a positive symbol write, skip any reserved tail positions
    and test the inner repetition counter. -/
namespace RegScript.RV64.SailProof.ZstdOp.Build

open Verifier ZstdFse

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {domain : Nat → Prop} {w t : Registers} {log high symbol fuel : Nat}
  {s : Cpu} {m : RAM} {freq : List Int} {cap left : Nat} {slots : List Nat}

private theorem write_keeps (h : Frame domain w log freq) (data : Frequencies w m freq)
    {p : Nat} (inside : p < 2^log) :
    Frequencies w (storeLE m 1 (sym w p) symbol) freq := by
  intro i f head
  have := (List.getElem?_eq_some_iff.mp head).choose
  have := h.separate
  refine (read_same _ _ ?_).trans (data i f head)
  intro j lo hi
  exact store_outside _ _ _ _ _ (by unfold sym; omega)

private theorem ScatterState.write (reg : ScatterState w t log high symbol)
    (hit : Link.AtPC text domain s fuel (ZstdPC.buildFse+44) t m) (h : Frame domain w log freq)
    (small : symbol < 53) (inside : t 17 < 2^log) :
    ∃ r, Link.AtPC text domain s (fuel+3) (ZstdPC.buildFse+47) r
        (storeLE m 1 (sym w (t 17)) symbol) ∧
      ScatterState w r log high symbol ∧ r 7 = t 7 ∧ r 28 = t 28 ∧ r 17 = t 17 := by
  have := h.limit
  have := h.dest
  have off : rv.left (t 17) 2 = 4 * t 17 := by
    change slli _ _ = _
    rw [slli, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
    omega
  let r := put (put t 29 (4 * t 17)) 29 (w 10 + 4 * t 17)
  refine ⟨r, ?_, reg.keep ?_, rfl, rfl, rfl⟩
  · apply hit.then_segment verifier_image (k := 3) (by decide)
    rw [← Verifier.code, zstd_build_scatter.write, off, reg.table, reg.index]
    dsimp only
    rw [show rv.plus (w 10) (4 * t 17) = w 10 + 4 * t 17 from Nat.mod_eq_of_lt (by omega),
      show rv.plus (w 10 + 4 * t 17) 2 = sym w (t 17) from Nat.mod_eq_of_lt (by omega)]
    exact Link.Reaches.store (show rv.byte symbol = symbol from Nat.mod_eq_of_lt (by omega))
      (Link.Reaches.tail _ _ _ _)
  · intro i away
    simp at away
    simp only [r, put, away, ↓reduceIte]

private theorem ScatterState.increment (reg : ScatterState w t log high symbol)
    (hit : Link.AtPC text domain s fuel (ZstdPC.buildFse+50) t m) (small : t 28 < 512) :
    ScatterState w (put t 28 (t 28+1)) log high symbol ∧
      Link.AtPC text domain s (fuel+2) (if t 28+1 ≠ t 7 then ZstdPC.buildFse+44 else ZstdPC.buildFse+52)
        (put t 28 (t 28+1)) m := by
  refine ⟨reg.keep ?_, ?_⟩
  · intro i away
    simp at away
    rw [put, if_neg (by omega)]
  have step := zstd_build_scatter.increment rv t
  have inc : rv.addWord (t 28) 1 = t 28+1 := by
    change addw _ _ = _
    rw [addw, Nat.mod_eq_of_lt (by omega), sx, if_pos (by omega)]
  rw [inc] at step
  by_cases more : t 28+1 ≠ t 7
  · rw [if_pos more] at step ⊢
    exact hit.then_tail verifier_image (by decide) step
  rw [if_neg more] at step ⊢
  exact hit.then_tail verifier_image (by decide) step

theorem ScatterState.copy (reg : ScatterState w t log high symbol)
    (hit : Link.AtPC text domain s fuel (ZstdPC.buildFse+44) t m) (h : Frame domain w log freq)
    (data : Frequencies w m freq) (small : symbol < 53) (counter : t 28 < 512)
    (limit : high ≤ 2^log) (below : t 17 < high)
    (order : walk log high (t 17) (left+1) cap = some slots) :
    ∃ k u rem rest, k + 3*rem ≤ 5+3*cap ∧ slots = t 17 :: rest ∧
      Link.AtPC text domain s (fuel+k) (if t 28+1 ≠ t 7 then ZstdPC.buildFse+44 else ZstdPC.buildFse+52)
        u (storeLE m 1 (sym w (t 17)) symbol) ∧
      Frequencies w (storeLE m 1 (sym w (t 17)) symbol) freq ∧
      ScatterState w u log high symbol ∧ u 7 = t 7 ∧ u 28 = t 28+1 ∧
      u 17 < high ∧ walk log high (u 17) left rem = some rest := by
  cases cap with
  | zero => simp [walk] at order
  | succ cap =>
    rw [walk, if_pos below, if_neg (Nat.succ_ne_zero left)] at order
    obtain ⟨rest, tail, eq⟩ := Option.map_eq_some_iff.mp order
    have inside := Nat.lt_of_lt_of_le below limit
    obtain ⟨r, wrote, again, count, rep, pos⟩ := reg.write hit h small inside
    rw [← pos] at tail
    obtain ⟨k, v, rem, bound, step, state, same, same', lower, order'⟩ :=
      again.seek wrote h (by rw [pos]; exact inside) tail
    have idx := same'.trans rep
    obtain ⟨post, next⟩ := state.increment step (by rw [idx]; exact counter)
    rw [idx, same, count] at next
    refine ⟨3+k+2, put v 28 (t 28+1), rem, rest, by omega, eq.symm, ?_, write_keeps h data inside,
      ?_, ?_, ?_, ?_, ?_⟩
    · rw [← Nat.add_assoc, ← Nat.add_assoc]
      exact next
    · rw [idx] at post
      exact post
    · exact same.trans count
    · rfl
    · exact lower
    · exact order'

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Build
