import VerifierFetch
import Zstd.Build.ScatterVerifier
import Zstd.Build.Placement

/-! Registers shared by the two placement loops. The signed load
    distinguishes strictly positive counts from 0 and the -1 sentinel. -/
namespace RegScript.RV64.SailProof.ZstdOp.Build

open Verifier Zstd.BuildFse

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 250000

structure ScatterState (w t : Registers) (log high symbol : Nat) : Prop extends Fixed w t log where
  stride : t 5 = ZstdFse.step log
  mask : t 6 = 2^log-1
  bound : t 15 = high
  index : t 16 = symbol

variable {domain : Nat → Prop} {w t u : Registers} {log high symbol fuel : Nat}
  {s : Cpu} {m : RAM} {freq : List Int}

private theorem Fixed.scatterKeep (fixed : Fixed w t log)
    (same : ∀ i, i ∉ [5,6,7,16,17,28,29] → u i = t i) : Fixed w u log := by
  refine ⟨?_, (same 10 (by decide)).trans fixed.table, (same 11 (by decide)).trans fixed.depth,
    (same 12 (by decide)).trans fixed.input, (same 13 (by decide)).trans fixed.count,
    (same 14 (by decide)).trans fixed.size⟩
  intro i quiet
  refine (same i ?_).trans (fixed.kept i quiet)
  simp [volatile] at quiet
  simp
  omega

theorem ScatterState.keep (h : ScatterState w t log high symbol)
    (same : ∀ i, i ∉ [7,17,28,29] → u i = t i) : ScatterState w u log high symbol := by
  refine ⟨h.toFixed.scatterKeep ?_, (same 5 (by decide)).trans h.stride,
    (same 6 (by decide)).trans h.mask, (same 15 (by decide)).trans h.bound,
    (same 16 (by decide)).trans h.index⟩
  intro i free
  apply same
  simp at free ⊢
  omega

private theorem setupValues (op : Alu) (t : Registers) :
    scatterRegs op t 5 = op.plus (op.plus (op.shift (t 14) 3) (op.shift (t 14) 1)) 3 ∧
    scatterRegs op t 6 = op.addWord (t 14) (2^64-1) ∧ scatterRegs op t 15 = t 15 ∧
    scatterRegs op t 16 = op.plus 0 0 ∧ scatterRegs op t 17 = op.plus 0 0 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem setupFixed (op : Alu) (fixed : Fixed w t log) :
    Fixed w (scatterRegs op t) log := by
  apply fixed.scatterKeep
  intro i free
  simp at free
  simp only [scatterRegs, put, free, ↓reduceIte]

private theorem setupStep (lo : 5 ≤ log) (hi : log ≤ 9) :
    rv.plus (rv.plus (rv.shift (2^log) 3) (rv.shift (2^log) 1)) 3 = ZstdFse.step log ∧
    rv.addWord (2^log) (2^64-1) = 2^log-1 := by
  have depth : log = 5 ∨ log = 6 ∨ log = 7 ∨ log = 8 ∨ log = 9 := by omega
  rcases depth with rfl | rfl | rfl | rfl | rfl <;> decide

theorem ScatterState.initial (h : Frame domain w log freq) (fixed : Fixed w t log)
    (bound : t 15 = high) : ScatterState w (scatterRegs rv t) log high 0 ∧
      scatterRegs rv t 17 = 0 := by
  obtain ⟨stride, mask, same, index, pos⟩ := setupValues rv t
  obtain ⟨step, sub⟩ := setupStep h.valid.lo h.valid.hi
  rw [fixed.size] at stride mask
  exact ⟨⟨setupFixed rv fixed, stride.trans step, mask.trans sub, same.trans bound, index⟩, pos⟩

theorem ScatterState.next (reg : ScatterState w t log high symbol)
    (hit : Link.AtPC text domain s fuel (ZstdPC.buildFse+37) t m)
    (h : Frame domain w log freq) (inside : symbol < freq.length) :
    ScatterState w (put t 16 (symbol+1)) log high (symbol+1) ∧
      Link.AtPC text domain s (fuel+2) (if symbol+1 = freq.length then ZstdPC.buildFse+53 else ZstdPC.buildFse+39)
        (put t 16 (symbol+1)) m := by
  have := h.valid.cap
  refine ⟨⟨reg.toFixed.scatterKeep ?_, reg.stride, reg.mask, reg.bound, rfl⟩, ?_⟩
  · intro i free
    simp at free
    rw [put, if_neg (by omega)]
  have step := zstd_build_scatter.next rv t
  rw [reg.index, reg.count, h.count,
    show rv.plus symbol 1 = symbol+1 from Nat.mod_eq_of_lt (by omega)] at step
  dsimp only at step
  by_cases done : symbol+1 = freq.length
  · rw [if_pos done] at step ⊢
    exact hit.then_tail verifier_image (by decide) step
  rw [if_neg done] at step ⊢
  exact hit.then_tail verifier_image (by decide) step

private theorem nonnegativeKey (x : Nat) (small : x < 2^63) :
    rv.signedKey x = 2^63 + x := by
  change x ^^^ 2^63 = _
  have hi := Nat.xor_div_two_pow (a := x) (b := 2^63) (n := 63)
  have lo := Nat.xor_mod_two_pow (a := x) (b := 2^63) (n := 63)
  rw [Nat.div_eq_of_lt small, Nat.div_self (by decide), Nat.zero_xor] at hi
  rw [Nat.mod_eq_of_lt small, Nat.mod_self, Nat.xor_zero] at lo
  omega

private theorem frequencySign {f : Int} (lo : -1 ≤ f) (hi : f ≤ 512) :
    (rv.signedKey 0 ≥ rv.signedKey (rv.signed 16 (encoded f)) ↔ f.toNat = 0) ∧
      (f.toNat ≠ 0 → rv.signed 16 (encoded f) = f.toNat) := by
  by_cases neg : f = -1
  · subst f; decide
  have word : rv.signed 16 (encoded f) = f.toNat := by
    change sx 16 _ = _
    rw [encoded, if_neg neg, sx, if_pos (by omega)]
  rw [word, nonnegativeKey 0 (by decide), nonnegativeKey f.toNat (by omega)]
  exact ⟨by omega, fun _ => rfl⟩

theorem ScatterState.load (reg : ScatterState w t log high symbol)
    (hit : Link.AtPC text domain s fuel (ZstdPC.buildFse+39) t m) (h : Frame domain w log freq)
    (data : Frequencies w m freq) {f : Int} (head : freq[symbol]? = some f) :
    ∃ u, ScatterState w u log high symbol ∧ u 17 = t 17 ∧
      (f.toNat ≠ 0 → u 7 = f.toNat) ∧
      Link.AtPC text domain s (fuel+4) (if f.toNat = 0 then ZstdPC.buildFse+37 else ZstdPC.buildFse+43) u m := by
  have inside := (List.getElem?_eq_some_iff.mp head).choose
  have limits := h.valid.range f (List.mem_of_getElem? head)
  have := h.limit
  have := h.valid.cap
  have := h.src
  obtain ⟨sign,word⟩ := frequencySign limits.1 (by omega)
  let off := rv.left symbol 1
  let p := w 12 + 2 * symbol
  let u := put (put (put t 7 off) 7 p) 7 (rv.signed 16 (encoded f))
  refine ⟨u, reg.keep ?_, rfl, word, ?_⟩
  · intro i free
    simp at free
    simp only [u, put, free, ↓reduceIte]
  have base : rv.plus (w 12) off = p := by
    change add _ (slli symbol 1) = _
    rw [add, slli, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
    unfold p
    omega
  apply hit.then_segment verifier_image (k := 4) (by decide)
  rw [← Verifier.code, zstd_build_scatter.read, reg.index, reg.input]
  dsimp only
  rw [base, show rv.plus p 0 = p from Nat.mod_eq_of_lt (by unfold p; omega)]
  refine Link.Reaches.load (fun i l r => h.input i (by unfold p at l; omega)
    (by unfold p at r; omega)) (data symbol f head) ?_
  simp only [sign]
  split <;> exact Link.Reaches.tail _ _ _ _

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Build
