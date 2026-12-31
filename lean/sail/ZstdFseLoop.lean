import ZstdFseLoopSkip

/-! Store one decoded frequency and run all following zero skips. On a
    continuing path the count at +68 has increased, so even a sequence
    of zero fields cannot cause an unbounded number of header reads. -/
namespace RegScript.RV64.SailProof.ZstdOp.Fse

open Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

/-- All successful paths have the same initial store. Only a zero
    frequency consumes any following two-bit fields. -/
def StoredStep (t : Registers) (a : RAM) (u : Registers) : Prop :=
  ∃ r, StoredFrequency t r ∧ (if t 23 = 1 then SkipRun r (storedFrequency t a) u else u = r)

def StoreFault (t : Registers) (a : RAM) : Prop :=
  t 23 = 1 ∧ ∃ r, StoredFrequency t r ∧ SkipFault r (storedFrequency t a)

variable {domain : Nat → Prop} {s : Cpu} {w t : Registers} {m a : RAM} {fuel : Nat}

theorem LoopState.store (h : LoopState domain w m t a (t 13))
    (hit : Link.AtPC text domain s fuel (ZstdPC.readFse+152) t a)
    (room : t 13 < t 15) (live : 0 < t 19) (value : t 23 ≤ t 19+1) :
    ∃ n pc u, n ≤ 934 ∧ Link.AtPC text domain s (fuel+n) (ZstdPC.readFse+pc) u (storedFrequency t a) ∧
      (((pc = 20 ∨ (pc = 21 ∧ u 11 = 0)) ∧ Fixed w u ∧ StoreFault t a) ∨
        (LoopState domain w m u (storedFrequency t a) (u 13) ∧ t 13 < u 13 ∧
          u 19 + (t 23 - 1 + ZstdFse.tailSlot (t 23)) = t 19 ∧
          u 14 = (if t 23 = 1 then t 14 else t 14+1) ∧
          (t 23 ≠ 1 → u 13 = t 13+1) ∧ StoredStep t a u ∧
          n ≤ 33 * (u 13 - t 13) ∧ pc = if u 19 = 0 then 183 else 68)) := by
  have bounds := h.bounds room live value
  obtain ⟨n, r, small, out, write⟩ := zstd_fse_store.run verifier_image hit bounds
  have state := h.afterStore room out
  have mass := out.mass bounds
  have index := out.index
  have count := out.count
  by_cases zero : t 23 = 1
  · rw [if_pos zero] at write
    have positive : 0 < r 19 := by
      rw [out.remaining, bounds.debit.2.mpr zero, Nat.sub_zero]
      exact live
    obtain ⟨k, pc, u, steps, skip, result⟩ := state.repeatSkip write positive 54 (by omega)
    refine ⟨n+k, pc, u, by omega, ?_, ?_⟩
    · rw [← Nat.add_assoc]; exact skip
    rcases result with bad | ⟨ready, progress, remaining, nonzero, run, cost, exit⟩
    · exact .inl ⟨bad.1, bad.2.1, zero, r, out, bad.2.2⟩
    exact .inr ⟨ready, by omega, by rw [remaining]; exact mass,
      nonzero.trans out.nonzero, by omega, ⟨r, out, by rw [if_pos zero]; exact run⟩,
      by omega, by rw [if_neg (by omega)]; exact exit⟩
  rw [if_neg zero] at write index
  rw [show r 22 = r 13 by omega] at state
  refine ⟨n, (if r 19 = 0 then 183 else 68), r, by omega, ?_,
    .inr ⟨state, by omega, mass, out.nonzero, fun _ => index,
      ⟨r, out, by rw [if_neg zero]⟩, by omega, rfl⟩⟩
  by_cases full : r 19 = 0 <;> simp only [full, ↓reduceIte] at write ⊢ <;> exact write

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Fse
