import ZstdFseLoopStore
import ZstdFseStoreVerifier
import ZstdFseSkip

/-! Each repeat consumes a two-bit skip and advances the symbol count.
    The count cannot cross the alphabet bound on a successful step.
    No path in the skip loop writes memory or changes the remaining mass. -/
namespace RegScript.RV64.SailProof.ZstdOp.Fse

open Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

/-- Preserve every two-bit field, including the terminating skip. The
    last count transfer changes a3 and leaves the reservoir intact. -/
inductive SkipRun : Registers → RAM → Registers → Prop where
  | done {w a t} (out : SkipResult w a t) (last : skipExit w a = 163) :
      SkipRun w a (put t 13 (t 22))
  | more {w a t v} (out : SkipResult w a t) (next : skipExit w a = 166)
      (tail : SkipRun t a v) : SkipRun w a v

/-- A rejected run either exhausts its input or skips past the last
    usable symbol. Each preceding skip of three is retained. -/
inductive SkipFault : Registers → RAM → Prop where
  | bounds {w a} (last : skipExit w a = 20) : SkipFault w a
  | short {w a} (last : skipExit w a = 21) : SkipFault w a
  | more {w a t} (out : SkipResult w a t) (next : skipExit w a = 166)
      (tail : SkipFault t a) : SkipFault w a

variable {domain : Nat → Prop} {s : Cpu} {w t u : Registers} {m a : RAM} {fuel : Nat}

private theorem LoopState.skipInput (h : LoopState domain w m t a (t 22)) :
    SkipInput domain t := by
  have := h.fits
  have := h.cached
  refine ⟨h.one, h.three, Nat.le_trans h.count h.limit, by omega, h.bits,
    by omega, by omega, ?_⟩
  intro _ nonempty _
  exact ⟨fun i lo hi => h.mapped i lo (by omega), by omega⟩

private theorem SkipResult.stable (out : SkipResult t a u) : LoopKept t u := by
  intro i free
  simp at free
  apply out.kept <;> omega

private theorem SkipResult.nonzero (out : SkipResult t a u) : u 14 = t 14 := by
  apply out.kept <;> decide

private theorem SkipResult.remaining (out : SkipResult t a u) : u 19 = t 19 := by
  apply out.kept <;> decide

private theorem LoopState.afterSkip (h : LoopState domain w m t a (t 22))
    (out : SkipResult t a u) (next : SkipReady t u) : LoopState domain w m u a (u 22) := by
  have := next.bound
  have := next.mono
  have := h.nonzero
  have := out.stable 15 (by decide)
  have := out.nonzero
  have := out.remaining
  refine h.transfer out.stable (by omega) (by omega) (by omega) next.ptr next.endPtr
    next.cached next.bits h.keep ?_
  exact fun i lo hi => h.zero i (by omega) hi

/-- A strict increase of s6 gives a decreasing bound on repeated skips.
    The final two instructions copy the count into a3 and return to +68. -/
theorem LoopState.repeatSkip (h : LoopState domain w m t a (t 22))
    (hit : Link.AtPC text domain s fuel (ZstdPC.readFse+166) t a) (live : 0 < t 19)
    (k : Nat) (bound : 53 < t 22+k) :
    ∃ n pc u, n ≤ 17*k+2 ∧ Link.AtPC text domain s (fuel+n) (ZstdPC.readFse+pc) u a ∧
      (((pc = 20 ∨ (pc = 21 ∧ u 11 = 0)) ∧ Fixed w u ∧ SkipFault t a) ∨
        (LoopState domain w m u a (u 13) ∧ t 22 ≤ u 13 ∧
          u 19 = t 19 ∧ u 14 = t 14 ∧ SkipRun t a u ∧ n ≤ 17 * (u 13 - t 22) + 19 ∧ pc = 68)) := by
  induction k generalizing t fuel with
  | zero =>
    have := h.count
    have := h.limit
    omega
  | succ k ih =>
    obtain ⟨u, out, step⟩ := zstdFseSkip hit h.skipInput
    have fixed := h.fixed.afterLoop out.stable
    rcases skipExit_cases t a with reject | short | ok
    · exact ⟨17, _, u, by omega, step, .inl ⟨.inl reject, fixed, .bounds reject⟩⟩
    · exact ⟨17, _, u, by omega, step, .inl ⟨.inr ⟨short, out.reject short⟩, fixed, .short short⟩⟩
    have next := out.success ok
    have state := h.afterSkip out next
    have rem := out.remaining
    have nonzero := out.nonzero
    rcases ok with done | more
    · rw [done] at step
      have := state.count
      have := state.limit
      have latch := zstd_fse_store.advance verifier_image step (by omega)
      rw [if_neg (by omega)] at latch
      exact ⟨19, 68, _, by omega, latch, .inr ⟨state.afterLatch, next.mono, rem,
        nonzero, .done out done, by omega, rfl⟩⟩
    rw [more] at step
    have := out.progress more
    obtain ⟨n, pc, r, fuelBound, tail, result⟩ := ih state step (by omega) (by omega)
    refine ⟨17+n, pc, r, by omega, ?_, ?_⟩
    · rw [← Nat.add_assoc]; exact tail
    rcases result with bad | ⟨post, count, left, nz, run, cost, exit⟩
    · exact .inl ⟨bad.1, bad.2.1, .more out more bad.2.2⟩
    exact .inr ⟨post, by omega, left.trans rem, nz.trans nonzero, .more out more run, by omega, exit⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Fse
