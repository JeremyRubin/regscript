import ExecSegmentSelect
import ExecPolicySizeTail

/-! A selector call saves just ra and s0 beneath the reader frame.
  The count passed by address is mutable throughout. -/
namespace RegScript.RV64.SailProof.SegmentOp

open Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {v w t u : Registers} {s : Cpu} {m a c : RAM}
  {text : List Nat} {pc p len start ext byte take fuel site pos k : Nat}
  {bs rest : List UInt8} {b kind : UInt8}

variable {i n j ret : Nat} {route : Route}

def Route.spill (route : Route) (v : Registers) := route.form.base v - 16

def nestedSave (route : Route) (v w : Registers) (m : RAM) :=
  applyStores (Spill.saves w (route.spill v) appendSlots) m

theorem appendSlots.inside : ∀ x ∈ appendSlots, x.2+8 ≤ 16 := by decide

theorem nestedSave.keep {k : Nat} (room : 96 ≤ v 2) (away : k < bottom v ∨ route.form.base v ≤ k) :
    nestedSave route v w m k = m k := by
  apply Spill.untouched_byte
  intro x present
  have := appendSlots.inside x present
  have := route.form.bounds
  unfold Route.spill Form.base bottom at *
  omega

def Held (r w : Registers) : Prop :=
  ∀ k, volatile k = false → k ≠ 2 → k ∉ appendSlots.map Prod.fst → w k = r k

structure Nested (route : Route) (domain : Nat → Prop) (v w : Registers)
    (pc ret : Nat) (m : RAM) (i n : Nat) : Prop where
  stack : Stack domain v pc
  sp : w 2 = route.spill v
  total : readLE m 8 (route.form.base v+route.form.delta) = n
  caller : ∃ r, Live route domain v r pc m i n ∧ r 1 = address ret ∧ Held r w ∧
    ∀ x ∈ appendSlots, readLE m 8 (route.spill v+x.2) = r x.1

theorem Nested.update (h : Nested route domain v w pc ret m i n) (regs : Held w t)
    (sp : t 2 = w 2) (same : ∀ k, bottom v ≤ k → k < v 2 →
      (k < route.form.base v+route.form.delta ∨ route.form.base v+route.form.delta+8 ≤ k) → a k = m k) (count : readLE a 8 (route.form.base v+route.form.delta) = j) :
    Nested route domain v t pc ret a i j := by
  obtain ⟨r, live, link, fixed, words⟩ := h.caller
  have := h.stack.room
  have := h.stack.top route.form
  have := route.form.bounds
  have inside : bottom v ≤ route.spill v ∧ route.spill v + 16 = route.form.base v := by
    unfold bottom Route.spill; omega
  refine ⟨h.stack, sp.trans h.sp, count, r, live.update (.refl _)
    (fun k lo hi => same k (by omega) hi (by omega)) count, link,
    fun k q d out => (regs k q d out).trans (fixed k q d out), ?_⟩
  intro x member
  have := appendSlots.inside x member
  exact (read_same _ _ fun k lo hi => same k (by omega) (by omega) (by omega)).trans (words x member)

theorem Nested.keep (h : Nested route domain v w pc ret m i n) (regs : Preserved w t)
    (same : ∀ k, bottom v ≤ k → k < v 2 → a k = m k) :
    Nested route domain v t pc ret a i n := by
  have := h.stack.room
  have := h.stack.top route.form
  have := route.form.bounds
  exact h.update (fun k q _ _ => regs k q) (regs 2 rfl) (fun k lo hi _ => same k lo hi)
    ((read_same _ _ fun k lo hi => same k (by unfold bottom; omega) (by omega)).trans h.total)

theorem Nested.changeReg (h : Nested route domain v w pc ret m i n) (k x : Nat)
    (ok : volatile k = true ∨ k ∈ appendSlots.map Prod.fst) :
    Nested route domain v (put w k x) pc ret m i n := by
  refine h.update ?_ ?_ (fun _ _ _ _ => rfl) h.total
  · intro l quiet _ out
    have ne : l ≠ k := by rintro rfl; simp [quiet,out] at ok
    exact if_neg ne
  have ne : 2 ≠ k := by rintro rfl; contradiction
  exact if_neg ne

theorem Nested.finish (h : Nested route domain v w pc ret m i n)
    (code : AppendCode (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+77) w m) :
    ∃ t, Live route domain v t pc m i n ∧ t 10 = w 10 ∧
      Link.AtPC text domain s (fuel+4) ret t m := by
  obtain ⟨r, live, link, fixed, words⟩ := h.caller
  have := h.stack.room
  have := h.stack.fits 2
  have := h.stack.top route.form
  have := route.form.bounds
  have top : route.spill v + 16 = route.form.base v := by unfold Route.spill; omega
  have saved : ∀ x ∈ appendSlots, x.2+8 ≤ 16 ∧ Mapped domain 8 (w 2+x.2) ∧
      readLE m 8 (w 2+x.2) = r x.1 := by
    rw [h.sp]
    intro x mem
    have bounds := appendSlots.inside x mem
    refine ⟨bounds, ?_, words x mem⟩
    intro k lo hi
    apply h.stack.mapped <;> omega
  obtain ⟨t, kept, result, out⟩ := code.pop.run image hit
    (by rw [h.sp, live.sp, top]) (by rw [live.sp]; omega) link
    (by decide) (by decide) (by decide) fixed saved
  exact ⟨t, live.keep kept (fun _ _ _ => rfl), result, out⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.SegmentOp
