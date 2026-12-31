import Link.Spills
import Link.Epilogue

/-! The extension handler allocates 3,904 bytes in two steps. All
saved registers are in the top 104 bytes. Only the first allocation
is live while spilling and restoring registers. -/
namespace RegScript.RV64.SailProof.ExtensionOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {v w t u : Registers} {s : Cpu} {m a : RAM}
  {text : List Nat} {pc start fuel : Nat}

def slots : List (Nat × Nat) :=
  [(1,2024), (8,2016), (9,2008), (18,2000), (19,1992), (20,1984), (21,1976),
   (22,1968), (23,1960), (24,1952), (25,1944), (26,1936), (27,1928)]

def base (v : Registers) := v 2 - 3904
def upper (v : Registers) := v 2 - 2032
def saved (v : Registers) (m : RAM) := applyStores (Spill.saves v (upper v) slots) m

structure Layout (code : List Insn) (start : Nat) : Prop where
  push : ∀ op v, runSegment code op 15 start v =
    let f := op.plus (v 2) (2^64-2032)
    Spill.save op v f (.tail (address (start+15)) (put (put v 2 f) 2 (op.plus f (2^64-1872)))) slots
  raiseSP : ∀ op w, runSegment code op 1 (start+502) w =
    .tail (address (start+503)) (put w 2 (op.plus (w 2) 1872))
  pop : Link.Epilogue code (start+503) 2032 slots

structure Stack (domain : Nat → Prop) (v : Registers) (pc : Nat) : Prop where
  fits : ∀ i, v i < 2^64
  link : v 1 = address pc
  room : 3904 ≤ v 2
  mapped : Mapped domain 3904 (base v)

theorem slots.inside : ∀ x ∈ slots, 1928 ≤ x.2 ∧ x.2+8 ≤ 2032 := by decide

theorem saved.keep {k : Nat} (room : 3904 ≤ v 2) (away : k < base v+3800 ∨ v 2 ≤ k) :
    saved v m k = m k := by
  apply Spill.untouched_byte
  intro x present
  have := slots.inside x present
  unfold base upper at *
  omega

theorem Stack.top (stack : Stack domain v pc) : base v+3904 = v 2 :=
  Nat.sub_add_cancel stack.room

theorem Stack.upper (stack : Stack domain v pc) : ExtensionOp.upper v = base v+1872 := by
  have := stack.room
  unfold ExtensionOp.upper base
  omega

structure Frame (domain : Nat → Prop) (v w : Registers) (pc : Nat) (m : RAM) : Prop where
  stack : Stack domain v pc
  sp : w 2 = base v
  fixed : ∀ i, volatile i = false → i ≠ 2 → i ∉ slots.map Prod.fst → w i = v i
  stored : ∀ x ∈ slots, readLE m 8 (upper v+x.2) = v x.1

theorem Layout.enter (code : Layout (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel start v m) (stack : Stack domain v pc) :
    Link.AtPC text domain s (fuel+15) (start+15) (put (put v 2 (upper v)) 2 (base v)) (saved v m) ∧
      Frame domain v (put (put v 2 (upper v)) 2 (base v)) pc (saved v m) := by
  have := stack.fits 2
  have := stack.room
  have top := stack.top
  have sp : rv.plus (v 2) (2^64-2032) = upper v := by
    simp only [rv, add, upper]; omega
  have lower : rv.plus (upper v) (2^64-1872) = base v := by
    rw [stack.upper]
    simp only [rv, add]; omega
  refine ⟨?_, stack, rfl, fun i _ ne _ => (if_neg ne).trans (if_neg ne),
    Link.saved_words (size := 2032) stack.fits (fun x h => (slots.inside x h).2) (by decide)⟩
  apply hit.then_segment image (by decide)
  rw [code.push]
  dsimp only
  rw [sp, lower]
  exact Link.Reaches.save (size := 2032) (by rw [stack.upper]; omega)
    (fun x h => (slots.inside x h).2) (Link.Reaches.tail _ _ _ _)

theorem Frame.put (h : Frame domain v w pc m) (i x : Nat)
    (ok : volatile i = true ∨ i ∈ slots.map Prod.fst) :
    Frame domain v (RV64.put w i x) pc m := by
  refine ⟨h.stack, ?_, ?_, h.stored⟩
  · have ne : 2 ≠ i := by rintro rfl; contradiction
    exact (if_neg ne).trans h.sp
  intro j quiet sp outside
  have ne : j ≠ i := by rintro rfl; simp [quiet, outside] at ok
  exact (if_neg ne).trans (h.fixed j quiet sp outside)

theorem Frame.keep (h : Frame domain v w pc m) (regs : Preserved w t)
    (same : ∀ k, base v+3800 ≤ k → k < v 2 → a k = m k) : Frame domain v t pc a := by
  have := h.stack.top
  refine ⟨h.stack, (regs 2 rfl).trans h.sp,
    fun i quiet sp outside => (regs i quiet).trans (h.fixed i quiet sp outside), ?_⟩
  intro x mem
  have := slots.inside x mem
  have := h.stack.upper
  exact (read_same _ _ (fun k lo hi => same k (by omega) (by omega))).trans (h.stored x mem)

theorem Frame.finish (h : Frame domain v w pc m) (code : Layout (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+502) w m) :
    ∃ t, Preserved v t ∧ t 10 = w 10 ∧ Link.AtPC text domain s (fuel+1+15) pc t m := by
  have := h.stack.top
  have := h.stack.fits 2
  have up : rv.plus (w 2) 1872 = upper v := by
    rw [h.sp, h.stack.upper]
    exact Nat.mod_eq_of_lt (by omega)
  have step := code.raiseSP rv w
  rw [up] at step
  have next := hit.then_tail image (by decide) step
  have := h.stack.upper
  refine code.pop.run (w := RV64.put w 2 (upper v)) image next (by change upper v + 2032 = v 2; omega)
    (h.stack.fits 2) h.stack.link (by decide) (by decide) (by decide)
    (fun i quiet sp free => (if_neg sp).trans (h.fixed i quiet sp free)) ?_
  intro x member
  have bounds := slots.inside x member
  change x.2+8 ≤ 2032 ∧ Mapped domain 8 (upper v+x.2) ∧ _
  exact ⟨bounds.2, fun k lo hi => h.stack.mapped k (by omega) (by omega), h.stored x member⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ExtensionOp
