import Link.Spills
import Link.Epilogue

/-! Both segment readers keep their six saved registers above the
  local output cursor. The nested append call has 16 more bytes. -/
namespace RegScript.RV64.SailProof.SegmentOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {v w t u : Registers} {s : Cpu} {m a : RAM}
  {text : List Nat} {pc start fuel : Nat}

def slots : List (Nat × Nat) :=
  [(1,56), (8,48), (9,40), (18,32), (19,24), (20,16)]

def base (v : Registers) := v 2 - 64
def saved (v : Registers) (m : RAM) := applyStores (Spill.saves v (base v) slots) m

structure Push (code : List Insn) (start : Nat) : Prop where
  push : ∀ op v, runSegment code op 7 start v =
    let f := op.plus (v 2) (2^64-64)
    Spill.save op v f (.tail (address (start+7)) (put v 2 f)) slots

structure Layout (code : List Insn) (start : Nat) : Prop where
  fail : ∀ op w, runSegment code op 1 (start+51) w =
    .tail (address (start+52)) (put w 10 (op.plus 0 0))
  pop : Link.Epilogue code (start+52) 64 slots

structure Stack (domain : Nat → Prop) (v : Registers) (pc : Nat) : Prop where
  fits : ∀ i, v i < 2^64
  link : v 1 = address pc
  room : 80 ≤ v 2
  mapped : Mapped domain 80 (v 2-80)

theorem slots.lower : ∀ x ∈ slots, 16 ≤ x.2 := by decide

theorem slots.inside : ∀ x ∈ slots, x.2+8 ≤ 64 := by decide

theorem saved.keep {k : Nat} (room : 64 ≤ v 2) (away : k < base v ∨ v 2 ≤ k) :
    saved v m k = m k := by
  apply Spill.untouched_byte
  intro x present
  have := slots.inside x present
  unfold base at *
  omega

theorem Stack.top (stack : Stack domain v pc) : base v+64 = v 2 :=
  Nat.sub_add_cancel (Nat.le_trans (by decide : 64 ≤ 80) stack.room)

structure Frame (domain : Nat → Prop) (v w : Registers) (pc : Nat) (m : RAM) : Prop where
  stack : Stack domain v pc
  sp : w 2 = base v
  fixed : ∀ i, volatile i = false → i ≠ 2 → i ∉ slots.map Prod.fst → w i = v i
  stored : ∀ x ∈ slots, readLE m 8 (base v+x.2) = v x.1

theorem Push.enter (code : Push (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel start v m) (stack : Stack domain v pc) :
    Link.AtPC text domain s (fuel+7) (start+7) (put v 2 (base v)) (saved v m) ∧
      Frame domain v (put v 2 (base v)) pc (saved v m) := by
  have := stack.fits 2
  have := stack.room
  have top := stack.top
  have sp : rv.plus (v 2) (2^64-64) = base v := by
    simp only [rv, add, base]; omega
  refine ⟨?_, stack, rfl, fun i _ ne _ => if_neg ne,
    Link.saved_words (size := 64) stack.fits (fun x h => slots.inside x h) (by decide)⟩
  apply hit.then_segment image (by decide)
  rw [code.push]
  dsimp only
  rw [sp]
  exact Link.Reaches.save (size := 64) (by omega) (fun x h => slots.inside x h)
    (Link.Reaches.tail _ _ _ _)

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
    (same : ∀ k, base v+16 ≤ k → k < v 2 → a k = m k) : Frame domain v t pc a := by
  have := h.stack.top
  refine ⟨h.stack, (regs 2 rfl).trans h.sp,
    fun i quiet sp outside => (regs i quiet).trans (h.fixed i quiet sp outside), ?_⟩
  intro x mem
  have := slots.inside x mem
  have := slots.lower x mem
  exact (read_same _ _ (fun k lo hi => same k (by omega) (by omega))).trans (h.stored x mem)

theorem Frame.finish (h : Frame domain v w pc m) (code : Layout (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+52) w m) :
    ∃ t, Preserved v t ∧ t 10 = w 10 ∧ Link.AtPC text domain s (fuel+8) pc t m := by
  have := h.stack.room
  have := h.stack.top
  refine code.pop.run image hit (by rw [h.sp, h.stack.top]) (h.stack.fits 2) h.stack.link
    (by decide) (by decide) (by decide) h.fixed ?_
  intro x member
  have bounds := slots.inside x member
  rw [h.sp]
  exact ⟨bounds, fun k lo hi => h.stack.mapped k (by omega) (by omega), h.stored x member⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.SegmentOp
