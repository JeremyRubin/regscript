import Link.Spills
import Link.Epilogue

/-! The resident SHA stream path inlines the selector traversal. Its
  frame saves three more registers than the CHAIN and JOIN readers,
  and the local descriptor count moves from sp+8 to sp. Each route
  calls the same append helper with a further 16-byte spill. -/
namespace RegScript.RV64.SailProof.SegmentOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

inductive Form where
  | plain
  | stream

def Form.slots : Form → List (Nat × Nat)
  | .plain => [(1,56), (8,48), (9,40), (18,32), (19,24), (20,16)]
  | .stream => [(1,72), (8,64), (9,56), (18,48), (19,40),
      (20,32), (21,24), (22,16), (23,8)]

def Form.width : Form → Nat | .plain => 64 | .stream => 80
def Form.delta : Form → Nat | .plain => 8 | .stream => 0
def Form.base (form : Form) (v : Registers) := v 2 - form.width
def Form.zero : Form → Nat | .plain => 44 | .stream => 56
def Form.report : Form → Nat | .plain => 45 | .stream => 57
def Form.fail : Form → Nat | .plain => 51 | .stream => 63
def Form.ret : Form → Nat | .plain => 52 | .stream => 64
def Form.pay : Form → Nat | .plain => 60 | .stream => 75

def bottom (v : Registers) := v 2 - 96

variable {domain : Nat → Prop} {v w t u : Registers} {s : Cpu} {m a : RAM}
  {text : List Nat} {pc start fuel : Nat} {form : Form}

def saved (form : Form) (v : Registers) (m : RAM) :=
  applyStores (Spill.saves v (form.base v) form.slots) m

structure Push (code : List Insn) (start : Nat) (form : Form) : Prop where
  push : ∀ op v, runSegment code op (form.slots.length+1) start v =
    let f := op.plus (v 2) (2^64-form.width)
    Spill.save op v f (.tail (address (start+(form.slots.length+1))) (put v 2 f)) form.slots

structure Layout (code : List Insn) (start : Nat) (form : Form) : Prop where
  fail : ∀ op w, runSegment code op 1 (start+form.fail) w =
    .tail (address (start+form.ret)) (put w 10 (op.plus 0 0))
  pop : Link.Epilogue code (start+form.ret) form.width form.slots

structure Stack (domain : Nat → Prop) (v : Registers) (pc : Nat) : Prop where
  fits : ∀ i, v i < 2^64
  link : v 1 = address pc
  room : 96 ≤ v 2
  mapped : Mapped domain 96 (v 2-96)

theorem Form.lower (form : Form) : ∀ x ∈ form.slots, form.delta+8 ≤ x.2 := by
  cases form <;> decide

theorem Form.inside (form : Form) : ∀ x ∈ form.slots, x.2+8 ≤ form.width := by
  cases form <;> decide

theorem Form.bounds (form : Form) :
    64 ≤ form.width ∧ form.width ≤ 80 ∧ form.delta ≤ 8 := by cases form <;> decide

theorem saved.keep {k : Nat} (room : 96 ≤ v 2) (away : k < bottom v ∨ v 2 ≤ k) :
    saved form v m k = m k := by
  apply Spill.untouched_byte
  intro x present
  have := form.inside x present
  have := form.bounds
  unfold Form.base bottom at *
  omega

theorem Stack.top (stack : Stack domain v pc) (form : Form) :
    form.base v+form.width = v 2 := by
  have := stack.room
  have := form.bounds
  unfold Form.base
  omega

structure Frame (form : Form) (domain : Nat → Prop) (v w : Registers) (pc : Nat) (m : RAM) : Prop where
  stack : Stack domain v pc
  sp : w 2 = form.base v
  fixed : ∀ i, volatile i = false → i ≠ 2 → i ∉ form.slots.map Prod.fst → w i = v i
  stored : ∀ x ∈ form.slots, readLE m 8 (form.base v+x.2) = v x.1

theorem Push.enter (code : Push (loadLinked text 0) start form) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel start v m) (stack : Stack domain v pc) :
    Link.AtPC text domain s (fuel+(form.slots.length+1)) (start+(form.slots.length+1))
      (put v 2 (form.base v)) (saved form v m) ∧
      Frame form domain v (put v 2 (form.base v)) pc (saved form v m) := by
  have := stack.fits 2
  have := stack.room
  have top := stack.top form
  have := form.bounds
  have sp : rv.plus (v 2) (2^64-form.width) = form.base v := by
    simp only [rv, add, Form.base]; omega
  refine ⟨?_, stack, rfl, fun i _ ne _ => if_neg ne,
    Link.saved_words (size := form.width) stack.fits form.inside (by cases form <;> decide)⟩
  apply hit.then_segment image (by omega)
  rw [code.push]
  dsimp only
  rw [sp]
  exact Link.Reaches.save (size := form.width) (by omega) form.inside (.tail _ _ _ _)

theorem Frame.put (h : Frame form domain v w pc m) (i x : Nat)
    (ok : volatile i = true ∨ i ∈ form.slots.map Prod.fst) :
    Frame form domain v (RV64.put w i x) pc m := by
  refine ⟨h.stack, ?_, ?_, h.stored⟩
  · have ne : 2 ≠ i := by rintro rfl; cases form <;> contradiction
    exact (if_neg ne).trans h.sp
  intro j quiet sp outside
  have ne : j ≠ i := by rintro rfl; simp [quiet, outside] at ok
  exact (if_neg ne).trans (h.fixed j quiet sp outside)

theorem Frame.keep (h : Frame form domain v w pc m) (regs : Preserved w t)
    (same : ∀ k, form.base v+form.delta+8 ≤ k → k < v 2 → a k = m k) :
    Frame form domain v t pc a := by
  have := h.stack.top form
  refine ⟨h.stack, (regs 2 rfl).trans h.sp,
    fun i quiet sp outside => (regs i quiet).trans (h.fixed i quiet sp outside), ?_⟩
  intro x mem
  have := form.inside x mem
  have := form.lower x mem
  exact (read_same _ _ (fun k lo hi => same k (by omega) (by omega))).trans (h.stored x mem)

theorem Frame.finish (h : Frame form domain v w pc m)
    (code : Layout (loadLinked text 0) start form)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+form.ret) w m) :
    ∃ t, Preserved v t ∧ t 10 = w 10 ∧
      Link.AtPC text domain s (fuel+(form.slots.length+2)) pc t m := by
  have := h.stack.room
  have := h.stack.top form
  have := form.bounds
  refine code.pop.run image hit (by rw [h.sp, h.stack.top]) (h.stack.fits 2) h.stack.link
    (by cases form <;> decide) (by cases form <;> decide) (by cases form <;> decide) h.fixed ?_
  intro x member
  have bounds := form.inside x member
  rw [h.sp]
  exact ⟨bounds, fun k lo hi => h.stack.mapped k (by omega) (by omega), h.stored x member⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.SegmentOp
