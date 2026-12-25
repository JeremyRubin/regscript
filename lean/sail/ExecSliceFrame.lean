import ExecPolicyVerifyCharge
import RegScript.ReleaseSlice

/-! The packed slice saves ten words above a 272-byte scratch area.
  A successful operand read overwrites the first eight scratch bytes
  with a pointer. Scalar output later reuses them for the result. -/
namespace RegScript.RV64.SailProof.SliceOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {v w t u : Registers} {s : Cpu} {m a : RAM}
  {text : List Nat} {pc slice fuel : Nat}

def slots : List (Nat × Nat) := [(1,344), (8,336), (9,328), (18,320),
  (19,312), (20,304), (21,296), (22,288), (23,280), (24,272)]

def base (v : Registers) := v 2 - 352
def saved (v : Registers) (m : RAM) := applyStores (Spill.saves v (base v) slots) m

structure Layout (code : List Insn) (slice : Nat) : Prop where
  push : ∀ op v, runSegment code op 11 slice v =
    let f := op.plus (v 2) (2^64-352)
    Spill.save op v f (.tail (address (slice+11)) (put v 2 f)) slots
  fail : ∀ op w, runSegment code op 1 (slice+140) w =
    .tail (address (slice+141)) (put w 10 (op.plus 0 0))
  pop : Link.Epilogue code (slice+141) 352 slots

structure Stack (domain : Nat → Prop) (v : Registers) (pc : Nat) : Prop where
  fits : ∀ i, v i < 2^64
  link : v 1 = address pc
  room : 352 ≤ v 2
  mapped : Mapped domain 352 (base v)

theorem slots.inside : ∀ x ∈ slots, 272 ≤ x.2 ∧ x.2+8 ≤ 352 := by decide

theorem saved.keep {k : Nat} (room : 352 ≤ v 2) (away : k < base v+272 ∨ v 2 ≤ k) :
    saved v m k = m k := by
  apply Spill.untouched_byte
  intro x present
  have := slots.inside x present
  unfold base at *
  omega

theorem Stack.top (stack : Stack domain v pc) : base v+352 = v 2 :=
  Nat.sub_add_cancel stack.room

structure Frame (domain : Nat → Prop) (v w : Registers) (pc : Nat) (m : RAM) : Prop where
  stack : Stack domain v pc
  sp : w 2 = base v
  fixed : ∀ i, volatile i = false → i ≠ 2 → i ∉ slots.map Prod.fst → w i = v i
  stored : ∀ x ∈ slots, readLE m 8 (base v+x.2) = v x.1

theorem Layout.enter (code : Layout (loadLinked text 0) slice) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel slice v m) (stack : Stack domain v pc) :
    Link.AtPC text domain s (fuel+11) (slice+11) (put v 2 (base v)) (saved v m) ∧
      Frame domain v (put v 2 (base v)) pc (saved v m) := by
  have := stack.fits 2
  have := stack.room
  have top := stack.top
  have sp : rv.plus (v 2) (2^64-352) = base v := by
    simp only [rv, add, base]; omega
  refine ⟨?_, stack, rfl, fun i _ ne _ => if_neg ne,
    Link.saved_words (size := 352) stack.fits (fun x h => (slots.inside x h).2) (by decide)⟩
  apply hit.then_segment image (by decide)
  rw [code.push]
  dsimp only
  rw [sp]
  exact Link.Reaches.save (size := 352) (by omega) (fun x h => (slots.inside x h).2)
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
    (same : ∀ k, base v+272 ≤ k → k < v 2 → a k = m k) : Frame domain v t pc a := by
  have := h.stack.top
  refine ⟨h.stack, (regs 2 rfl).trans h.sp,
    fun i quiet sp outside => (regs i quiet).trans (h.fixed i quiet sp outside), ?_⟩
  intro x mem
  have := slots.inside x mem
  exact (read_same _ _ (fun k lo hi => same k (by omega) (by omega))).trans (h.stored x mem)

theorem Frame.finish (h : Frame domain v w pc m) (code : Layout (loadLinked text 0) slice)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (slice+141) w m) :
    ∃ t, Preserved v t ∧ t 10 = w 10 ∧ Link.AtPC text domain s (fuel+12) pc t m := by
  refine code.pop.run image hit (by rw [h.sp, h.stack.top]) (h.stack.fits 2) h.stack.link
    (by decide) (by decide) (by decide) h.fixed ?_
  intro x member
  have bounds := slots.inside x member
  rw [h.sp]
  exact ⟨bounds.2, fun k lo hi => h.stack.mapped k (by omega) (by omega), h.stored x member⟩

structure Active (domain : Nat → Prop) (v w : Registers) (pc : Nat) (m : RAM) : Prop
    extends Frame domain v w pc m where
  machine : w 9 = v 10
  dest : w 8 = v 13

theorem Active.keep (h : Active domain v w pc m) (regs : Preserved w t)
    (same : ∀ k, base v+272 ≤ k → k < v 2 → a k = m k) : Active domain v t pc a :=
  ⟨h.toFrame.keep regs same, (regs 9 rfl).trans h.machine, (regs 8 rfl).trans h.dest⟩

theorem Active.put (h : Active domain v w pc m) (i x : Nat)
    (ok : volatile i = true ∨ i ∈ slots.map Prod.fst ∧ i ≠ 8 ∧ i ≠ 9) :
    Active domain v (RV64.put w i x) pc m := by
  refine ⟨h.toFrame.put i x (ok.imp_right And.left), ?_, ?_⟩
  · have ne : 9 ≠ i := by rintro rfl; revert ok; decide
    exact (if_neg ne).trans h.machine
  have ne : 8 ≠ i := by rintro rfl; revert ok; decide
  exact (if_neg ne).trans h.dest

def formCode : ReleaseSliceFields.Form → Nat
  | .short => 48
  | .scalar => 0
  | .program indexed => if indexed then 23 else 22

def afterTake : ReleaseSliceFields.Form → Nat
  | .program _ => 23
  | _ => 56

structure Decoded (w : Registers) (f : ReleaseSliceFields.Fields) : Prop where
  width : w 20 = f.width
  length : w 18 = f.length
  start : w 21 = f.start
  selector : w 11 = f.selector.toNat
  bytes : w 22 = f.bytes.toNat
  program : w 13 = f.program.toNat
  indexed : w 12%2 = f.indexed.toNat
  valid : w 14 ≠ 0

theorem Frame.answer {ok : Bool} (frame : Frame domain v w pc m)
    (layout : Layout (loadLinked text 0) slice) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (slice+141) w m) (bit : w 10 = ok.toNat) :
    PolicyOp.Answer text domain s v pc m ok := by
  obtain ⟨t, held, result, out⟩ := frame.finish layout image hit
  exact ⟨_, t, held, result.trans bit, out⟩

theorem Frame.abort (frame : Frame domain v w pc m)
    (layout : Layout (loadLinked text 0) slice) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (slice+140) w m) :
    PolicyOp.Answer text domain s v pc m false :=
  (frame.put 10 _ (by decide)).answer layout image
    (hit.then_tail image (by decide) (layout.fail rv w)) rfl

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.SliceOp
