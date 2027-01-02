import ExecPolicyVerifyCharge
import RegScript.ReleaseSlice

/-! The packed slice saves eleven words above an eight-byte gap and
  a 272-byte scratch area.
  A successful operand read overwrites the first eight scratch bytes
  with a pointer. Scalar output later reuses them for the result. -/
namespace RegScript.RV64.SailProof.SliceOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {v w t u : Registers} {s : Cpu} {m a : RAM}
  {text : List Nat} {pc slice fuel : Nat}

def slots : List (Nat × Nat) := [(1,360), (8,352), (9,344), (18,336),
  (19,328), (20,320), (21,312), (22,304), (23,296), (24,288), (25,280)]

def bottom (v : Registers) := v 2 - 368
def base (v : Registers) := bottom v + 8
def saved (v : Registers) (m : RAM) := applyStores (Spill.saves v (bottom v) slots) m

structure Layout (code : List Insn) (slice : Nat) : Prop where
  push : ∀ op v, runSegment code op 12 slice v =
    let f := op.plus (v 2) (2^64-368)
    Spill.save op v f (.tail (address (slice+12)) (put v 2 f)) slots
  fail : ∀ op w, runSegment code op 1 (slice+222) w =
    .tail (address (slice+223)) (put w 10 (op.plus 0 0))
  pop : Link.Epilogue code (slice+223) 368 slots

structure Stack (domain : Nat → Prop) (v : Registers) (pc : Nat) : Prop where
  fits : ∀ i, v i < 2^64
  link : v 1 = address pc
  room : 368 ≤ v 2
  mapped : Mapped domain 368 (bottom v)

theorem slots.inside : ∀ x ∈ slots, 280 ≤ x.2 ∧ x.2+8 ≤ 368 := by decide

theorem saved.keep {k : Nat} (room : 368 ≤ v 2) (away : k < base v+272 ∨ v 2 ≤ k) :
    saved v m k = m k := by
  apply Spill.untouched_byte
  intro x present
  have := slots.inside x present
  unfold base bottom at *
  omega

theorem Stack.bottom_eq (stack : Stack domain v pc) : bottom v+368 = v 2 :=
  Nat.sub_add_cancel stack.room

theorem Stack.top (stack : Stack domain v pc) : base v+360 = v 2 := by
  change bottom v + 8 + 360 = _
  exact stack.bottom_eq

theorem Stack.scratch (stack : Stack domain v pc) : Mapped domain 360 (base v) := by
  unfold base
  exact fun i lo hi => stack.mapped i (by omega) (by omega)

structure Frame (domain : Nat → Prop) (v w : Registers) (pc : Nat) (m : RAM) : Prop where
  stack : Stack domain v pc
  sp : w 2 = bottom v
  fixed : ∀ i, volatile i = false → i ≠ 2 → i ∉ slots.map Prod.fst → w i = v i
  stored : ∀ x ∈ slots, readLE m 8 (bottom v+x.2) = v x.1

theorem Layout.enter (code : Layout (loadLinked text 0) slice) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel slice v m) (stack : Stack domain v pc) :
    Link.AtPC text domain s (fuel+12) (slice+12) (put v 2 (bottom v)) (saved v m) ∧
      Frame domain v (put v 2 (bottom v)) pc (saved v m) := by
  have := stack.fits 2
  have := stack.room
  have top := stack.bottom_eq
  have sp : rv.plus (v 2) (2^64-368) = bottom v := by
    simp only [rv, add, bottom]; omega
  refine ⟨?_, stack, rfl, fun i _ ne _ => if_neg ne,
    Link.saved_words (size := 368) stack.fits (fun x h => (slots.inside x h).2) (by decide)⟩
  apply hit.then_segment image (by decide)
  rw [code.push]
  dsimp only
  rw [sp]
  exact Link.Reaches.save (size := 368) (by omega) (fun x h => (slots.inside x h).2)
    (Link.Reaches.tail _ _ _ _)

theorem Frame.slot (frame : Frame domain v w pc m) {off : Nat} (small : off ≤ 272) :
    rv.plus (w 2) (8+off) = base v+off := by
  have := frame.stack.bottom_eq
  have := frame.stack.fits 2
  rw [frame.sp, base, Nat.add_assoc]
  exact Nat.mod_eq_of_lt (by omega)

theorem Frame.buffer (frame : Frame domain v w pc m) : rv.plus (w 2) 8 = base v :=
  frame.slot (off := 0) (by decide)

theorem Frame.pointer (frame : Frame domain v w pc m) : rv.plus (w 2) 264 = base v+256 :=
  frame.slot (off := 256) (by decide)

theorem zext {n : Nat} (fit : n < 2^32) : rv.right (rv.left n 32) 32 = n := by
  simp only [rv, slli, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  omega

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
  have := h.stack.bottom_eq
  refine ⟨h.stack, (regs 2 rfl).trans h.sp,
    fun i quiet sp outside => (regs i quiet).trans (h.fixed i quiet sp outside), ?_⟩
  intro x mem
  have := slots.inside x mem
  unfold base at same
  exact (read_same _ _ (fun k lo hi => same k (by omega) (by omega))).trans (h.stored x mem)

theorem Frame.finish (h : Frame domain v w pc m) (code : Layout (loadLinked text 0) slice)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (slice+223) w m) :
    ∃ t, Preserved v t ∧ t 10 = w 10 ∧ Link.AtPC text domain s (fuel+13) pc t m := by
  refine code.pop.run image hit (by rw [h.sp, h.stack.bottom_eq]) (h.stack.fits 2) h.stack.link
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

structure Tracked (domain : Nat → Prop) (v w : Registers) (pc : Nat) (m : RAM) : Prop
    extends Active domain v w pc m where
  reader : w 18 = v 11
  kind : w 19 = v 12
  pos : readLE m 8 (v 11) + w 21 = readLE m 8 (base v)

theorem Tracked.put (h : Tracked domain v w pc m) (i x : Nat)
    (ok : volatile i = true ∨ i ∈ slots.map Prod.fst ∧ i ≠ 8 ∧ i ≠ 9 ∧
      i ≠ 18 ∧ i ≠ 19 ∧ i ≠ 21) :
    Tracked domain v (RV64.put w i x) pc m := by
  refine ⟨h.toActive.put i x (ok.imp_right fun q => ⟨q.1, q.2.1, q.2.2.1⟩), ?_, ?_, ?_⟩
  · have ne : 18 ≠ i := by rintro rfl; revert ok; decide
    exact (if_neg ne).trans h.reader
  · have ne : 19 ≠ i := by rintro rfl; revert ok; decide
    exact (if_neg ne).trans h.kind
  have ne : 21 ≠ i := by rintro rfl; revert ok; decide
  rw [RV64.put, if_neg ne, h.pos]

def formCode : ReleaseSliceFields.Form → Nat
  | .short => 48
  | .scalar => 0
  | .program indexed => if indexed then 23 else 22

def afterTake : ReleaseSliceFields.Form → Nat
  | .program _ => 25
  | _ => 98

structure Decoded (w : Registers) (f : ReleaseSliceFields.Fields) : Prop where
  width : w 24 = f.width
  length : w 20 = f.length
  start : w 22 = f.start
  selector : w 11 = f.selector.toNat
  bytes : w 23 = f.bytes.toNat
  program : w 13 = f.program.toNat
  indexed : w 12%2 = f.indexed.toNat
  valid : w 14 ≠ 0

theorem Frame.answer {ok : Bool} (frame : Frame domain v w pc m)
    (layout : Layout (loadLinked text 0) slice) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (slice+223) w m) (bit : w 10 = ok.toNat) :
    PolicyOp.Answer text domain s v pc m ok := by
  obtain ⟨t, held, result, out⟩ := frame.finish layout image hit
  exact ⟨_, t, held, result.trans bit, out⟩

theorem Frame.abort (frame : Frame domain v w pc m)
    (layout : Layout (loadLinked text 0) slice) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (slice+222) w m) :
    PolicyOp.Answer text domain s v pc m false :=
  (frame.put 10 _ (by decide)).answer layout image
    (hit.then_tail image (by decide) (layout.fail rv w)) rfl

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.SliceOp
