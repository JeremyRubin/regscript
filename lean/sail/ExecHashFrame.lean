import ExecPolicyFrame
import RegScript.RV.Transfer
import RegScript.RV.Verifier.OperandReader

/-! HASH, PATH and CHAIN share a 1328-byte frame. The top thirteen
  words restore the caller after every branch, including service
  failure. The lower 1224 bytes hold local spans, digests and counters. -/
namespace RegScript.RV64.SailProof.HashOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {v w t : Registers} {s : Cpu} {m a : RAM}
  {text : List Nat} {pc start fuel : Nat}

def slots : List (Nat × Nat) :=
  [(1,1320), (8,1312), (9,1304), (18,1296), (19,1288), (20,1280), (21,1272),
    (22,1264), (23,1256), (24,1248), (25,1240), (26,1232), (27,1224)]

def base (v : Registers) := v 2 - 1328
def saved (v : Registers) (m : RAM) := applyStores (Spill.saves v (base v) slots) m

def setup (op : Alu) (v : Registers) (sp : Nat) :=
  let t := put (put v 2 sp) 8 (op.plus (v 13) 0)
  let t := put (put t 18 (op.plus (v 11) 0)) 11 (op.plus 0 14)
  put t 9 (op.plus (v 10) 0)

structure Layout (code : List Insn) (start : Nat) : Prop where
  push : ∀ op v, runSegment code op 18 start v =
    let f := op.plus (v 2) (2^64-1328)
    Spill.save op v f (.tail (address (start+18)) (setup op v f)) slots
  fail : ∀ op w, runSegment code op 1 (start+287) w =
    .tail (address (start+288)) (put w 10 (op.plus 0 0))
  pop : Link.Epilogue code (start+288) 1328 slots

structure Stack (domain : Nat → Prop) (v : Registers) (pc : Nat) : Prop where
  fits : ∀ i, v i < 2^64
  link : v 1 = address pc
  room : 1328 ≤ v 2
  mapped : Mapped domain 1328 (base v)

theorem slots.inside : ∀ x ∈ slots, 1224 ≤ x.2 ∧ x.2+8 ≤ 1328 := by decide

theorem saved.keep {k : Nat} (room : 1328 ≤ v 2) (away : k < base v+1224 ∨ v 2 ≤ k) :
    saved v m k = m k := by
  apply Spill.untouched_byte
  intro x present
  have := slots.inside x present
  unfold base at *
  omega

theorem Stack.top (stack : Stack domain v pc) : base v+1328 = v 2 :=
  Nat.sub_add_cancel stack.room

structure Frame (domain : Nat → Prop) (v w : Registers) (pc : Nat) (m : RAM) : Prop where
  stack : Stack domain v pc
  sp : w 2 = base v
  fixed : ∀ i, volatile i = false → i ≠ 2 → i ∉ slots.map Prod.fst → w i = v i
  stored : ∀ x ∈ slots, readLE m 8 (base v+x.2) = v x.1

theorem Frame.put (h : Frame domain v w pc m) (i x : Nat)
    (ok : volatile i = true ∨ i ∈ slots.map Prod.fst) :
    Frame domain v (RV64.put w i x) pc m := by
  refine ⟨h.stack, ?_, ?_, h.stored⟩
  · have ne : 2 ≠ i := by rintro rfl; contradiction
    exact (if_neg ne).trans h.sp
  intro j quiet sp outside
  have ne : j ≠ i := by rintro rfl; simp [quiet, outside] at ok
  exact (if_neg ne).trans (h.fixed j quiet sp outside)

/-- A callback may clobber the link register. Its saved value is on the stack. -/
theorem Frame.resume (h : Frame domain v w pc m) (regs : Restores w t)
    (same : ∀ k, base v+1224 ≤ k → k < v 2 → a k = m k) : Frame domain v t pc a := by
  have := h.stack.top
  refine ⟨h.stack, (regs 2 (by decide) rfl).trans h.sp, ?_, ?_⟩
  · intro i quiet sp outside
    exact (regs i (by rintro rfl; exact outside (by decide)) quiet).trans
      (h.fixed i quiet sp outside)
  intro x mem
  have := slots.inside x mem
  exact (read_same _ _ (fun k lo hi => same k (by omega) (by omega))).trans (h.stored x mem)

theorem Frame.keep (h : Frame domain v w pc m) (regs : Preserved w t)
    (same : ∀ k, base v+1224 ≤ k → k < v 2 → a k = m k) : Frame domain v t pc a :=
  h.resume (fun i _ => regs i) same

structure Active (domain : Nat → Prop) (v w : Registers) (pc : Nat) (m : RAM) : Prop
    extends Frame domain v w pc m where
  machine : w 9 = v 10
  reader : w 18 = v 11
  dst : w 8 = v 13

theorem Active.keep (h : Active domain v w pc m) (regs : Preserved w t)
    (same : ∀ k, base v+1224 ≤ k → k < v 2 → a k = m k) : Active domain v t pc a :=
  ⟨h.toFrame.keep regs same, (regs 9 rfl).trans h.machine, (regs 18 rfl).trans h.reader,
    (regs 8 rfl).trans h.dst⟩

theorem Active.put (h : Active domain v w pc m) (i x : Nat)
    (ok : volatile i = true ∨ i ∈ slots.map Prod.fst ∧ i ≠ 8 ∧ i ≠ 9 ∧ i ≠ 18) :
    Active domain v (RV64.put w i x) pc m := by
  refine ⟨h.toFrame.put i x (ok.imp_right And.left), ?_, ?_, ?_⟩
  · have ne : 9 ≠ i := by rintro rfl; revert ok; decide
    exact (if_neg ne).trans h.machine
  · have ne : 18 ≠ i := by rintro rfl; revert ok; decide
    exact (if_neg ne).trans h.reader
  have ne : 8 ≠ i := by rintro rfl; revert ok; decide
  exact (if_neg ne).trans h.dst

theorem Layout.enter (code : Layout (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel start v m) (stack : Stack domain v pc) :
    ∃ w, Active domain v w pc (saved v m) ∧ w 11 = 14 ∧ w 12 = v 12 ∧
      Link.AtPC text domain s (fuel+18) (start+18) w (saved v m) := by
  have := stack.fits 2
  have := stack.room
  have top := stack.top
  have sp : rv.plus (v 2) (2^64-1328) = base v := by
    simp only [rv, add, base]; omega
  have clean (i : Nat) : rv.plus (v i) 0 = v i := Nat.mod_eq_of_lt (stack.fits i)
  refine ⟨setup rv v (base v), ⟨?_, clean 10, clean 11, clean 13⟩, rfl, rfl, ?_⟩
  · unfold setup
    iterate 4 refine Frame.put ?_ _ _ (by decide)
    exact ⟨stack, rfl, fun i _ ne _ => if_neg ne,
      Link.saved_words (size := 1328) stack.fits (fun x h => (slots.inside x h).2) (by decide)⟩
  apply hit.then_segment image (by decide)
  rw [code.push]
  dsimp only
  rw [sp]
  exact Link.Reaches.save (size := 1328) (by omega) (fun x h => (slots.inside x h).2)
    (Link.Reaches.tail _ _ _ _)

theorem Frame.finish (h : Frame domain v w pc m) (code : Layout (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+288) w m) :
    ∃ t, Preserved v t ∧ t 10 = w 10 ∧ Link.AtPC text domain s (fuel+15) pc t m := by
  refine code.pop.run image hit (by rw [h.sp, h.stack.top]) (h.stack.fits 2) h.stack.link
    (by decide) (by decide) (by decide) h.fixed ?_
  intro x member
  have bounds := slots.inside x member
  rw [h.sp]
  exact ⟨bounds.2, fun k lo hi => h.stack.mapped k (by omega) (by omega), h.stored x member⟩

theorem Frame.answer {ok : Bool} (frame : Frame domain v w pc m)
    (layout : Layout (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+288) w m) (bit : w 10 = ok.toNat) :
    PolicyOp.Answer text domain s v pc m ok := by
  obtain ⟨t, held, result, out⟩ := frame.finish layout image hit
  exact ⟨_, t, held, result.trans bit, out⟩

theorem Frame.abort (frame : Frame domain v w pc m)
    (layout : Layout (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+287) w m) :
    PolicyOp.Answer text domain s v pc m false :=
  (frame.put 10 _ (by decide)).answer layout image
    (hit.then_tail image (by decide) (layout.fail rv w)) rfl

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.HashOp
