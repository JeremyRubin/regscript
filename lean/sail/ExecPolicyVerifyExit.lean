import ExecPolicyTruth

/-! Return a Boolean from VERIFY. Failed lookup or debit takes
  the error exit, while the truth result takes the kind-19 branch. -/
namespace RegScript.RV64.SailProof.PolicyOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

variable {domain : Nat → Prop} {v w t u : Registers} {s : Cpu} {m a : RAM}
  {text bytes : List Nat} {pc policy fuel source operand addr p len : Nat}
  {sel : UInt8} {bs : List UInt8}

theorem Frame.answer {ok : Bool} (frame : Frame domain v w pc m)
    (layout : Layout (loadLinked text 0) policy) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (policy+855) w m) (bit : w 10 = ok.toNat) :
    Answer text domain s v pc m ok := by
  obtain ⟨t, held, result, out⟩ := frame.finish layout image hit
  exact ⟨_, t, held, result.trans bit, out⟩

theorem Frame.abort (frame : Frame domain v w pc m)
    (layout : Layout (loadLinked text 0) policy) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (policy+854) w m) :
    Answer text domain s v pc m false :=
  (frame.put 10 _ (by decide)).answer layout image
    (hit.then_tail image (by decide) (layout.fail rv w)) rfl

theorem VerifyCode.result {ok : Bool}
    (code : VerifyCode (loadLinked text 0) policy operand)
    (layout : Layout (loadLinked text 0) policy) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (policy+166) w m)
    (frame : Frame domain v w pc m) (kind : w 18 = 19) (bit : w 10 = ok.toNat) :
    Answer text domain s v pc m ok := by
  have step := code.verify rv w
  dsimp only at step
  rw [if_pos (show w 18 = put w 11 (rv.plus 0 19) 11 from kind)] at step
  exact (frame.put 11 _ (by decide)).answer layout image
    (hit.then_tail image (by decide) step) bit

theorem Active.keep (h : Active domain v w pc m) (regs : Preserved w t)
    (same : ∀ k, base v+576 ≤ k → k < v 2 → a k = m k) : Active domain v t pc a :=
  ⟨h.toFrame.keep regs same, (regs 8 rfl).trans h.machine, (regs 9 rfl).trans h.dest,
    (regs 18 rfl).trans h.kind, (regs 19 rfl).trans h.reader⟩

/-- The shared NOT and VERIFY scan has produced a Boolean.
    The kind and destination are still live for the next branch. -/
def Tested (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v : Registers)
    (pc policy : Nat) (m : RAM) (ok : Bool) :=
  ∃ fuel t, Active domain v t pc m ∧ t 10 = ok.toNat ∧
    Link.AtPC text domain s fuel (policy+166) t m

private theorem initFacts (op : Alu) (w : Registers) (p : Nat) :
    let t := truthRegs op w p
    Preserved w t ∧ t 11 = p ∧ t 12 = op.plus (w 10) (2^64-1) := by
  refine ⟨?_,rfl,rfl⟩
  exact (Preserved.put_reg w 11 p rfl).trans (.put_reg _ _ _ rfl)

theorem VerifyCode.test (code : VerifyCode (loadLinked text 0) policy operand)
    (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (if bs.length = 0 then policy+166 else policy+157) w m)
    (frame : Active domain v w pc m) (size : w 10 = bs.length)
    (ptr : readLE m 8 (base v+16) = p) (value : SourceOp.Borrow domain m p bs) :
    Tested text domain s v pc policy m (ReleaseWords.truth bs) := by
  cases bs with
  | nil =>
    simp only [List.length_nil, ↓reduceIte] at hit
    exact ⟨_, _, frame, size, hit⟩
  | cons b bs =>
    rw [if_neg (by simp)] at hit
    have := frame.stack.top
    have := frame.stack.fits 2
    let r := truthRegs rv w p
    have start : Link.AtPC text domain s (fuel+2) (policy+159) r m := by
      apply hit.then_segment image (by decide)
      rw [code.init, frame.sp,
        show rv.plus (base v) 16 = base v+16 from Nat.mod_eq_of_lt (by omega)]
      exact Link.Reaches.load (fun i lo hi => frame.stack.mapped i (by omega) (by omega))
        ptr (Link.Reaches.tail _ _ _ _)
    obtain ⟨held,cursor,limit⟩ := initFacts rv w p
    have room := value.room
    rw [List.length_cons] at room size
    rw [size,predecessor (by omega)] at limit
    obtain ⟨n, t, same, bit, back⟩ := code.scan image start value cursor limit
    exact ⟨n, t, frame.keep (held.trans same) (fun _ _ _ => rfl), bit, back⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp
