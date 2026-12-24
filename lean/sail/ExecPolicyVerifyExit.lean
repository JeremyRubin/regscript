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

def Answer (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v : Registers) (pc : Nat)
    (m : RAM) (ok : Bool) :=
  ∃ fuel t, Preserved v t ∧ t 10 = ok.toNat ∧ Link.AtPC text domain s fuel pc t m

theorem Frame.answer {ok : Bool} (frame : Frame domain v w pc m)
    (layout : Layout (loadLinked text 0) policy) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (policy+988) w m) (bit : w 10 = ok.toNat) :
    Answer text domain s v pc m ok := by
  obtain ⟨t, held, result, out⟩ := frame.finish layout image hit
  exact ⟨_, t, held, result.trans bit, out⟩

theorem Frame.abort (frame : Frame domain v w pc m)
    (layout : Layout (loadLinked text 0) policy) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (policy+987) w m) :
    Answer text domain s v pc m false :=
  (frame.put 10 _ (by decide)).answer layout image
    (hit.then_tail image (by decide) (layout.fail rv w)) rfl

theorem VerifyCode.result {ok : Bool}
    (code : VerifyCode (loadLinked text 0) policy operand)
    (layout : Layout (loadLinked text 0) policy) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (policy+673) w m)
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
    Link.AtPC text domain s fuel (policy+673) t m

theorem VerifyCode.test (code : VerifyCode (loadLinked text 0) policy operand)
    (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (if bs.length = 0 then policy+672 else policy+224) w m)
    (frame : Active domain v w pc m)
    (room : v 10+360 ≤ 2^64) (mapped : Mapped domain 360 (v 10))
    (packed : readLE m 8 (v 10+352) ≠ 0) (size : w 11 = bs.length)
    (ptr : readLE m 8 (base v+16) = p) (value : SourceOp.Borrow domain m p bs) :
    Tested text domain s v pc policy m (ReleaseWords.truth bs) := by
  cases bs with
  | nil =>
    simp only [List.length_nil, ↓reduceIte] at hit
    exact ⟨_, _, frame.keep (.put_reg _ _ _ rfl) (fun _ _ _ => rfl), rfl,
      hit.then_tail image (by decide) (code.zero rv w)⟩
  | cons b bs =>
    rw [if_neg (by simp)] at hit
    have := frame.stack.top
    have := frame.stack.fits 2
    let r := truthRegs rv w (readLE m 8 (v 10+352)) p
    have start : Link.AtPC text domain s (fuel+5) (policy+230) r m := by
      apply hit.then_segment image (by decide)
      rw [code.init, frame.machine, frame.sp,
        show rv.plus (v 10) 352 = v 10+352 from Nat.mod_eq_of_lt (by omega),
        show rv.plus (base v) 16 = base v+16 from Nat.mod_eq_of_lt (by omega)]
      refine Link.Reaches.load (fun i lo hi => mapped i (by omega) (by omega)) rfl ?_
      exact Link.Reaches.load (fun i lo hi => frame.stack.mapped i (by omega) (by omega))
        ptr (Link.Reaches.tail _ _ _ _)
    have held : Preserved w r := by
      unfold r truthRegs
      iterate 3 refine Preserved.trans ?_ (.put_reg _ _ _ rfl)
      exact .put_reg _ _ _ rfl
    obtain ⟨n, t, same, bit, back⟩ := code.scan image start value rfl
      (by change w 11 = 0 + _; rw [Nat.zero_add, size]) packed
    exact ⟨n, t, frame.keep (held.trans same) (fun _ _ _ => rfl), bit, back⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp
