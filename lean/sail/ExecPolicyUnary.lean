import ExecPolicyUnaryCode
import ExecPolicyVerifyRun

/-! Consume the common truth result. TRUTH preserves the bit and
  NOT toggles it before both call the same packed Boolean writer. -/
namespace RegScript.RV64.SailProof.PolicyOp.Unary

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier WalkBatch CSource.Charge

variable {domain : Nat → Prop} {v w t : Registers} {s : Cpu} {m : RAM}
  {text bytes : List Nat} {pc policy fuel putBool operand source addr p len : Nat}
  {work : Work} {sel : UInt8} {bs : List UInt8} {bit : Bool}

def AtPut (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v : Registers)
    (pc policy putBool : Nat) (m : RAM) (bit : Bool) :=
  ∃ fuel t, Put domain v t pc policy m bit ∧ Link.AtPC text domain s fuel putBool t m

theorem Code.transfer (code : Code (loadLinked text 0) policy putBool)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (policy+958) w m)
    (frame : Frame domain v w pc m) (machine : w 8 = v 10) (dest : w 9 = v 13)
    (value : w 12 = bit.toNat) : AtPut text domain s v pc policy putBool m bit := by
  have setup := code.setup rv w
  rw [Replay.direct_call code.target] at setup
  let t := put (arguments rv w) 1 (address (policy+962))
  have next : Link.AtPC text domain s (fuel+4) putBool t m :=
    hit.then_tail image (by decide) setup
  have saved : Frame domain v t pc m := by
    unfold t arguments
    iterate 3 refine Frame.put ?_ _ _ (by decide)
    exact frame
  refine ⟨_, _, ⟨saved, ?_, rfl, code.room, ?_, ?_, value⟩, next⟩
  · intro i
    by_cases physical : 0 < i ∧ i < 32
    · obtain ⟨_, _, ready, _⟩ := next
      obtain ⟨word, eq, _⟩ := ready.gprs ⟨i-1, by omega⟩
      change word.toNat = t (i-1+1) at eq
      rw [Nat.sub_add_cancel physical.1] at eq
      rw [← eq]
      exact word.isLt
    have quiet : volatile i = false := by simp [volatile]; omega
    have outside : i ∉ slots.map Prod.fst := by simp [slots]; omega
    rw [saved.fixed i quiet (by omega) outside]
    exact saved.stack.fits i
  · change rv.plus (w 8) 0 = _
    rw [machine]
    exact Nat.mod_eq_of_lt (frame.stack.fits 10)
  change rv.plus (w 9) 0 = _
  rw [dest]
  exact Nat.mod_eq_of_lt (frame.stack.fits 13)

theorem Code.applyBit (code : Code (loadLinked text 0) policy putBool)
    (handler : VerifyCode (loadLinked text 0) policy operand) (image : Link.Image text)
    (kind : v 12 = 3 ∨ v 12 = 10) (out : Tested text domain s v pc policy m bit) :
    AtPut text domain s v pc policy putBool m (if v 12 = 10 then !bit else bit) := by
  obtain ⟨_, w, frame, value, hit⟩ := out
  have first := handler.verify rv w
  dsimp only at first
  rw [if_neg (show w 18 ≠ put w 10 (rv.plus 0 19) 10 by
    change w 18 ≠ 19; rw [frame.kind]; omega)] at first
  let u := put w 10 (rv.plus 0 19)
  let t := put u 10 (rv.plus 0 10)
  have step := code.choose rv u
  have held : Frame domain v t pc m :=
    (frame.toFrame.put 10 _ (by decide)).put 10 _ (by decide)
  have next := hit.then_tail image (by decide) first
  dsimp only at step
  split
  · rename_i negate
    rw [if_neg (show ¬u 18 ≠ t 10 from fun ne => ne (frame.kind.trans negate))] at step
    have last := (next.then_tail image (by decide) step).then_tail image (by decide)
      (code.invert rv t)
    apply code.transfer image last (held.put 12 _ (by decide)) frame.machine frame.dest
    change rv.xor (w 12) 1 = _
    rw [value]
    cases bit <;> rfl
  rename_i plain
  rw [if_pos (show u 18 ≠ t 10 from fun eq => plain (frame.kind.symm.trans eq))] at step
  exact code.transfer image (next.then_tail image (by decide) step) held
    frame.machine frame.dest value

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Unary
