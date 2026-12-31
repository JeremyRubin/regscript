import ExecPolicyByteState
import ExecPolicySizeTail
import PolicyDataCharge

/-! Each byte loop leaves its result length in a3. The instruction at
  policy + 766 sets a2 to the output buffer and falls through to MOVE's
  writer, including its common return at policy + 771. -/
namespace RegScript.RV64.SailProof.PolicyOp.ByteOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 200000

def WriterCode (code : List Insn) (policy : Nat) : Prop :=
  ∀ op w, runSegment code op 1 (policy+766) w =
    .tail (address (policy+767)) (put w 12 (op.plus (w 2) 16))

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {v : Registers}
  {pc policy operand writer : Nat} {m : RAM} {out : Bytes}

theorem Done.write (done : Done text domain s v pc policy m out)
    (code : WriterCode (loadLinked text 0) policy)
    (move : Move.Code (loadLinked text 0) policy operand writer) (image : Link.Image text) :
    ∃ n u a, Move.Write domain v u pc policy a (base v+16) out ∧
      (∀ i, u i < 2^64) ∧ (∀ k, k < base v+16 ∨ base v+536 ≤ k → a k = m k) ∧
      Link.AtPC text domain s n writer u a := by
  obtain ⟨_, t, a, active, machine, dest, size, value, outside, hit⟩ := done
  have setup := code rv t
  have := active.stack.top
  have := active.stack.fits 2
  rw [active.sp, show rv.plus (base v) 16 = base v+16 from Nat.mod_eq_of_lt (by omega)] at setup
  have next := hit.then_tail image (by decide) setup
  obtain ⟨u, args, entered⟩ := move.transfer image next (active.put 12 _ (by decide))
    machine dest rfl size value
  refine ⟨_, u, a, args, Size.AtWord.fits entered active.stack.fits ?_, outside, entered⟩
  intro i other
  exact args.fixed i (by simp [volatile]; omega) (by omega) (by simp [slots]; omega)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.ByteOp
