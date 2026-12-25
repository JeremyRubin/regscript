import ExecPolicyArithResultCompare
import ExecPolicyArithResultDispatch
import ExecPolicySizeTail
import PolicyDataCharge

/-! Follow the inner dispatch through the arithmetic or predicate
  stores to the same value writer used by MOVE. The caller receives
  the live eight-byte span and the exact stack write interval. -/
namespace RegScript.RV64.SailProof.PolicyOp.Arith

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

variable {domain : Nat → Prop} {v w : Registers} {s : Cpu} {m a : RAM}
  {text bytes : List Nat} {pc policy fuel addr : Nat} {kind : UInt8} {x y : UInt64}

variable {operand writer : Nat} {out : Bytes} {work : CSource.Charge.Work}

private theorem Prepared.write (prepared : Prepared text domain s v pc policy m out)
    (code : ResultCode (loadLinked text 0) bytes addr policy)
    (move : Move.Code (loadLinked text 0) policy operand writer) (image : Link.Image text) :
    ∃ n u a, Move.Write domain v u pc policy a (base v+16) out ∧
      (∀ i, u i < 2^64) ∧ (∀ k, k < base v+16 ∨ base v+24 ≤ k → a k = m k) ∧
      Link.AtPC text domain s n writer u a := by
  obtain ⟨_, t, a, frame, machine, dst, value, len, outside, hit⟩ := prepared
  have setup := code.ptr rv t
  rw [stackOffset frame 16 (by decide)] at setup
  have next := (hit.then_tail image (by decide) setup).then_tail image (by decide) (code.size rv _)
  have active := ((frame.put 12 (base v+16) (by decide)).put 13 (rv.plus 0 8) (by decide))
  obtain ⟨u, args, entered⟩ := move.transfer image next active machine dst rfl len.symm value
  refine ⟨_, u, a, args, Size.AtWord.fits entered frame.stack.fits ?_, outside, entered⟩
  intro i other
  exact args.fixed i (by simp [volatile]; omega) (by omega) (by simp [slots]; omega)

theorem ResultCode.run (code : ResultCode (loadLinked text 0) bytes addr policy)
    (move : Move.Code (loadLinked text 0) policy operand writer) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (policy+1023) w m)
    (frame : Frame domain v w pc m) (machine : w 8 = v 10) (dst : w 9 = v 13)
    (kindReg : w 18 = v 12) (left : w 20 = x.toNat) (right : w 19 = y.toNat)
    (op : v 12 = kind.toNat) (simple : Simple kind)
    (data : VerifyMachine domain v m work) (rom : Link.Rodata domain addr bytes m) :
    ∃ n u a, Move.Write domain v u pc policy a (base v+16) (result kind x y) ∧
      (∀ i, u i < 2^64) ∧ (∀ k, k < base v+16 ∨ base v+24 ≤ k → a k = m k) ∧
      Link.AtPC text domain s n writer u a := by
  obtain ⟨t, active, ma, d, first, second, next⟩ := code.toDispatch.run image hit frame
    (kindReg.trans op) simple rom
  apply Prepared.write _ code move image
  rcases simple with rfl | rfl | rfl | rfl
  · exact code.add image next active (ma.trans machine) (d.trans dst)
      (first.trans left) (second.trans right)
  · exact code.sub image next active (ma.trans machine) (d.trans dst)
      (first.trans left) (second.trans right)
  · exact code.eq image next active (ma.trans machine) (d.trans dst)
      (first.trans left) (second.trans right) data
  exact code.lt image next active (ma.trans machine) (d.trans dst)
    (first.trans left) (second.trans right) data

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Arith
