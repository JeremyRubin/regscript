import ExecPolicyVerifyExit
import BatchInvokeGuard

/-! NOT branches away from VERIFY after the common truth
  scan. The destination and the machine pointer are still saved. -/
namespace RegScript.RV64.SailProof.PolicyOp.Unary

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

variable {domain : Nat → Prop} {v w t : Registers} {s : Cpu} {m a : RAM}
  {text : List Nat} {pc policy fuel putBool : Nat} {bit ok : Bool}

def arguments (op : Alu) (w : Registers) :=
  put (put w 10 (op.plus (w 8) 0)) 11 (op.plus (w 9) 0)

structure Code (code : List Insn) (policy putBool : Nat) : Prop where
  invert : ∀ op w, runSegment code op 2 (policy+626) w =
    .tail (address (policy+1050)) (put w 12 (op.xor (w 10) 1))
  setup : ∀ op w, runSegment code op 4 (policy+1050) w =
    runSegment code op 2 (policy+1052) (arguments op w)
  target : Replay.callTarget code (policy+1052) = some (address putBool)
  room : address (policy+1054) < 2^64
  result : ∀ op w, runSegment code op 1 (policy+1054) w =
    .tail (address (policy+897)) w

structure Put (domain : Nat → Prop) (v t : Registers) (pc policy : Nat)
    (m : RAM) (bit : Bool) : Prop extends Frame domain v t pc m where
  fits : ∀ i, t i < 2^64
  link : t 1 = address (policy+1054)
  room : address (policy+1054) < 2^64
  machine : t 10 = v 10
  dest : t 11 = v 13
  value : t 12 = bit.toNat

theorem Put.resume (call : Put domain v t pc policy m bit)
    (code : Code (loadLinked text 0) policy putBool)
    (layout : Layout (loadLinked text 0) policy) (image : Link.Image text)
    (result : Batch.CallResult text domain s t (policy+1054) a ok)
    (inner : ∀ k, base v+592 ≤ k → k < v 2 → a k = m k) :
    Answer text domain s v pc a ok := by
  obtain ⟨_, w, kept, value, hit⟩ := result
  have stop := hit.then_tail image (by decide) (code.result rv w)
  have frame := call.toFrame.keep kept inner
  exact frame.answer layout image stop value

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Unary
