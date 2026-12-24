import ExecPolicyVerifyExit
import BatchInvokeGuard

/-! TRUTH and NOT branch away from VERIFY after the common truth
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
  choose : ∀ op w, runSegment code op 2 (policy+600) w =
    let t := put w 10 (op.plus 0 10)
    if w 18 ≠ t 10 then .tail (address (policy+958)) t else .tail (address (policy+602)) t
  invert : ∀ op w, runSegment code op 2 (policy+602) w =
    .tail (address (policy+958)) (put w 12 (op.xor (w 12) 1))
  setup : ∀ op w, runSegment code op 4 (policy+958) w =
    runSegment code op 2 (policy+960) (arguments op w)
  target : Replay.callTarget code (policy+960) = some (address putBool)
  room : address (policy+962) < 2^64
  result : ∀ op w, runSegment code op 2 (policy+962) w =
    .tail (address (policy+988)) (put w 12 (op.plus (w 10) 0))

structure Put (domain : Nat → Prop) (v t : Registers) (pc policy : Nat)
    (m : RAM) (bit : Bool) : Prop extends Frame domain v t pc m where
  fits : ∀ i, t i < 2^64
  link : t 1 = address (policy+962)
  room : address (policy+962) < 2^64
  machine : t 10 = v 10
  dest : t 11 = v 13
  value : t 12 = bit.toNat

theorem Put.resume (call : Put domain v t pc policy m bit)
    (code : Code (loadLinked text 0) policy putBool)
    (layout : Layout (loadLinked text 0) policy) (image : Link.Image text)
    (result : Batch.CallResult text domain s t (policy+962) a ok)
    (inner : ∀ k, base v+576 ≤ k → k < v 2 → a k = m k) :
    Answer text domain s v pc a ok := by
  obtain ⟨_, w, kept, value, hit⟩ := result
  have stop := hit.then_tail image (by decide) (code.result rv w)
  have frame := call.toFrame.keep kept inner
  obtain ⟨u, saved, out, endPC⟩ := (frame.put 12 _ (by decide)).finish layout image stop
  change u 10 = rv.plus (rv.plus (w 10) 0) 0 at out
  rw [value] at out
  exact ⟨_, u, saved, out.trans (by cases ok <;> rfl), endPC⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Unary
