import ExecPolicyCurveReadCode
import ExecPolicyVerifyCharge
import VerifierCompact

/-! The named path reads the CompactSize id into an eight-byte stack
  slot, checks the status and id together, then clears both descriptor words. -/
namespace RegScript.RV64.SailProof.PolicyOp.Curve.Named

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

def setup (op : Alu) (w : Registers) :=
  put (put w 11 (op.plus (w 2) 16)) 10 (op.plus (w 19) 0)

def checked (op : Alu) (w : Registers) (id : Nat) :=
  let t := put (put w 11 id) 12 (op.ltU id 2)
  put t 10 (op.mask (w 10) (t 12))

structure Code (text : List Nat) (policy compact : Nat) : Prop where
  leaf : Link.Leaf text compact rsCompactBytes
  args : ∀ op w, runSegment (loadLinked text 0) op 2 (policy+844) w =
    .tail (address (policy+846)) (setup op w)
  target : Replay.callTarget (loadLinked text 0) (policy+846) = some (address compact)
  check : ∀ op w, runSegment (loadLinked text 0) op 4 (policy+848) w =
    .read 8 (op.plus (w 2) 16) fun id =>
      let t := checked op w id
      if t 10 = 0 then .tail (address (policy+988)) t else .tail (address (policy+852)) t
  select : ∀ w, runSegment (loadLinked text 0) rv 1 (policy+852) w =
    if w 11 = 0 then .tail (address (policy+1070)) w else .tail (address (policy+853)) w
  zero : ∀ w, runSegment (loadLinked text 0) rv 1 (policy+1070) w =
    .tail (address (policy+1071)) (put w 12 32)
  one : ∀ w, runSegment (loadLinked text 0) rv 2 (policy+853) w =
    .tail (address (policy+1071)) (put w 12 66)
  store : ∀ op w, runSegment (loadLinked text 0) op 5 (policy+1071) w =
    .write 4 (op.plus (w 8) 328) (op.low (w 11))
      (.write 4 (op.plus (w 8) 332) (op.low (w 12))
      (.write 8 (op.plus (w 8) 336) 0
      (.write 8 (op.plus (w 8) 344) 0
        (.tail (address (policy+988)) w))))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Curve.Named
