import WalkExecAllSegmentState

/-! The segment routine writes the count behind the descriptor array.
  On success the returned state records both charges and all bank pops. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl Verifier CSource.Charge SegmentOp

variable {e : Main} {v w t u : Registers} {s : Cpu} {m a z : RAM}
  {k : Scope} {lengths storage slots pos cursor i fuel pc start : Nat}
  {site : BatchId.Site} {sites : BaseSites} {policy take reader writer cell : Nat}
  {work : Work} {calls : UInt32} {st : State} {parts : List Bytes}
  {sel : UInt8} {tags rest : Bytes}

structure SegmentCall (e : Main) (v t : Registers) : Prop extends SegmentArgs e v where
  sp : v 2 = BaseOp.base t
  buffer : v 12 = BaseOp.base t+536
  dest : v 13 = BaseOp.base t+1568

def SegmentReturn (e : Main) (s : Cpu) (v : Registers) (pc lengths storage : Nat)
    (k : Scope) (pos : Nat) (wire : Bytes) (a : RAM) (calls : UInt32) (cursor : Nat) :
    Option (List Bytes × State) → Prop
  | none => SegmentFailed e s v pc a
  | some (parts, st) => ∃ m work,
      SegmentState e v lengths storage k pos wire st m a work calls cursor parts ∧
      PolicyOp.Answer e.text e.domain s v pc m true ∧ readLE m 8 (v 13) = parts.length

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
