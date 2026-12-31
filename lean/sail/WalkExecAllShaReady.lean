import WalkExecAllShaResolve
import ExecStreamChargeCode

/-! Live operands at the compression cost check after summing all resolved spans. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

open BatchId Verifier

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl CSource.Charge
variable {e : Main} {t u : Registers}
  {m : RAM}
open ExtensionOp ExtensionOp.Stream Extensions.StreamingSha
variable {f : Fields}
variable {domain : Nat → Prop} {ptr : Nat}
variable {parts : List Bytes} {raw : Bytes}

structure StreamReady (e : Main) (t u : Registers) (m : RAM) (f : Fields) (ptr : Nat)
    (raw : Bytes) (parts : List Bytes) : Prop where
  frame : ExtensionOp.Frame e.domain t u (e.start+144) m
  machine : u 8 = t 10
  dst : u 9 = t 13
  count : u 18 = parts.length
  size : u 19 = raw.length
  headers : u 11 = 8 * parts.length
  length : u 10 = raw.length-40 + (if f.framed then 8 * parts.length else 0) + parts.flatten.length
  fields : Stream.Metadata t m (flag f) f.width f.count f.framed
  span : StreamSpan e t m ptr raw

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
