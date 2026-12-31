import WalkExecAllShaBudget

/-! Both the digest callback and the continuation return a complete
  result. Only a final digest is truncated by the writer. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

open ReleaseBatch ReleaseControl Verifier CSource.Charge

set_option maxRecDepth 32768
set_option maxHeartbeats 1200000

variable {e : Main} {lengths storage slots start policy take reader writer cell ext word : Nat}
  {site : BatchId.Site} {sites : BaseSites} {defs : List Routine}
  {ctx : Extensions.TxGet.Context} {host : ReleaseMachine.Host}
  {k : Scope} {pos cursor fuel : Nat} {b : UInt8} {args rest : Bytes} {work : Work}
  {calls : UInt32} {w t u : Registers} {a m z : RAM} {s : Cpu} {st : State}

open ExtensionOp ExtensionOp.Stream Extensions.StreamingSha

variable {v : Registers} {sha : Nat} {svc : Link.Services} {f : Fields} {raw out : Bytes}
  {parts : List Bytes} {effects : ReleaseControl.Effects State}
structure StreamOutput (e : Main) (t v : Registers) (m : RAM) (f : Fields)
    (raw : Bytes) (parts : List Bytes) (out : Bytes) : Prop where
  frame : ExtensionOp.Frame e.domain t v (e.start+144) m
  machine : v 8 = t 10
  dst : v 9 = t 13
  blocks : v 23 = streamBlocks f raw parts
  update : rv.signedKey (v 22) ≥ rv.signedKey 0 ↔ streamFinal f = false
  width : readLE m 1 (ExtensionOp.base t+1237) = f.width
  size : v 13 = out.length
  value : SourceOp.Borrow e.domain m (ExtensionOp.base t+17) out

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
