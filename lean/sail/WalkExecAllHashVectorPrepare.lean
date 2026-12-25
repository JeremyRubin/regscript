import WalkExecAllHashVectorFee
import WalkExecAllHashVectorRead

/-! A funded HASH either rejects while preparing the vector or reaches
  the digest call with the exact expanded spans and debited balance. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl Verifier CSource.Charge HashOp

variable {e : Main} {v w t u : Registers} {s : Cpu} {m a z : RAM}
  {k : Scope} {lengths storage slots pos cursor i fuel pc start : Nat}
  {site : BatchId.Site} {sites : BaseSites} {policy take reader writer cell : Nat}
  {work : Work} {calls : UInt32} {st : State} {parts : List Bytes}
  {sel : UInt8} {tags rest : Bytes}
  {b : UInt8} {slot len : Nat}

variable {svc : Link.Services} {width : Nat} {out : Option (List Bytes × State)}

theorem BaseHandler.vectorPrepare
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (layout : HashOp.Layout (loadLinked e.text 0) start)
    (length : LengthCode (loadLinked e.text 0) start)
    (fee : FeeCode (loadLinked e.text 0) start)
    (code : VectorCallCode (loadLinked e.text 0) start writer)
    (services : InstalledServices e svc)
    (caller : SliceCaller e v (e.start+356) b a)
    (abi : BaseArgs e.v v e.start b)
    (frame : HashOp.Active e.domain v u (e.start+356) a)
    (slots : HashSlots e v u 32) (size : readLE a 1 (HashOp.base v+1192) = width)
    (returned : SegmentReturn e s u (start+43) lengths storage k pos rest a calls cursor out) :
    VectorResult e svc s lengths storage k pos rest b start width calls cursor
      (out.bind fun (parts, st) => vectorFee parts st) := by
  cases out with
  | none =>
    obtain ⟨m, answer, saved, kept⟩ := returned
    obtain ⟨_, _, live, failed, step⟩ := slots.resume abi frame answer saved
    exact handler.hashReject (caller.keep (saved.spills slots.toSegmentArgs)) kept
      (length.reject layout handler.move.image step live failed)
  | some value =>
    obtain ⟨parts, st⟩ := value
    obtain ⟨m, work, current, answer, count⟩ := returned
    obtain ⟨_, _, live, ok, step⟩ := slots.resume abi frame answer current.saved
    have kept := caller.keep (current.saved.spills slots.toSegmentArgs)
    exact handler.chargeVector layout length fee code services kept abi slots current
      (slots.width abi current.saved size) live ok count step

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
