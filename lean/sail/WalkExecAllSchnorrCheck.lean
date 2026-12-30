import ExecPolicySchnorr
import WalkExecAllServiceRun
import WalkExecAllPairWrite
import WalkExecAllSchnorrRead

/-! Rejoin the ordinary writer after the signature service. The
  stack argument and output byte lie below the saved walk registers. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl Verifier CSource.Charge

variable {e : Main} {k : Scope} {st : State} {s : Cpu} {w t u q : Registers}
  {a z m h : RAM} {lengths storage slots pos cursor ptr fuel pc cost : Nat}
  {b hi lo off sel : UInt8} {work : Work} {calls : UInt32} {args rest xs : Bytes}
  {policy writer cell take reader : Nat} {sites : BaseSites}
  {site : BatchId.Site} {effects : ReleaseControl.Effects State} {defs : List Routine}

variable {svc : Link.Services} {back : Cpu} {putBool : Nat} {l r msg : UInt8}
  {reply : Option Bool}

def signatureWrite (st : State) (b : UInt8) (cost : Nat) (reply : Option Bool) :=
  reply.bind fun valid =>
    writeValue {st with remaining := st.remaining-cost} b (ReleaseWords.predicate valid)

theorem BaseHandler.schnorrWrite
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (unary : PolicyOp.Unary.Code (loadLinked e.text 0) policy putBool)
    (put : PolicyOp.PutBool.Code (loadLinked e.text 0) putBool writer)
    (write : ValueWriter e lengths storage effects defs writer)
    (paid : Paid e (invariant e (Cells e lengths storage)) k pos b
      ([36,l,r,msg] ++ rest) st s a z work calls cursor w)
    (saved : WalkCaller e.domain e.v w t e.caller e.pc h e.site e.owner)
    (call : PackedCall e.domain w t (e.site+214) (e.start+357) b 36 h)
    (spills : WalkSpills e.v m h) (read : ReadStep e.v m a)
    (ready : WriteState e lengths storage k (pos+1+4) rest (dispatchState st) m
      (Batch.unitCost work) (calls+1) cursor)
    (top : PolicyOp.base t+624 = t 2) (enough : cost ≤ (dispatchState st).remaining)
    (out : PolicyOp.Schnorr.Result e.text e.domain t (e.start+357) policy putBool
      (receipt t m (bodyCost (Batch.unitCost work) cost)) reply back) :
    Run (e.model (invariant e (Cells e lengths storage)) effects defs) back
      (signatureWrite (dispatchState st) b cost reply)
      (e.live (invariant e (Cells e lengths storage)) k (pos+1+4) rest) := by
  have entry := handler.ctrl.entry
  have sp := call.top.trans saved.args.sp
  obtain ⟨held,changed,state⟩ := policyMeter (next := bodyCost (Batch.unitCost work) cost)
    entry (call.machine.trans saved.call.machine) spills read ready.state
  have current := paid.writeState (args := [36,l,r,msg]) (rest := rest)
    entry handler.space handler.arena enough changed state
  obtain ⟨p,delta,result⟩ := out
  have same : ReadStep e.v p (receipt t m (bodyCost (Batch.unitCost work) cost)) :=
    fun i away _ _ => delta i (by omega) (by omega)
  have live := current.scratch (z := p) entry handler.space handler.arena handler.origin
    (fun i away => delta i (by omega) (by omega))
  have keep : WalkSpills e.v p h :=
    fun i area => (delta i (by omega) (by omega)).trans (held i area)
  cases reply with
  | none =>
    have ctrl := handler.control
    have status := saved.packedPolicyStatus ctrl.effect keep result
    have reject : e.result none back :=
      ⟨p,(status.failed ctrl.finish.status ctrl.finish.image (by decide) (by decide)).free
        ctrl.finish.status ctrl.finish.exit ctrl.finish.image,live.kept,by simp⟩
    exact Link.ThroughMemory.done reject
  | some bit =>
    obtain ⟨_,u,written,next,args,depth,returned⟩ :=
      unaryWrite result saved call keep live.state entry handler.space handler.origin
        handler.control unary put
    have len : (ReleaseWords.predicate bit).length = 8 := by
      simp [ReleaseWords.predicate,ReleaseWords.word]
    have original : ReadStep e.v a z :=
      fun i area loc fee => (paid.writes i (by omega) loc fee).symm
    exact write (args := [36,l,r,msg]) (rest := rest) (cost := cost) paid args
      (written.trans (same.trans (changed.trans original))) next ⟨by omega,by omega⟩
      (fun _ => .inl ⟨by omega,by omega⟩) (by omega) enough returned

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
