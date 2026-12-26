import WalkExecAllHashVectorInvoke
import WalkExecAllHashState
import WalkExecAllHashWrite
import ExecHashVectorReturn
import RegScript.Base

/-! Service replay permits any reply memory satisfying the digest
  contract. Only success updates the counters and writes a prefix. -/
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
  {effects : ReleaseControl.Effects State} {defs : List Routine}

def vectorOutput (ctx : VM.Context) (width : Nat) (b : UInt8)
    (value : List Bytes × State) : Option State :=
  let (parts, st) := value
  (VM.hashN ctx width parts.flatten).bind fun digest =>
    writeValue {st with
      hashCalls := st.hashCalls+1
      hashBlocks := st.hashBlocks+VM.blocks parts.flatten.length} b digest

theorem BaseHandler.vectorDone
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (layout : HashOp.Layout (loadLinked e.text 0) start)
    (code : VectorCallCode (loadLinked e.text 0) start writer)
    (store : HashOp.WriteCode (loadLinked e.text 0) start)
    (write : StepWriter e lengths storage writer) (bound : width ≤ 32)
    (result : VectorResult e svc s lengths storage k pos rest b start width calls cursor out) :
    ServiceRun svc (e.model (invariant e (Cells e lengths storage)) effects defs) s
      (out.bind (vectorOutput svc.context width b))
      (e.live (invariant e (Cells e lengths storage)) k pos rest) := by
  cases out with
  | none => exact Link.ThroughServices.done result
  | some value =>
    obtain ⟨parts, st⟩ := value
    obtain ⟨v, w, m, work, n, caller, abi, ready, size, req, hit, contract⟩ := result
    refine Link.ThroughServices.call hit contract ?_
    intro back t a live ram held status changes
    let reply := svc.context.sha256 parts.flatten
    have entry := handler.ctrl.entry
    have machine := handler.machine abi ready.state.budget
    have := req.stack.top
    have := abi.sp
    have := entry.top
    have := entry.high
    have := entry.machine
    have := abi.machine
    have current := ready.scratch (z := a) entry handler.space handler.arena handler.origin
      (fun i away => changes.1 i (by omega))
    have after := caller.keep (m := m) (a := a) (fun i region => changes.1 i (by omega))
    have answer := code.result layout handler.move.image req live ram held status changes size
      bound machine.above (by have := machine.room; omega) machine.mapped
    have decoded : VM.hashN svc.context width parts.flatten =
        if reply.length = 32 then some (reply.take width) else none := by
      by_cases valid : reply.length = 32 <;>
        simp [VM.hashN, ← show reply = svc.context.sha256 parts.flatten from rfl,
          guard, valid, failure]
    simp only [Option.bind_some, vectorOutput, decoded]
    by_cases valid : reply.length = 32
    · rw [if_pos valid] at answer ⊢
      obtain ⟨u, target⟩ := answer
      rw [hashReceipt.machine abi.machine] at target
      have charged := current.hashed handler 1 (VM.blocks parts.flatten.length)
      have saved := after.keep (a := hashReceipt e.v a 1 (VM.blocks parts.flatten.length))
        (fun i region => hashReceipt.outside _ _ _ _ _ (by omega))
      have small : (reply.take width).length ≤ 32 := by rw [List.length_take]; omega
      exact Run.services (charged.finishHashStack (offset := 152) (xs := reply.take width)
        handler.control entry write saved layout store target (by omega) (by omega))
    rw [if_neg valid] at answer ⊢
    exact Link.ThroughServices.done (handler.hashReject after current.kept answer)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
