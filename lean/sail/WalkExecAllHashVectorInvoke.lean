import WalkExecAllHashVectorInput
import WalkExecAllServiceInitial

/-! The current verifier table and the actual vector descriptors fix
  the requested digest. A rejected vector never needs a callback. -/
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

variable {svc : Link.Services} {width : Nat}

def VectorResult (e : Main) (svc : Link.Services) (s : Cpu) (lengths storage : Nat)
    (k : Scope) (pos : Nat) (rest : Bytes) (b : UInt8) (start width : Nat)
    (calls : UInt32) (cursor : Nat) : Option (List Bytes × State) → Prop
  | none => e.result none s
  | some (parts, st) =>
    ∃ v w m work n, SliceCaller e v (e.start+356) b m ∧ BaseArgs e.v v e.start b ∧
      WriteState e lengths storage k pos rest st m work calls cursor ∧
      readLE m 1 (HashOp.base v+1192) = width ∧
      VectorRequest e.domain v w (e.start+356) m start svc.user parts.length
        (VM.blocks parts.flatten.length) ∧
      Link.AtPC e.text e.domain s n svc.digestPC w m ∧
      Link.ServiceCall svc e.domain w m (start+255) svc.digestPC
        (decide ((svc.context.sha256 parts.flatten).length = 32))
        (Link.outputRAM m (HashOp.base v+136) 32 (svc.context.sha256 parts.flatten))

theorem BaseHandler.hashReject
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (caller : SliceCaller e v pc b m)
    (kept : CallerBytes e.v e.workspace e.width e.owner (storageBytes e.dir) e.initial m)
    (answer : PolicyOp.Answer e.text e.domain s v pc m false) :
    e.result none s := by
  have finish := handler.control.finish
  have stop := caller.status (fun _ _ => rfl) answer
  have failed := stop.failed finish.status finish.image (by decide) (by decide)
  exact ⟨m, failed.free finish.status finish.exit finish.image, kept, by simp⟩

theorem BaseHandler.vectorInvoke
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (code : VectorCallCode (loadLinked e.text 0) start writer)
    (services : InstalledServices e svc)
    (caller : SliceCaller e v (e.start+356) b m)
    (abi : BaseArgs e.v v e.start b)
    (slots : HashSlots e v u 32)
    (current : SegmentState e u lengths storage k pos rest st m a work calls cursor parts)
    (size : readLE m 1 (HashOp.base v+1192) = width)
    (frame : HashOp.Frame e.domain v t (e.start+356) m)
    (machine : t 9 = v 10) (dst : t 8 = v 13)
    (ptr : t 12 = readLE e.initial 8 (e.v 10+8))
    (count : t 13 = parts.length) (blocks : t 18 = VM.blocks parts.flatten.length)
    (hit : Link.AtPC e.text e.domain s fuel (start+248) t m) :
    VectorResult e svc s lengths storage k pos rest b start width calls cursor
      (some (parts, st)) := by
  have table := services.table.current current.ready.kept
  have := table.room
  obtain ⟨w, req, target⟩ := code.invoke handler.move.image hit frame machine dst ptr count blocks
    (by omega) table.mapped table.user table.digest
  exact ⟨v, w, m, work, _, caller, abi, current.ready, size, req, target,
    slots.digest abi current req⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
