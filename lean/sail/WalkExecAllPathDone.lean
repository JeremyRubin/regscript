import WalkExecAllHashState
import WalkExecAllHashWrite
import WalkExecAllHashVectorInvoke
import WalkExecAllServiceRun
import ExecHashPathReturn
import ExecHashVectorCall

/-! PATH can return the original node only when neither a leaf nor
  a parent was hashed. In that case the two counter stores preserve
  all bytes, including any borrowed value. Otherwise the writer reads
  the current digest in the hash frame. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

open ReleaseBatch ReleaseControl Verifier CSource.Charge HashOp

variable {e : Main} {v w : Registers} {s : Cpu} {m a z : RAM}
  {k : Scope} {lengths storage slots pos cursor start pc fuel p : Nat}
  {site : BatchId.Site} {sites : BaseSites} {policy take reader writer cell : Nat}
  {work : Work} {calls : UInt32} {st : State} {xs rest : Bytes} {b : UInt8}
  {depth leaf blocks total : Nat} {svc : Link.Services}
  {effects : ReleaseControl.Effects State} {defs : List Routine}

def PathScratch (v : Registers) (a m : RAM) :=
  ∀ j, j < HashOp.base v+16 ∨ HashOp.base v+264 ≤ j → a j = m j

theorem PathScratch.refl (v : Registers) (m : RAM) : PathScratch v m m := fun _ _ => rfl

theorem PathScratch.trans (last : PathScratch v z a) (first : PathScratch v a m) :
    PathScratch v z m :=
  fun i away => (last i away).trans (first i away)

variable (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)

include handler

private theorem BaseHandler.pathScratch
    (caller : SliceCaller e v pc b m)
    (ready : WriteState e lengths storage k pos rest st m work calls cursor)
    (same : PathScratch v a m) :
    SliceCaller e v pc b a ∧ WriteState e lengths storage k pos rest st a work calls cursor := by
  have := caller.sp
  have := handler.space.room
  have top : HashOp.base v+1328 = v 2 := by unfold HashOp.base; omega
  exact ⟨caller.keep (fun i region => same i (by omega)),
    ready.scratch handler.ctrl.entry handler.space handler.arena handler.origin
      (fun i away => same i (by omega))⟩

theorem BaseHandler.pathFailed
    (caller : SliceCaller e v pc b m)
    (ready : WriteState e lengths storage k pos rest st m work calls cursor)
    (same : PathScratch v a m)
    (answer : PolicyOp.Answer e.text e.domain s v pc a false) : e.result none s := by
  obtain ⟨saved, current⟩ := handler.pathScratch caller ready same
  exact handler.hashReject saved current.kept answer

theorem BaseHandler.pathDone
    (layout : HashOp.Layout (loadLinked e.text 0) start)
    (code : PathReturnCode (loadLinked e.text 0) start)
    (vector : VectorCallCode (loadLinked e.text 0) start writer)
    (store : HashOp.WriteCode (loadLinked e.text 0) start)
    (write : StepWriter e lengths storage writer)
    (caller : SliceCaller e v pc b m) (abi : BaseArgs e.v v e.start b)
    (ready : WriteState e lengths storage k pos rest st m work calls cursor)
    (same : PathScratch v a m) (frame : HashOp.Frame e.domain v w pc a)
    (machine : w 9 = v 10) (dst : w 8 = v 13) (levels : w 20 = depth)
    (counts : PathCounts v a total depth leaf) (span : w 18 = xs.length)
    (amount : blocks = pathBlocks total xs.length depth leaf)
    (fits : xs.length ≤ total) (cap : total ≤ 1024)
    (hit : (Link.AtPC e.text e.domain s fuel (start+450) w a ∧
        readLE a 8 (HashOp.base v+120) = p ∧ readLE a 8 (HashOp.base v+128) = xs.length) ∨
      (Link.AtPC e.text e.domain s fuel (start+452) w a ∧ w 12 = p ∧ w 13 = xs.length))
    (limit : depth ≤ 127) (flag : leaf ≤ 1)
    (value : SourceOp.Borrow e.domain a p xs) (size : xs.length ≤ 32)
    (source : p = HashOp.base v+48 ∨
      (depth+leaf = 0 ∧ blocks = 0 ∧ ∀ u, WriterSource e u p xs)) :
    ServiceRun svc (e.model (invariant e (Cells e lengths storage)) effects defs) s
      (writeValue {st with
        hashCalls := st.hashCalls+(depth+leaf)
        hashBlocks := st.hashBlocks+blocks} b xs)
      (e.live (invariant e (Cells e lengths storage)) k pos rest) := by
  obtain ⟨saved, current⟩ := handler.pathScratch caller ready same
  have data := handler.machine abi current.state.budget
  have above := data.above
  have room : v 10+36 ≤ 2^64 := by have := data.room; omega
  have := frame.stack.top
  have clear : depth+leaf = 0 ∧ blocks = 0 ∨ p+xs.length ≤ v 10+28 ∨ v 10+36 ≤ p := by
    rcases source with stack | ⟨zero, empty, _⟩
    · exact .inr (.inl (by omega))
    exact .inl ⟨zero, empty⟩
  obtain ⟨u, target⟩ : ∃ u, HashOp.Write e.text e.domain s v u pc writer (start+252)
      (hashReceipt v a (depth+leaf) blocks) p xs := by
    rcases hit with ⟨step, ptr, len⟩ | ⟨step, ptr, len⟩
    · exact code.last vector.call handler.move.image step frame machine dst levels ptr len
        span counts amount fits cap above room data.mapped limit flag value clear
    exact code.result vector.call handler.move.image step frame machine dst levels ptr len
      span counts amount fits cap above room data.mapped limit flag value clear
  rw [hashReceipt.machine abi.machine] at target
  have charged := current.hashed handler (depth+leaf) blocks
  have entry := handler.ctrl.entry
  have := entry.top
  have := entry.high
  have := entry.machine
  have after := saved.keep (a := hashReceipt e.v a (depth+leaf) blocks)
    (fun i region => hashReceipt.outside _ _ _ _ _ (by omega))
  refine Run.services (charged.finishHash handler.control entry write after layout store
    target ?_ (by omega))
  rcases source with stack | ⟨_, _, original⟩
  · have := target.sp
    have := abi.sp
    exact fun _ => .inl (by omega)
  exact original u

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
