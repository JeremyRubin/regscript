import WalkExecAllSegmentDecode
import WalkExecAllSegmentEnter

/-! Enter the shared selector traversal with an already decoded count. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl Verifier CSource.Charge SegmentOp

variable {e : Main} {v w t u : Registers} {s : Cpu} {m a z : RAM}
  {k : Scope} {lengths storage slots pos cursor i fuel pc start : Nat}
  {site : BatchId.Site} {sites : BaseSites} {policy take reader writer cell : Nat}
  {work : Work} {calls : UInt32} {st : State} {parts : List Bytes}
  {sel : UInt8} {tags rest : Bytes}

theorem BaseHandler.segmentList
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (code : SegmentCode (loadLinked e.text 0) sites.segments start sites.source)
    (args : SegmentArgs e v) (top : v 2+288 ≤ e.v 2)
    (fits : ∀ i, v i < 2^64) (link : v 1 = address pc) (count : v 14 = tags.length)
    (ready : WriteState e lengths storage k pos (tags++rest) st m work calls cursor)
    (hit : Link.AtPC e.text e.domain s fuel start v m) :
    SegmentReturn e s v pc lengths storage k (pos+tags.length) rest m calls cursor
      (SegmentOp.decode k.ids.head? tags st) := by
  obtain ⟨_, _, loop⟩ := code.loops
  obtain ⟨current, frame, step⟩ := handler.segmentFrame code.listPush ready args top fits link
    rfl hit
  have := handler.ctrl.entry.high
  have := handler.ctrl.entry.top
  have := handler.ctrl.entry.machine
  have := args.machine
  have := args.destHi
  exact handler.segmentDecode loop args count current
    (code.list.enter loop.charge loop.layout handler.move.image step frame
      (current.machine handler args) args.destLo (by omega))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
