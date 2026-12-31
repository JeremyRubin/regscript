import WalkExecAllSegmentDecode
import WalkExecAllSegmentEnter
import ExecSegmentStream

/-! Resolve the machine's workspace pointer before sharing the resident
  selector traversal. The input count comes from the stream header. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

open ReleaseBatch ReleaseControl Verifier CSource.Charge SegmentOp

set_option maxRecDepth 32768
set_option maxHeartbeats 1200000

variable {e : Main} {v : Registers} {s : Cpu} {m : RAM}
  {k : Scope} {lengths storage slots pos cursor fuel pc start : Nat}
  {site : BatchId.Site} {sites : BaseSites} {policy take reader writer cell : Nat}
  {work : Work} {calls : UInt32} {st : State} {tags rest : Bytes}

theorem BaseHandler.streamSegments
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (code : StreamCode (loadLinked e.text 0) start sites.source)
    (external : readLE e.initial 8 e.workspace = 0)
    (args : SegmentArgs e (streamArgs v)) (top : v 2+288 ≤ e.v 2)
    (fits : ∀ i, v i < 2^64) (link : v 1 = address pc) (count : v 12 = tags.length)
    (ready : WriteState e lengths storage k pos (tags++rest) st m work calls cursor)
    (hit : Link.AtPC e.text e.domain s fuel start v m) :
    SegmentReturn e s (streamArgs v) pc lengths storage k (pos+tags.length) rest m calls cursor
      (SegmentOp.decode k.ids.head? tags st) := by
  obtain ⟨_, loop⟩ := code.loop
  obtain ⟨current, frame, step⟩ := handler.segmentFrame code.push ready args top fits link rfl hit
  have data := current.machine handler args
  have ptr : readLE (SegmentOp.saved .stream v m) 8 (v 10) = e.workspace := by
    change readLE _ _ (streamArgs v 10) = _
    rw [args.machine]
    exact current.ready.cells.regs.fields.pointer
  have := handler.endPtr
  have := handler.gap
  obtain ⟨_, warm, entered⟩ := code.entry.resident handler.move.image step frame
    (fun i lo hi => data.mapped i lo (by change i < v 10 + 352; omega)) ptr
    (fun i lo hi => handler.arena.mapped i lo (by unfold workspaceSize; omega))
    (by omega) (handler.residentReads external current.ready)
  have := handler.ctrl.entry.high
  have := handler.ctrl.entry.top
  have := handler.ctrl.entry.machine
  have := args.machine
  have := args.destHi
  exact handler.segmentDecode loop args count current
    (code.entry.enter loop.charge loop.layout handler.move.image entered warm
      data args.destLo (by omega))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
