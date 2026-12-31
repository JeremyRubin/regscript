import WalkExecAllShaResolve

/-! The implicit state borrows the first linked SPECSTR row. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl CSource.Charge
variable {e : Main} {k : Scope} {st : State} {s : Cpu} {w t u : Registers}
  {a z m : RAM} {lengths storage slots pos cursor fuel ext pc : Nat}
  {work : Work} {calls : UInt32} {args rest : Bytes}
  {policy writer cell take reader : Nat} {sites : BaseSites} {site : BatchId.Site}
open ExtensionOp ExtensionOp.Stream Extensions.StreamingSha
variable {f : Fields} {v : Registers}
variable {domain : Nat → Prop} {text : List Nat} {source segments : Nat}

theorem BaseHandler.streamResolve
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (code : Stream.SourceCode (loadLinked e.text 0) ext sites.source segments)
    (layout : ExtensionOp.Layout (loadLinked e.text 0) ext)
    (back : address (ext+227) < 2^64)
    (bytes : e.bytes = rodata)
    (below : 0x1bbe0 ≤ e.v 2-execStackDepth)
    (wire : Encoding args f)
    (ready : WriteState e lengths storage k pos rest st m work calls cursor)
    (caller : WalkCaller e.domain e.v w t e.caller e.pc m e.site e.owner)
    (machine : t 10 = e.v 10)
    (frame : StreamFrame e.domain t u (e.start+144) m f)
    (count : u 10 = f.count)
    (hit : Link.AtPC e.text e.domain s fuel (ext+213) u m) :
    Resolved e s w t ext lengths storage k pos rest st work calls cursor f
      (streamSource st k.ids.head? f) := by
  have entry := handler.ctrl.entry
  have sp := caller.inner.top.trans caller.args.sp
  have := frame.stack.top
  have rom := ready.state.rom.toRodata
  rw [handler.origin, bytes] at rom
  obtain ⟨v, live, size, tag, next⟩ := frame.init code handler.move.image rom wire count hit
  have current := ready.scratch (z := ivSpan t m) entry handler.space handler.arena handler.origin
    (fun i away => ivSpan.keep (by omega))
  have saved := caller.keep (a := ivSpan t m) (fun i lo => ivSpan.keep (by omega))
  by_cases state : f.state = 32
  · rw [if_pos state] at next
    rw [streamSource, if_pos state]
    refine ⟨_, _, _, 0x1b974, current, saved, live, size, ?_, next⟩
    have data := InitialState.borrow (id := 16) rom exec_initial_rom.1 (by decide)
    have row : encode initial = InitialState.bytes rodata 0 :=
      Option.some.inj (exec_initial_rom.2 ⟨0, by decide⟩)
    change SourceOp.Borrow _ m 0x1b974 (InitialState.bytes rodata 0) at data
    rw [← row] at data
    have len : (encode initial).length = 40 := by rw [row, InitialState.length]
    have := entry.machine
    have := entry.top
    have := entry.high
    constructor
    · exact (read_same _ _ (fun i lo hi => store_outside _ _ _ _ _ (by omega))).trans
        (read_store _ _ _ _ (by decide))
    · rw [len]; exact read_store _ _ _ _ (by decide)
    · apply data.keep
      rw [len]; exact fun i lo hi => ivSpan.keep (by omega)
    · rw [len]; unfold SegmentValid SourceOp.MeterClear; omega
    rw [len]; decide
  rw [if_neg state] at next
  exact handler.streamExplicit code layout back current saved machine live next tag state

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
