import ExecProductWrite
import WalkExecAllWritePrepare
import WalkExecAllProductRead

/-! The high write can change registers or the head bank, so the low
  write runs on the returned cells and memory. A failed high write
  returns immediately, without touching the low destination. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl Verifier CSource.Charge

variable {e : Main} {k : Scope} {st : State} {s : Cpu} {w t u q : Registers}
  {a m : RAM} {lengths storage slots pos cursor : Nat} {b highByte : UInt8}
  {work : Work} {calls : UInt32} {rest : Bytes}
  {policy byte writer slice bank take reader fuel ret total : Nat}
  {site : BatchId.Site} {effects : ReleaseControl.Effects State} {defs : List Routine}

private theorem WriteState.productWord
    (ready : WriteState e lengths storage k pos rest st m work calls cursor)
    (entry : DequeCaller e.domain e.v e.caller e.pc)
    (space : MoveSpace e.domain e.v (e.caller 11) e.program.length e.bytes.length e.workspace e.width)
    (arena : ArenaSpace e.domain e.v e.workspace slots e.width)
    (origin : e.addr = 0x19188) (write : StepWriter e lengths storage writer)
    (saved : WalkCaller e.domain e.v w t e.caller e.pc m e.site e.owner)
    (arg : t 10 = e.v 10)
    (call : ProductOp.Write e.text e.domain s t u (e.start+412) writer ret a (b.toNat%16)
      (ReleaseWords.word total))
    (same : ∀ i, i < ProductOp.base t+16 ∨ ProductOp.base t+24 ≤ i → a i = m i) :
    WalkCaller e.domain e.v w t e.caller e.pc a e.site e.owner ∧
      Link.ThroughMemory e.text e.domain (WriteOutcome e lengths storage k pos rest work calls
        cursor u ret a (writeValue st b (ReleaseWords.word total))) s := by
  have := saved.inner.top.trans saved.args.sp
  have := call.stack.top
  have := call.sp
  have size : (ReleaseWords.word total).length = 8 := by simp [ReleaseWords.word]
  have current := ready.scratch (z := a) entry space arena origin (fun i away => same i (by omega))
  refine ⟨saved.keep (fun i live => same i (by omega)), ?_⟩
  exact write (p := ProductOp.base t+16) current ⟨call.fits, call.link,
    call.arg.trans arg, call.dst, call.ptr, call.len, call.value, call.hit⟩
    (by omega) (fun _ => .inl (by omega)) (by omega)

theorem WriteState.product {product : Nat}
    (ready : WriteState e lengths storage k pos rest st m work calls cursor)
    (packed : PackedCode e.text e.start byte policy slice product bank)
    (control : ControlCode e.text e.bytes e.addr e.site e.start site policy take reader)
    (entry : DequeCaller e.domain e.v e.caller e.pc)
    (space : MoveSpace e.domain e.v (e.caller 11) e.program.length e.bytes.length e.workspace e.width)
    (arena : ArenaSpace e.domain e.v e.workspace slots e.width)
    (origin : e.addr = 0x19188) (write : StepWriter e lengths storage writer)
    (layout : ProductOp.Layout (loadLinked e.text 0) product)
    (writerCode : ProductOp.WriteCode (loadLinked e.text 0) product writer)
    (saved : WalkCaller e.domain e.v w t e.caller e.pc m e.site e.owner)
    (arg : t 10 = e.v 10) (dst : t 13 = b.toNat%16)
    (frame : ProductOp.Frame e.domain t q (e.start+412) m)
    (machine : q 9 = t 10) (dest : q 8 = t 13)
    (low : q 20 = total%2^64) (high : q 21 = total/2^64)
    (slot : readLE m 1 (ProductOp.base t+15) = highByte.toNat%16)
    (hit : Link.AtPC e.text e.domain s fuel (product+228) q m) :
    Run (e.model (invariant e (Cells e lengths storage)) effects defs) s
      ((writeValue st highByte (ReleaseWords.word (total/2^64))).bind fun middle =>
        writeValue middle b (ReleaseWords.word total))
      (e.live (invariant e (Cells e lengths storage)) k pos rest) := by
  have image := control.finish.image
  have top := saved.inner.top.trans saved.args.sp
  obtain ⟨u, a, first, value, same⟩ :=
    writerCode.first image hit frame machine dest low high slot
  obtain ⟨outer, run⟩ := ready.productWord entry space arena origin write saved arg first same
  apply Link.ThroughMemory.bind run
  intro back outcome
  cases result : writeValue st highByte (ReleaseWords.word (total/2^64)) with
  | none =>
    rw [result] at outcome
    apply Link.ThroughMemory.done
    apply outcome.reject control
    intro r call spills kept
    exact productStatus packed outer spills
      (writerCode.abort layout image first call (fun i lo hi => kept i lo (by omega)))
  | some middle =>
    rw [result] at outcome
    obtain ⟨r, call, spills, kept, current⟩ := outcome
    change WriteState e lengths storage k pos rest middle r work calls cursor at current
    obtain ⟨v, z, second, unchanged⟩ := writerCode.next image first value call
      (fun i lo hi => kept i lo (by omega))
    rw [dst] at second
    obtain ⟨last, finish⟩ := current.productWord entry space arena origin write
      (outer.keep spills) arg second unchanged
    apply WriteOutcome.finish finish control entry
    intro done y ok returned safe stable
    exact productStatus packed last safe
      (writerCode.finish layout image second returned (fun i lo hi => stable i lo (by omega)))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
