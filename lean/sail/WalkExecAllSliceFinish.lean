import WalkExecAllSliceOutput

/-! The program path borrows from the full decoded leaf. Both paths
  resume through the caller that selected the slice form. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl Verifier CSource.Charge

variable {e : Main} {k : Scope} {st : State} {s : Cpu} {w t : Registers}
  {m : RAM} {lengths storage slots pos cursor fuel pc off : Nat}
  {b : UInt8} {f : ReleaseSliceFields.Fields}
  {work : Work} {calls : UInt32} {rest : Bytes}
  {policy writer slice take reader : Nat}
  {site : BatchId.Site} {effects : ReleaseControl.Effects State} {defs : List Routine}

theorem WriteState.programSlice
    (ready : WriteState e lengths storage k pos rest st m work calls cursor)
    (entry : DequeCaller e.domain e.v e.caller e.pc)
    (length : readLE e.initial 8 (e.v 10+80) = e.program.length)
    (caller : SliceCaller e t pc b m)
    (layout : SliceOp.Layout (loadLinked e.text 0) slice)
    (write : SliceOp.WriteCode (loadLinked e.text 0) slice writer) (image : Link.Image e.text)
    (hit : Link.AtPC e.text e.domain s fuel (slice+199) w m)
    (live : SliceOp.Charged e.domain t w pc m f off)
    (program : f.program = true) (bound : off+f.length < 2^23) :
    Link.ThroughMemory e.text e.domain
      (SliceOutput e t pc slice writer m (sliceValue e.program k.ids.head? f off st)) s := by
  have wire := ready.state.driver.data.bytes
  have ptr : readLE m 8 (t 10+72) = e.caller 11 := by
    rw [caller.machine]
    exact ready.state.driver.data.programBase
  have size : readLE m 8 (t 10+80) = e.program.length := by
    rw [caller.machine]
    refine (read_same _ _ ?_).trans length
    exact fun i lo hi => ready.metadata.pointer i (.inr (.inr ⟨by omega, hi⟩))
  have machine := caller.machine.trans entry.machine
  have run := write.fromProgram (program := e.program) layout image hit live program bound
    (by rw [machine]; exact entry.room) (by rw [machine]; exact entry.mapped) ptr size
    ⟨wire.range, wire.mapped, wire.bytes⟩
  refine Link.ThroughMemory.done ⟨m, fun _ _ => rfl, ?_⟩
  rw [sliceValue, if_pos program]
  by_cases valid : off+f.length ≤ e.program.length
  · rw [if_pos valid] at run ⊢
    obtain ⟨u, call⟩ := run
    refine ⟨u, _, call, ?_⟩
    intro _
    refine .inr (.inr (.inl ⟨by omega, ?_⟩))
    rw [List.length_take, List.length_drop]
    omega
  rw [if_neg valid] at run ⊢
  exact run

theorem WriteState.finishSlice {value : Option Bytes}
    (ready : WriteState e lengths storage k pos rest st m work calls cursor)
    (control : ControlCode e.text e.bytes e.addr e.site e.start site policy take reader)
    (entry : DequeCaller e.domain e.v e.caller e.pc)
    (space : MoveSpace e.domain e.v (e.caller 11) e.program.length e.bytes.length e.workspace e.width)
    (arena : ArenaSpace e.domain e.v e.workspace slots e.width)
    (origin : e.addr = 0x1bca0) (write : StepWriter e lengths storage writer)
    (caller : SliceCaller e t pc b m)
    (layout : SliceOp.Layout (loadLinked e.text 0) slice)
    (store : SliceOp.WriteCode (loadLinked e.text 0) slice writer)
    (fits : ∀ xs, value = some xs → xs.length ≤ 520)
    (result : Link.ThroughMemory e.text e.domain (SliceOutput e t pc slice writer m value) s) :
    Run (e.model (invariant e (Cells e lengths storage)) effects defs) s
      (value.bind (writeValue st b))
      (e.live (invariant e (Cells e lengths storage)) k pos rest) := by
  apply Link.ThroughMemory.bind result
  rintro back ⟨a, same, out⟩
  have := caller.sp
  have current := ready.scratch (z := a) entry space arena origin
    (fun i away => same i (by unfold SliceOp.base SliceOp.bottom; omega))
  have saved := caller.keep (a := a) (fun i live => same i (by omega))
  cases value with
  | none =>
    have status := saved.status (ok := false) (fun _ _ => rfl) out
    have failed := status.failed control.finish.status control.finish.image (by decide) (by decide)
    exact Link.ThroughMemory.done ⟨a,
      failed.free control.finish.status control.finish.exit control.finish.image, current.kept,
      by simp⟩
  | some xs =>
    obtain ⟨u, p, call, source⟩ := out
    have := call.sp
    have := call.stack.bottom_eq
    have invoke : WriteCall e back u a writer (slice+329) (b.toNat%16) p xs :=
      ⟨call.fits, call.link, call.arg.trans caller.machine, call.dst.trans caller.dst,
        call.ptr, call.len, call.value, call.hit⟩
    apply WriteOutcome.finish (write current invoke (by omega) source (fits xs rfl)) control entry
    intro done r ok returned spills kept
    exact saved.status spills (store.finish layout control.finish.image call returned
      (fun i lo hi => kept i lo (by omega)))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
