import WalkExecAllSliceOutput
import WalkExecAllPairRetained
import ExecSliceScalar
import ExecSliceSource

/-! A scalar slice resolves the operand from the current cells and
  ordinal. The source descriptor and the padded output both stay
  inside the saved slice frame. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

open SliceOp (sliceOut)

set_option maxRecDepth 32768
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl Verifier CSource.Charge

variable {e : Main} {k : Scope} {st : State} {s : Cpu} {w t : Registers} {m : RAM}
  {lengths storage slots pos cursor fuel pc off : Nat} {b : UInt8} {f : ReleaseSliceFields.Fields}
  {work : Work} {calls : UInt32} {rest : Bytes} {policy operand source writer cell slice : Nat}

theorem WriteState.scalarSlice
    (ready : WriteState e lengths storage k pos rest st m work calls cursor)
    (ctrl : Control e (Cells e lengths storage))
    (move : PolicyOp.Move.Linked e.text e.bytes policy operand source writer cell)
    (access : SourceOp.AccessCode (loadLinked e.text 0) source)
    (space : MoveSpace e.domain e.v (e.caller 11) e.program.length e.bytes.length e.workspace e.width)
    (arena : ArenaSpace e.domain e.v e.workspace slots e.width)
    (gap : e.workspace+workspaceSize slots e.width ≤ e.v 2-execStackDepth ∨ e.v 2+22576 ≤ e.workspace)
    (endPtr : e.workspace+(3080+15*e.width) < 2^64)
    (rom : 0x1b844 ≤ 0x1b4f0+e.bytes.length) (origin : e.addr = 0x1b4f0)
    (caller : SliceCaller e t pc b m)
    (layout : SliceOp.Layout (loadLinked e.text 0) slice)
    (src : SliceOp.SourceCode (loadLinked e.text 0) slice source)
    (range : SliceOp.RangeCode (loadLinked e.text 0) slice)
    (pad : SliceOp.PadCode (loadLinked e.text 0) slice)
    (bits : SliceOp.BitsCode (loadLinked e.text 0) slice)
    (write : SliceOp.WriteCode (loadLinked e.text 0) slice writer)
    (hit : Link.AtPC e.text e.domain s fuel (slice+122) w m)
    (live : SliceOp.Charged e.domain t w pc m f off)
    (scalar : f.program = false) (bound : off+f.length < 2^16)
    (positive : 0 < f.width) (max : f.width ≤ 255) (lenBound : f.length ≤ 255) :
    Link.ThroughMemory e.text e.domain
      (SliceOutput e t pc slice writer m (sliceValue e.program k.ids.head? f off st)) s := by
  have room : t 10+352 ≤ 2^64 := by
    rw [caller.machine, ctrl.entry.machine]
    exact ctrl.entry.room
  obtain ⟨u, _, invoked, machine, out, args, next⟩ :=
    src.invoke write move.image hit live scalar room
  have target := machine.trans caller.machine
  have := live.stack.top
  have := caller.sp
  have scratch : e.v 2-writerDepth ≤ u 12 ∧ u 12+16 ≤ e.v 2 := by omega
  have := space.rom
  have state := ready.state
  rw [origin] at state
  have inputs := state.operandInputs ctrl.entry move.constants (by omega)
    (a := m) (fun _ _ _ => rfl) target scratch
  have ordinal := ready.frames.ordinal ready.idle
  unfold sliceValue
  rw [if_neg (by simp [scalar])]
  cases value : SourceOp.value st.registers st.banks k.ids.head? f.selector with
  | none =>
    have missing := ctrl.reads ready.cells (RangeWrites.refl _ _) target scratch move.select access
      move.image next args inputs
    rw [ordinal, value] at missing
    obtain ⟨_, _, saved, zero, stopped⟩ := missing
    have held := invoked.toActive.keep saved (fun _ _ _ => rfl)
    exact .done ⟨m, fun _ _ => rfl, range.reject layout move.image stopped held zero⟩
  | some xs =>
    obtain ⟨p, back, borrow, _, ptr⟩ := ready.cells.resolve ctrl.entry space rom arena gap endPtr
      (RangeWrites.refl _ _) ordinal value (RangeWrites.refl _ _) target scratch move.select access
      move.image next args inputs
    obtain ⟨_, r, saved, one, reached⟩ := back
    let a := SourceOp.output u p xs.length m
    have held : SliceOp.Active e.domain t r pc a :=
      invoked.toActive.keep saved (fun i lo _ => SourceOp.output.keep (by omega))
    have kept : ∀ i, i < SliceOp.base t ∨ t 2 ≤ i → a i = m i :=
      fun i away => SourceOp.output.keep (by omega)
    have apart : xs.length ≠ 0 → p+xs.length ≤ SliceOp.base t ∨ t 2 ≤ p := by
      intro used
      have safe := (ptr.retained ready.cells ctrl.entry space rom caller.sp caller.reader used).1
      unfold PolicyOp.base at safe
      omega
    have := borrow.room
    obtain ⟨pointer, sizeSlot⟩ := SourceOp.output.fields (m := m) (v := u)
      (show p < 2^64 by omega) (show xs.length < 2^64 by omega)
    rw [out] at pointer sizeSlot
    have result := range.scalar pad bits write layout move.image reached held
      ((saved 20 rfl).trans invoked.width) ((saved 18 rfl).trans invoked.length)
      ((saved 21 rfl).trans invoked.start) ((saved 22 rfl).trans invoked.bytes)
      ((saved 19 rfl).trans invoked.amount) one pointer sizeSlot borrow apart
      (ready.cells.sourceBound arena _ _ _ value) bound positive max lenBound
    apply result.map
    intro stateBack step
    simp only [Option.bind_some]
    cases output : sliceOut xs f.bytes off f.length f.width with
    | none =>
      rw [output] at step
      exact ⟨a, kept, step⟩
    | some ys =>
      rw [output] at step
      obtain ⟨q, z, call, same⟩ := step
      refine ⟨z, fun i away => (same i away).trans (kept i away), q, SliceOp.base t, call, ?_⟩
      have := sliceOut.length output
      exact fun _ => Or.inl ⟨Nat.le_of_eq call.sp, by omega⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
