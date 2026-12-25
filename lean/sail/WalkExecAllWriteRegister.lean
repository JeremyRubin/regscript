import WalkExecAllValueWriter
import WalkExecAllArgSaved
import WalkExecAllMoveStep

/-! The release writer selects a register destination from the active
  RESTORE mask. The original resident value of a protected register
  survives both its first shadow write and subsequent updates. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {e : Main} {slots lengths storage writer pc cell p : Nat} {st : State}
  {s : Cpu} {u : Registers} {m : RAM} {b : UInt8} {xs : Bytes}

/-- The register and push tail calls preserve the caller's stack.
    Their temporary registers are bounded by the actual Sail state. -/
theorem WriteCall.stack {index fuel target : Nat} {t : Registers}
    (call : WriteCall e s u m writer pc index p xs)
    (entry : DequeCaller e.domain e.v e.caller e.pc)
    (space : MoveSpace e.domain e.v (e.caller 11) e.program.length e.bytes.length e.workspace e.width)
    (sp : e.v 2-writerDepth ≤ u 2 ∧ u 2+40 ≤ e.v 2)
    (kept : Preserved u t) (link : t 1 = address pc)
    (hit : Link.AtPC e.text e.domain s fuel target t m) :
    CellWrite.Stack e.domain t pc := by
  have top := kept 2 rfl
  have := space.room
  refine ⟨?_, link, by omega, ?_⟩
  · intro i
    by_cases physical : 0 < i ∧ i < 32
    · obtain ⟨_, _, ready, _⟩ := hit
      obtain ⟨word, eq, _⟩ := ready.gprs ⟨i-1, by omega⟩
      change word.toNat = t (i-1+1) at eq
      rw [Nat.sub_add_cancel physical.1] at eq
      rw [← eq]
      exact word.isLt
    rw [kept _ (by simp [volatile]; omega)]
    exact call.fits i
  intro k lo hi
  unfold CellWrite.base at lo hi
  by_cases old : e.v 2-256 ≤ k
  · exact entry.stack k old (by omega)
  exact space.mapped k (by omega) (by omega)

theorem WriteCall.register
    (call : WriteCall e s u m writer pc (b.toNat%16) p xs)
    (image : Link.Image e.text) (code : PolicyOp.Move.Writer (loadLinked e.text 0) writer cell)
    (entry : DequeCaller e.domain e.v e.caller e.pc)
    (space : MoveSpace e.domain e.v (e.caller 11) e.program.length e.bytes.length e.workspace e.width)
    (arena : ArenaSpace e.domain e.v e.workspace slots e.width)
    (data : Cells e lengths storage st m)
    (sp : e.v 2-writerDepth ≤ u 2 ∧ u 2+40 ≤ e.v 2)
    (source : xs.length ≠ 0 → p+xs.length ≤ u 2-64 ∨ u 2 ≤ p)
    (small : b.toNat%16 < 15) (fits : xs.length ≤ e.width) :
    Link.ThroughMoves e.text e.domain (fun back => ∃ r,
      Batch.CallResult e.text e.domain back u pc r true ∧
      RegisterWrites e.v e.workspace e.width r m ∧ ArgSaved e r m ∧
      (∀ i, u 2 ≤ i → i < e.v 2 → r i = m i) ∧
      CallRegisters e.v r e.workspace e.width (copyFile st.registers b xs)) s := by
  obtain ⟨_, hit⟩ := call.hit
  have bound := Nat.le_trans fits arena.widthBound.2
  obtain ⟨t, kept, arg, next⟩ := code.route.enter image hit (call.dst ▸ small) (call.len ▸ bound)
  have top := arg 2 (by decide) (by decide)
  have := space.room
  have := space.cells
  have := entry.top
  have := entry.high
  have := entry.room
  have := entry.machine
  have frame := call.stack entry space sp kept ((arg 1 (by decide) (by decide)).trans call.link) next
  have request : CellWrite.Request e.domain t pc m (e.v 10) (poolBase e.v)
      (b.toNat%16) p xs.length (readLE m 2 (e.v 2+10056)) := by
    unfold poolBase
    exact ⟨frame, (arg 10 (by decide) (by decide)).trans call.machine,
      (arg 11 (by decide) (by decide)).trans call.dst,
      (arg 12 (by decide) (by decide)).trans call.ptr,
      (arg 13 (by decide) (by decide)).trans call.len, small, bound,
      ⟨by omega, fun k lo hi => entry.mapped k (by omega) (by omega),
        .inr (by omega), data.regs.fields.pool⟩, by omega,
      ⟨by omega, fun k lo hi => entry.stack k (by omega) (by omega),
        .inr (by omega), rfl⟩⟩
  have resident : CellWrite.Resident e.domain t m (e.v 10) e.workspace e.width := by
    have room := arena.room
    unfold workspaceSize at room
    exact ⟨⟨by omega, fun k lo hi => entry.mapped k (by omega) (by omega), .inr (by omega),
      data.regs.fields.pointer⟩, ⟨by omega, fun k lo hi =>
        arena.mapped k lo (by unfold workspaceSize; omega), by unfold CellWrite.base; omega⟩,
      data.regs.fields.size, arena.widthBound.1, arena.widthBound.2⟩
  have input (live : xs.length ≠ 0) : CellWrite.Region e.domain t p xs.length := by
    have := source live
    exact ⟨Nat.le_of_lt call.value.room, call.value.mapped, by unfold CellWrite.base; omega⟩
  have shadow : CellWrite.Shadow e.domain t m (e.v 10) (poolBase e.v) (e.v 2+10560)
      (readLE m 2 (e.v 2+10058)) := by
    have := entry.low
    unfold poolBase
    refine ⟨⟨by omega, ?_, .inr (by omega)⟩, ⟨by omega, ?_, .inr (by omega), data.regs.fields.shadow⟩,
      ⟨by omega, ?_, .inr (by omega), data.regs.fields.pool⟩, ⟨by omega, ?_, .inr (by omega), rfl⟩,
      .inl (by omega), .inr (by omega)⟩
    · exact fun k lo hi => entry.stack k (by omega) (by omega)
    · exact fun k lo hi => entry.stack k (by omega) (by omega)
    · exact fun k lo hi => entry.mapped k (by omega) (by omega)
    exact fun k lo hi => entry.stack k (by omega) (by omega)
  let r := registerRAM e.v t m e.workspace e.width (b.toNat%16) p xs.length
  have run : Link.ThroughMoves e.text e.domain (CellWrite.Wrote e.text e.domain t pc r) s := by
    unfold r registerRAM
    split
    · exact code.resident.run code.layout code.select image next request resident input
        (by assumption) fits
    exact code.shadow.run code.layout code.select image next request shadow input (by assumption)
  have area : CellArea e.v t e.workspace e.width :=
    ⟨frame.room, by omega, by unfold CellWrite.base; omega⟩
  have writes : RegisterWrites e.v e.workspace e.width r m :=
    .write space.room (by omega) small bound (fun _ => fits)
  have copied : LiteralAt (CellWrite.saved t m) p xs := by
    apply LiteralAt.keep (m := m) call.value.bytes
    intro k lo hi
    have := (input (by omega)).outside
    exact CellWrite.saved.keep frame.room (by omega)
  apply run.map
  rintro back ⟨_, _, abi, ok, done⟩
  refine ⟨r, ⟨_, _, kept.trans abi, ok, done⟩, writes, .cell area small bound (fun _ => fits), ?_,
    writes.fields arena entry space data.regs.fields,
    data.regs.view.cellWrite area copied small bound (fun _ => fits)⟩
  intro i lo hi
  exact registerRAM.keep small bound (fun _ => fits) frame.room (.inr (by omega)) (by omega)
    (by omega) (by omega) (by omega)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
