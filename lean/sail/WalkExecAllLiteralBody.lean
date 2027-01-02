import WalkExecAllLiteral
import WalkExecAllValueWriter

/-! A scanned plain literal reaches the same paid write as the
  release operation, or rejects before any write on either guard. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl Verifier CSource.Charge

variable {e : Main} {k : Scope} {pos policy compact take reader operand source writer cell : Nat}
  {l : BatchId.Site} {b : UInt8} {args rest : Bytes}
  {lengths storage : Nat} {effects : ReleaseControl.Effects State} {defs : List Routine}

theorem ConstantBody.literal
    (linked : PolicyOp.Const.Linked e.text e.bytes e.addr policy compact take)
    (move : PolicyOp.Move.Linked e.text e.bytes policy operand source writer cell)
    (control : ControlCode e.text e.bytes e.addr e.site e.start l policy take reader)
    (entry : DequeCaller e.domain e.v e.caller e.pc) (origin : e.addr = 0x1bca0)
    (nonnull : e.caller 11 ≠ 0)
    (space : MoveSpace e.domain e.v (e.caller 11) e.program.length e.bytes.length e.workspace e.width)
    (model : ConstantEffects effects e.bytes)
    (write : ValueWriter e lengths storage effects defs writer)
    (family : b.toNat/16 = 2)
    (frame : ReleaseConstantFields.frame (args ++ rest) = some (.op args rest))
    (plain : args.head? ≠ some 255) :
    ConstantBody e (Cells e lengths storage) effects defs policy k pos b args rest := by
  intro st s a z work calls cursor w paid input
  obtain ⟨xs, isolated, read, _⟩ := literalParsed frame plain
  have run := input.plain linked move control entry origin nonnull space family plain read
  have balance := dispatchState.balance paid.before.balance.symm paid.funded
  rw [model.literal k.ids pos b args xs (dispatchState st) family plain isolated paid.data.2.clean]
  by_cases bad : 520 < xs.length ∨ (Batch.unitCost work).remaining.toNat < VM.units xs.length
  · rw [if_pos bad] at run
    have failed : pricedWrite (dispatchState st) b xs (VM.units xs.length) = none := by
      unfold pricedWrite
      split
      · rw [if_neg (by omega)]
      rfl
    rw [failed]
    exact Link.ThroughMemory.done (paid.before.reject (run.prepend paid.writes.control.range))
  rw [if_neg bad] at run
  obtain ⟨m, u, p, changed, state, call, sp, span, returned⟩ := run
  have size : xs.length ≤ 520 := by omega
  have enough : VM.units xs.length ≤ (dispatchState st).remaining := by omega
  rw [pricedWrite, if_pos size, if_pos enough]
  exact write (args := args) (rest := rest) paid call changed state ⟨by omega, by omega⟩
    (fun _ => .inr (.inr (.inl span))) size enough returned

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
