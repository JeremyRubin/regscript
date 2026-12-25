import WalkExecAllString
import WalkExecAllValueWriter

/-! Compare all assigned string constants with the release operation.
  The budget test precedes the write, including a push to bank zero. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl Verifier CSource.Charge

variable {e : Main} {policy pos writer take reader lengths storage : Nat} {l : BatchId.Site}
  {k : Scope} {b id : UInt8} {rest : Bytes}
  {effects : ReleaseControl.Effects State} {defs : List Routine}

theorem ConstantBody.string
    (constant : ConstantCode e.text e.start policy)
    (code : StringCode (loadLinked e.text 0) e.start writer)
    (control : ControlCode e.text e.bytes e.addr e.site e.start l policy take reader)
    (entry : DequeCaller e.domain e.v e.caller e.pc) (origin : e.addr = 0x1b078)
    (model : ConstantEffects effects e.bytes)
    (write : ValueWriter e lengths storage effects defs writer)
    (family : b.toNat/16 = 2) (valid : id.toNat ≤ ReleaseConstantFields.lastID) :
    ConstantBody e (Cells e lengths storage) effects defs policy k pos b [255,id] rest := by
  intro st s a z work calls cursor w paid input
  have run := input.string constant code control entry origin
  have balance := dispatchState.balance paid.before.balance.symm paid.funded
  have size : (specialBytes e.bytes id).length ≤ 520 := by rw [specialBytes.length]; decide
  rw [model.special k.ids pos b id (dispatchState st) family valid paid.data.2.clean,
    pricedWrite, if_pos size]
  split
  · rename_i enough
    rw [if_neg (Nat.not_lt_of_ge (balance ▸ enough))] at run
    obtain ⟨m, u, changed, saved, state, sp, call⟩ := run
    refine write (args := [255,id]) (rest := rest) paid call changed state
      ⟨by omega, by omega⟩ ?_ size enough ?_
    · intro _
      right
      left
      have := state.rom.coverage
      unfold ReleaseConstantFields.lastID at valid
      rw [specialBytes.length]
      unfold specialPtr
      omega
    intro back r ok result same _
    obtain ⟨_, t, held, value, hit⟩ := result
    rw [← value]
    exact (saved.keep same).stringReturn code control.effect.exit held hit
  rename_i short
  rw [if_pos (show (Batch.unitCost work).remaining.toNat < 4 by omega)] at run
  exact Link.ThroughMemory.done (paid.before.reject (run.prepend paid.writes.control.range))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
