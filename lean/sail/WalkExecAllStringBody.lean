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
    (code : StringCode (loadLinked e.text 0) e.start writer)
    (control : ControlCode e.text e.bytes e.addr e.site e.start l policy take reader)
    (entry : DequeCaller e.domain e.v e.caller e.pc) (origin : e.addr = 0x1bca0)
    (model : ConstantEffects effects e.bytes)
    (write : ValueWriter e lengths storage effects defs writer)
    (family : b.toNat/16 = 13) (valid : 48 ≤ id.toNat ∧ id.toNat ≤ 54) :
    ConstantBody e (Cells e lengths storage) effects defs policy k pos b [id] rest := by
  intro st s a z work calls cursor w paid input
  have run := input.string code control entry origin family valid
  have balance := dispatchState.balance paid.before.balance.symm paid.funded
  have size : (specialBytes e.bytes (id % 16)).length ≤ 520 := by rw [specialBytes.length]; decide
  rw [model.special k.ids pos b id (dispatchState st) family valid paid.data.2.clean,
    pricedWrite, if_pos size]
  split
  · rename_i enough
    rw [if_neg (Nat.not_lt_of_ge (balance ▸ enough))] at run
    obtain ⟨m, u, changed, saved, state, sp, call⟩ := run
    refine write (args := [id]) (rest := rest) paid call changed state
      ⟨by omega, by omega⟩ ?_ size enough ?_
    · intro _
      right
      left
      have := state.rom.coverage
      have bound : (id % 16).toNat ≤ 6 := by rw [UInt8.toNat_mod]; change id.toNat % 16 ≤ 6; omega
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
