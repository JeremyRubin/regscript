import WalkExecAllCallWrites
import WalkExecAllArgBankKeep

/-! Transfer bank and register data across the linked call driver. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch Verifier

variable {e : Main} {m a : RAM}
  {lengths storage slots p len : Nat} {st : State}

theorem CallWrites.workspaceBytes
    (same : CallWrites e.v a m) (space : ArgSpace e.domain e.v e.workspace e.width p len)
    (i : Nat) (lo : e.workspace ≤ i) (hi : i < e.workspace+(3080+15*e.width)) : a i = m i := by
  have away := space.away
  unfold OutsideWrite at away
  exact same i (by omega) (by omega) (by omega) (by omega) (by omega)

theorem ArgBanks.driver (data : ArgBanks e lengths storage st m)
    (entry : DequeCaller e.domain e.v e.caller e.pc)
    (space : ArgSpace e.domain e.v e.workspace e.width p len)
    (arena : ArenaSpace e.domain e.v e.workspace slots e.width)
    (same : CallWrites e.v a m) : ArgBanks e lengths storage st a := by
  refine data.transfer entry (depth := 4016) (by decide) space.away arena ?_ ?_ ?_ rfl (data.cursors.keep ?_ ?_)
  · intro i lo hi
    unfold poolBase at lo hi
    exact same i (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact fun i lo hi => same.machine entry i (by omega) hi
  · exact fun i sp _ _ _ => same i (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact fun i lo hi => same i (by omega) (by omega) (by omega) (by omega) (by omega)
  have := data.cursors.small
  have := data.cursors.length
  exact fun i lo hi => same.workspaceBytes space i (by omega) (by omega)

theorem CallWrites.regFields (same : CallWrites e.v a m)
    (entry : DequeCaller e.domain e.v e.caller e.pc)
    (space : ArgSpace e.domain e.v e.workspace e.width p len)
    (fields : RegisterFields e.v m e.workspace e.width) :
    RegisterFields e.v a e.workspace e.width :=
  ⟨(read_same _ _ (fun i lo hi => same.machine entry i (by omega) (by omega))).trans fields.pool,
    (read_same _ _ (fun i lo hi =>
      same i (by omega) (by omega) (by omega) (by omega) (by omega))).trans fields.shadow,
    (read_same _ _ (fun i lo hi => same.machine entry i (by omega) (by omega))).trans fields.pointer,
    (read_same _ _ (fun i lo hi => same.workspaceBytes space i (by omega) (by omega))).trans
      fields.size⟩

theorem CallWrites.registers (same : CallWrites e.v a m)
    (space : ArgSpace e.domain e.v e.workspace e.width p len)
    (flags : ∀ i, e.v 2+10056 ≤ i → i < e.v 2+10060 → a i = m i) :
    SameRegisters e.v e.workspace e.width a m := by
  intro i region
  rcases region with mask | shadow | area
  · exact flags i mask.1 mask.2
  · exact same i (by omega) (by omega) (by omega) (by omega) (by omega)
  exact same.workspaceBytes space i (by omega) (by omega)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
