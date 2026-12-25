import WalkExecPushRows
import WalkExecAllPushApart

/-! All later rows start beyond the end of the bank-zero destination. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier SourceOp ReleaseInterpreter

variable {domain : Nat → Prop} {v caller : Registers} {m a : RAM}
  {pc workspace lengths storage slots width cost id : Nat}
  {dir : ReleaseControl.Directory} {program : List UInt8}
  {banks : List ReleaseMachine.Bank} {bank : ReleaseMachine.Bank}
  {b : ReleaseDirectory.Bank}

theorem PushRows.sorted (rows : PushRows domain v m workspace lengths storage dir banks)
    (head : (residentBanks dir.banks)[0]? = some b) :
    ∀ id source, id ≠ 0 → banks[id]? = some source →
      ∃ c next, PushOp.Bank domain m (poolBase v+24 * id) lengths storage source c next ∧
        b.endOffset ≤ c.offset := by
  intro id source other found
  obtain ⟨c, next, data, decl⟩ := rows.row id source found
  refine ⟨c, next, data, ?_⟩
  have sorted := ReleaseDirectory.plan_pairwise rows.plan
  generalize residentBanks dir.banks = ds at sorted head decl
  cases ds with
  | nil => contradiction
  | cons d ds =>
    have eq : d = b := Option.some.inj head
    subst d
    cases id with
    | zero => contradiction
    | succ i =>
      exact (List.pairwise_cons.mp sorted).1 c
        (List.mem_of_getElem? (show ds[i]? = some c from decl))

theorem PushRows.other (rows : PushRows domain v m workspace lengths storage dir banks)
    (head : (residentBanks dir.banks)[0]? = some b) :
    OtherBanks domain v m lengths storage banks b :=
  OtherBanks.sorted rows.solo (rows.sorted head)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight
