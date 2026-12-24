import WalkExecPushIncrement

/-! The descriptor plan bounds every live value by 520 bytes once
  the logical bank's own width bound is known. Accepted pushes preserve
  that bound, including in the implicit variable-width queue. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier SourceOp ReleaseInterpreter

variable {domain : Nat → Prop} {v : Registers} {m : RAM}
  {workspace lengths storage : Nat}
  {dir : ReleaseControl.Directory}
  {banks : List ReleaseMachine.Bank} {bank : ReleaseMachine.Bank}
  {b : ReleaseDirectory.Bank}
variable {xs : List UInt8}

private theorem declaredWidth {decls : List ReleaseDirectory.Bank} {start size : Nat}
    (plan : ReleaseDirectory.Plan start decls size) (member : b ∈ decls) : b.width ≤ 520 := by
  induction decls generalizing start with
  | nil => contradiction
  | cons c decls ih =>
    rcases List.mem_cons.mp member with rfl | later
    · exact plan.2.1.2.1
    exact ih plan.2.2 later

theorem PushRows.width (rows : PushRows domain v m workspace lengths storage dir banks)
    (member : bank ∈ banks) : bank.shape.width ≤ 520 := by
  obtain ⟨id, found⟩ := List.mem_iff_getElem?.mp member
  obtain ⟨b, _, data, decl⟩ := rows.row id bank found
  rw [data.shape]
  exact declaredWidth rows.plan (List.mem_of_getElem? decl)

theorem PushRows.bounded (rows : PushRows domain v m workspace lengths storage dir banks)
    (fits : ∀ bank ∈ banks, ∀ xs ∈ bank.values, xs.length ≤ bank.shape.width) :
    ∀ bank ∈ banks, ∀ xs ∈ bank.values, xs.length ≤ 520 :=
  fun bank mem xs live => Nat.le_trans (fits bank mem xs live) (rows.width mem)

theorem PushRows.pushFits
    (fits : ∀ b ∈ bank::banks, ∀ ys ∈ b.values, ys.length ≤ b.shape.width)
    (pass : PushOp.Permitted bank xs) :
    ∀ b ∈ {bank with values := bank.values ++ [xs]}::banks,
      ∀ ys ∈ b.values, ys.length ≤ b.shape.width := by
  intro b mem ys live
  rcases List.mem_cons.mp mem with rfl | later
  · change ys ∈ bank.values ++ [xs] at live
    rcases List.mem_append.mp live with old | new
    · exact fits bank List.mem_cons_self ys old
    obtain rfl := List.mem_singleton.mp new
    have accepted := pass.2
    rw [BankStorage.Shape.accepts, Bool.and_eq_true, decide_eq_true_eq] at accepted
    exact accepted.1
  exact fits b (List.mem_cons_of_mem _ later) ys live

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight
