import Execution.Rules
import RegScript.RV.Charge.Units

/-! Transfer successful runs of the named no-data-memory images. -/
namespace RegScript.RV64.SailProof

open LeanRV64D LeanRV64D.Defs LeanRV64D.Functions

noncomputable section

def Leaf (bytes : List Nat) : Prop :=
  ∀ {s r fuel result}, Ready s r (ptr 0) → r 1 % 4 = 0 →
    (run rv (load bytes 0) fuel 0 r).matches [] result → Returns bytes fuel s r result

set_option maxRecDepth 4096

theorem units_leaf : Leaf unitsBytes := by
  refine fun entry aligned ok => simulate units_encodes (by decide +kernel) ?_ entry aligned ok
  apply And.intro
  · apply add_rule; rfl
  apply And.intro
  · apply addi_rule; rfl
  apply And.intro
  · apply divu_rule; rfl
  exact ⟨ret_rule, True.intro⟩

/-- No trace hypothesis. The result is the existing restricted-C units
expression for every input satisfying its arithmetic preconditions. -/
theorem units_returns {s : Cpu} {r : Registers} (entry : Ready s r (ptr 0))
    (aligned : r 1 % 4 = 0) (positive : 0 < r 11) (fits : r 10 + r 11 < 2^64) :
    Returns unitsBytes 4 s r (RestrictedC.unitsProgram.eval (r 10) (r 11)) := by
  have trace := RVCharge.call_units r positive fits
  have args : put (put r 10 (r 10)) 11 (r 11) = r := by
    funext j
    by_cases b : j = 11
    · subst j; rfl
    by_cases a : j = 10
    · subst j; rfl
    simp [put, a, b]
  rw [call, args] at trace
  exact units_leaf entry aligned trace

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
