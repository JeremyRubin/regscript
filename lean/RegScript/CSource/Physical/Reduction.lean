import RegScript.CSource.Physical.Pair
import RegScript.CSource.Physical.Lowering
import RegScript.CSource.Value.Reduction

namespace RegScript.CSource.Physical

variable {ctx : Invocation}

private theorem selectedBound (ord : Option Nat) (sel : UInt8) :
    Bounded (select (ctx := ctx) ord sel).load := by
  intro m t v hit
  have eq := (select ord sel).load.correct m
  rw [hit,Option.map_some] at eq
  exact source_value_size _ eq.symm

/-- A broadcast has no second lookup and cannot incur a bank read.
The empty placeholder is ignored by the reduction in that case. -/
private def rightInput (ord : Option Nat) (rhs flags : UInt8) :
    {a : Action ctx (if flags.toNat < 128 then pure [] else ReleaseMachine.source ord rhs) //
      Preserves a.run ∧ Bounded a} := by
  by_cases vector : Reduction.vector flags
  · have high : ¬flags.toNat < 128 := by
      rw [(Reduction.fields_eq flags).1,decide_eq_true_eq] at vector
      omega
    rw [if_neg high]
    exact ⟨(select ord rhs).load,(select ord rhs).preserves_load,selectedBound ord rhs⟩
  · have low : flags.toNat < 128 := by
      rw [(Reduction.fields_eq flags).1,decide_eq_true_eq] at vector
      omega
    rw [if_pos low]
    refine ⟨pureAction [],preserves_pure _,?_⟩
    intro m t v hit
    change some ([],m) = some (v,t) at hit
    cases hit;decide

def reduceBytes (ord : Option Nat) (dst : Nat) : Action ctx (ReleaseMachine.reduceBytes true ord dst) := by
  unfold ReleaseMachine.reduceBytes
  normalizeOpcode
  apply bindAction codeByte
  intro lhs
  apply bindAction codeByte
  intro rhs
  apply bindAction codeByte
  intro flags
  apply withInputs (select ord lhs) (rightInput ord rhs flags).val (rightInput ord rhs flags).property.1
    (selectedBound ord lhs) (rightInput ord rhs flags).property.2
  intro x y _ _
  rw [← Reduction.output_eq]
  exact bindAction (liftAction _) fun out => write dst out

end RegScript.CSource.Physical
