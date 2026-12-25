import Link.Step

/-! Compose the memory effects of a segment without reducing later
reads against the implementation of earlier stores. -/
namespace RegScript.RV64.SailProof.Link.Reaches

variable {domain : Nat → Prop} {m : RAM} {exit : Exit} {n p x y : Nat}

theorem load {k : Nat → Trace} (mapped : Mapped domain n p)
    (value : readLE m n p = x) (rest : Reaches domain (k x) m exit) :
    Reaches domain (.read n p k) m exit := by
  subst x
  exact ⟨⟨mapped, rest.backed⟩, rest.result⟩

theorem store {t : Trace} (value : x = y)
    (rest : Reaches domain t (storeLE m n p y) exit) :
    Reaches domain (.write n p x t) m exit := by
  subst y
  exact ⟨rest.backed, rest.result⟩

theorem tail (domain : Nat → Prop) (p : Nat) (v : Registers) (m : RAM) :
    Reaches domain (.tail p v) m ⟨p, v, m⟩ := ⟨trivial, rfl⟩

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Link.Reaches
