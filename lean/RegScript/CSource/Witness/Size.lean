import RegScript.CSource.Witness.Read
import RegScript.PooledEntry

namespace RegScript.CSource.Witness

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

def measure (transmitted : Option Nat) : Nat → List Span → Nat
  | _, [] => 0
  | i, span :: rest => itemBytes (used i span transmitted) + measure transmitted (i+1) rest

def valid (s : Span) : Prop :=
  s.length ≤ maxWitness ∧ (s.length = 0 ∨ s.present = true)

instance (s : Span) : Decidable (valid s) := by unfold valid; infer_instance

/-- Rejecting the first excessive prefix gives the same decision as
checking the full mathematical sum. All original spans must be valid,
including the one whose physical size is supplied separately. -/
theorem loop_eq (transmitted : Option Nat) (i total : Nat) (spans : List Span)
    (bounded : total ≤ maxWitness) :
    loop program.body transmitted i total spans =
      let full := total + measure transmitted i spans
      if (∀ s ∈ spans, valid s) ∧ full ≤ maxWitness then some full else none := by
  induction spans generalizing i total with
  | nil => simp [loop, measure, bounded]
  | cons span rest ih =>
    simp only [loop, iteration_eq ⟨i,span,transmitted,total,0⟩ bounded, measure, List.forall_mem_cons, bind]
    let n := itemBytes (used i span transmitted)
    rw [← Nat.add_assoc]
    by_cases ok : valid span
    · obtain ⟨length, pointer⟩ := ok
      by_cases fits : total+n ≤ maxWitness
      · rw [if_pos ⟨length, pointer, fits⟩, Option.bind_some, ih _ _ fits]
        simp only [n, valid, length, pointer, true_and]
        split
        · rename_i h
          exact if_pos h
        · rename_i h
          exact if_neg h
      rw [if_neg (fun h => fits h.2.2), if_neg (fun h => fits (Nat.le_trans (Nat.le_add_right _ _) h.2))]
      rfl
    rw [if_neg (fun h => ok ⟨h.1, h.2.1⟩), if_neg (fun h => ok h.1.1)]
    rfl

open PooledEntry

/-- The input span array, before substituting the transmitted length. -/
def spans (e : Input) : List Span :=
  [⟨e.stream.length,true⟩, ⟨e.decoded.length,true⟩, ⟨e.control.length,true⟩] ++
    e.annex.toList.map fun a => ⟨a.length,true⟩

theorem measure_eq (e : Input) :
    1 + measure (some e.transmittedLength) 0 (spans e) = e.physical := by
  obtain ⟨stream,decoded,n,control,annex⟩ := e
  cases annex <;> simp [spans, measure, used, Input.physical, Nat.add_assoc] <;> rfl

private theorem coverage (e : Input) (ok : e.physical ≤ maxWitness) :
    (∀ s ∈ spans e, valid s) ↔ e.decoded.length ≤ maxWitness := by
  rw [← measure_eq] at ok
  obtain ⟨stream,decoded,n,control,annex⟩ := e
  cases annex <;> simp [spans, measure, used, valid, itemBytes] at ok ⊢ <;> omega

theorem pooled_size (e : Input) :
    loop program.body (some e.transmittedLength) 0 1 (spans e) =
      if e.physical ≤ maxWitness ∧ e.decoded.length ≤ maxWitness then some e.physical else none := by
  rw [loop_eq _ _ _ _ (by decide), measure_eq]
  by_cases ok : e.physical ≤ maxWitness
  · simp only [coverage e ok, ok, and_true, true_and]
  simp [ok]

/-- Standalone verification uses the decoded program itself for the
witness byte count. -/
theorem standalone_size (e : Input) (same : e.transmittedLength = e.decoded.length) :
    loop program.body none 0 1 (spans e) =
      if e.physical ≤ maxWitness ∧ e.decoded.length ≤ maxWitness then some e.physical else none := by
  rw [← pooled_size, loop_eq _ _ _ _ (by decide), loop_eq _ _ _ _ (by decide)]
  have eq : measure none 0 (spans e) = measure (some e.transmittedLength) 0 (spans e) := by
    obtain ⟨stream,decoded,n,control,annex⟩ := e
    change n = decoded.length at same
    cases annex <;> simp [spans, measure, used, same]
  rw [eq]

end RegScript.CSource.Witness
