import RegScript.CSource.Witness.Guards

namespace RegScript.CSource.Witness

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
open Public PooledEntry

/-- Stop at the first statement after witness sizing. The continuation
retains the actual suffix of the imported function. -/
inductive Start where
  | returned (ok : Bool) (s : Frame)
  | sized (physical : Nat) (s : Frame) (rest : List Tree)

def start (tree : Tree) (items : List Span) (physical : Nat) (ticks : Option UInt32)
    (output : Option Receipt) : Execution Start :=
  match extract tree with
  | none => .stuck
  | some p =>
    (statements ⟨items.length,physical⟩ {balance := ticks,output} p.guards).bind fun
      | .returned ok s => .done (.returned ok s)
      | .next s =>
        match loop p.body (s.balance.map fun _ => physical) 0 1 items with
        | none => .done (.returned false s)
        | some total => .done (.sized total s p.rest)

theorem start_eq (items : List Span) (physical : Nat) (ticks : Option UInt32)
    (out : Option Receipt) :
    start source items physical ticks out =
      let t := ticks.map fun _ => physical
      let n := 1 + measure t 0 items
      let s := cleared ticks out
      .done (if (items.length = 3 ∨ items.length = 4) ∧ (∀ x ∈ items, valid x) ∧ n ≤ maxWitness
        then .sized n s program.rest else .returned false s) := by
  rw [start, show extract source = some program from (Option.some_get decoded).symm]
  dsimp only
  rw [guards]
  by_cases count : items.length = 3 ∨ items.length = 4
  · rw [if_pos count, Execution.bind]
    dsimp only
    rw [show (cleared ticks out).balance = ticks from rfl,
      loop_eq _ _ _ _ (by decide)]
    simp only [count, true_and]
    by_cases good : (∀ x ∈ items, valid x) ∧
        1 + measure (ticks.map fun _ => physical) 0 items ≤ maxWitness
    · simp only [if_pos good]
    · simp only [if_neg good]
  rw [if_neg count, if_neg (fun h => count h.1)]
  rfl

private theorem num (e : Input) : (spans e).length = 3 ∨ (spans e).length = 4 := by
  unfold spans
  cases e.annex <;> simp

private theorem sized {e : Input} {physical : Nat} {ticks : Option UInt32} (out : Option Receipt)
    (total : loop program.body (ticks.map fun _ => physical) 0 1 (spans e) =
      if e.physical ≤ maxWitness ∧ e.decoded.length ≤ maxWitness then some e.physical else none) :
    start source (spans e) physical ticks out =
      .done (if e.physical ≤ maxWitness ∧ e.decoded.length ≤ maxWitness
        then .sized e.physical (cleared ticks out) program.rest
        else .returned false (cleared ticks out)) := by
  rw [start, show extract source = some program from (Option.some_get decoded).symm]
  dsimp only
  rw [guards, if_pos (num e), Execution.bind]
  dsimp only
  rw [show (cleared ticks out).balance = ticks from rfl, total]
  by_cases good : e.physical ≤ maxWitness ∧ e.decoded.length ≤ maxWitness
  · simp only [if_pos good]
  · simp only [if_neg good]

theorem pooled_prefix (e : Input) (ticks : UInt32) (out : Option Receipt) :
    start source (spans e) e.transmittedLength (some ticks) out =
      .done (if e.physical ≤ maxWitness ∧ e.decoded.length ≤ maxWitness
        then .sized e.physical (cleared (some ticks) out) program.rest
        else .returned false (cleared (some ticks) out)) :=
  sized out (pooled_size e)

theorem standalone_prefix (e : Input) (same : e.transmittedLength = e.decoded.length)
    (out : Option Receipt) :
    start source (spans e) 0 none out =
      .done (if e.physical ≤ maxWitness ∧ e.decoded.length ≤ maxWitness
        then .sized e.physical (cleared none out) program.rest
        else .returned false (cleared none out)) :=
  sized out (standalone_size e same)

theorem round_trip (items : List Span) (physical : Nat) (ticks : Option UInt32)
    (out : Option Receipt) :
    start (RestrictedC.Verifier.Walk.verifyInput.tree false) items physical ticks out =
      start source items physical ticks out := by rw [source_eq]

end RegScript.CSource.Witness
