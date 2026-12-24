import RegScript.CSource.Hash.Length
import RegScript.CSource.Memory.SegmentSize

namespace RegScript.CSource.Physical

variable {ctx : Invocation}

def measureParts (fetch : ReleaseMachine.Op (List Bytes)) : ReleaseMachine.Op (List Bytes × Nat) := do
  let parts ← fetch
  return (parts,HashVector.totalLength parts)

/-- The table passed to total_length is the one just filled by
the selector loop. Its maximum size follows from the physical reads,
including plural selectors, before any preimage guard. -/
private def measure {fetch : ReleaseMachine.Op (List Bytes)} (action : Action ctx fetch)
    (sizes : ∀ {m u parts}, action.run m = some (parts,u) →
      parts.length ≤ 64 ∧ ∀ v ∈ parts, v.length ≤ 520) : Action ctx (measureParts fetch) where
  run m := do
    let (parts,next) ← action.run m
    let length ← SpanLength.measure parts
    return ((parts,length),next)
  correct := by
    intro m
    simp only [measureParts,bind,StateT.bind,← action.correct m]
    cases read : action.run m with
    | none => rfl
    | some pair =>
      obtain ⟨parts,next⟩ := pair
      obtain ⟨count,short⟩ := sizes read
      simp only [Option.bind_some,SpanLength.measure_eq _ count short]
      rfl

def measuredSegments (ord : Option Nat) := measureParts (ReleaseMachine.segments ord)

def measured (ord : Option Nat) : Action ctx (measuredSegments ord) :=
  measure (segments ord) segment_sizes

def measuredList (ord : Option Nat) (n : Nat) := measureParts (ReleaseMachine.segmentList ord n)

def measureList (ord : Option Nat) (n : Nat) : Action ctx (measuredList ord n) :=
  measure (segmentList ord n) segmentList_sizes

theorem preserves_measured (ord : Option Nat) : Preserves (measured (ctx := ctx) ord).run := by
  intro m a t hit
  obtain ⟨⟨parts,next⟩,read,result⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨n,_,eq⟩ := Option.bind_eq_some_iff.mp result
  cases eq
  exact preserves_segments ord m _ _ read

end RegScript.CSource.Physical
