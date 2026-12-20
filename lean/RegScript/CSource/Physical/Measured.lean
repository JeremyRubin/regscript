import RegScript.CSource.Hash.Length
import RegScript.CSource.Memory.SegmentSize

namespace RegScript.CSource.Physical

variable {ctx : Invocation}

def measuredSegments (ord : Option Nat) : ReleaseMachine.Op (List Bytes × Nat) := do
  let parts ← ReleaseMachine.segments ord
  return (parts,HashVector.totalLength parts)

/-- The table passed to total_length is the one just filled by
rs_segments. Its maximum size follows from the physical reads,
including plural selectors, before any preimage guard. -/
def measured (ord : Option Nat) : Action ctx (measuredSegments ord) where
  run m := do
    let (parts,next) ← (segments ord).run m
    let length ← SpanLength.measure parts
    return ((parts,length),next)
  correct := by
    intro m
    simp only [measuredSegments,bind,StateT.bind,← (segments ord).correct m]
    cases read : (segments ord).run m with
    | none => rfl
    | some pair =>
      obtain ⟨parts,next⟩ := pair
      obtain ⟨count,short⟩ := segment_sizes read
      simp only [Option.bind_some,SpanLength.measure_eq _ count short]
      rfl

theorem preserves_measured (ord : Option Nat) : Preserves (measured (ctx := ctx) ord).run := by
  intro m a t hit
  obtain ⟨⟨parts,next⟩,read,result⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨n,_,eq⟩ := Option.bind_eq_some_iff.mp result
  cases eq
  exact preserves_segments ord m _ _ read

end RegScript.CSource.Physical
