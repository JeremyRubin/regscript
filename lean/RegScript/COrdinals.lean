import RegScript.OrdinalExample

open RegScript RegScript.Examples

namespace RegScript.COrdinals

def controlBlock : Bytes := 0xe9 :: List.replicate 32 0
def acceptedStream : Bytes := [0, 1]
def spent : Nat := 8
def budget (stream : Bytes) := Host.workBudget (Host.witnessSize [stream, ordinals, controlBlock])
def remaining := budget acceptedStream - spent

/-- Exact leaf outcome with this envelope's funding, for every stream. -/
theorem expected (ctx : VM.Context) (stream : Bytes) :
    VM.evalLeaf ctx ordinals stream (budget stream) =
      if stream = acceptedStream then some (.normal remaining) else none := by
  by_cases h : stream = acceptedStream
  · subst stream
    rw [if_pos rfl, ordinals_iff]
    exact ⟨rfl, by decide⟩
  · rw [if_neg h]
    cases run : VM.evalLeaf ctx ordinals stream (budget stream) with
    | none => rfl
    | some result =>
      cases result with
      | marker => exact (VM.evalLeaf_ne_marker_of_program ctx stream (budget stream)
          (show Wire.scan ordinals = .program _ from rfl) run).elim
      | normal rem => exact (h ((ordinals_iff ctx stream (budget stream) rem).mp run).1).elim

end RegScript.COrdinals
