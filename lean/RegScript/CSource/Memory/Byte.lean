import RegScript.CSource.Clang.Integer

namespace RegScript.CSource.Memory

/-- Check the integer before the implicit C conversion to a byte. -/
def byte : Tree → Option UInt8
  | .node "ImplicitCastExpr IntegralCast:uint8_t" [v] => do
    let n ← Tree.literal "int" v
    guard (n < 256)
    return n.toUInt8
  | _ => none

def byteTree (b : UInt8) : Tree :=
  .node "ImplicitCastExpr IntegralCast:uint8_t" [.node s!"IntegerLiteral {b.toNat}:int" []]

theorem byte_sound {t : Tree} {b : UInt8} (ok : byte t = some b) : t = byteTree b := by
  unfold byte at ok
  split at ok
  · obtain ⟨n,lit,h⟩ := Option.bind_eq_some_iff.mp ok
    by_cases fits : n < 256
    · simp only [guard,fits,↓reduceIte] at h
      cases h
      rw [Tree.literal_sound lit,byteTree,UInt8.toNat_ofNat_of_lt' fits]
      simp only [String.append_assoc]
      rfl
    · simp [guard,fits,failure] at h
  · contradiction

set_option maxHeartbeats 800000 in
theorem byte_round_trip (b : UInt8) : byte (byteTree b) = some b := by
  have all : ∀ i : Fin 256, byte (byteTree i.val.toUInt8) = some i.val.toUInt8 := by
    decide +kernel
  simpa using all ⟨b.toNat,b.toNat_lt⟩

end RegScript.CSource.Memory
