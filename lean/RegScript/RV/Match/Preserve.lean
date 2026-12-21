import RegScript.RV.Match.Access
import RegScript.ZstdReplayPiece

namespace RegScript.RVPagedMatch
open RV64 RV64.FullFrame Zstd

/-- A successful fragment leaves the position and visitor fields ready
for the advance step, as well as the saved registers for the epilogue.
The current page is the one selected by the destination update. -/
theorem preserved {r : Registers} {f out base cap dst start pos dist last n : Nat}
    {mem after bytes : RAM} {tape : ByteArray}
    (init : RVDestination.Initial mem tape out base start pos)
    (updated : RVDestination.post (applyStores (saves r f) mem) after tape out base pos)
    (lo : base ≤ dst) (hi : dst+n ≤ base+cap)
    (output : f+112 ≤ out ∨ out+184 ≤ f)
    (frameAway : f+112 ≤ base ∨ base+cap ≤ f)
    (outAway : out+184 ≤ base ∨ base+cap ≤ out)
    (apart : last ≠ 0 → last+2*((pos-dist)/2048)+2 ≤ out ∨ out+184 ≤ last+2*((pos-dist)/2048))
    (stackAway : last ≠ 0 → last+2*((pos-dist)/2048)+2 ≤ f ∨ f+112 ≤ last+2*((pos-dist)/2048)) :
    let m := Physical.filled (markUse after last pos dist) bytes pos dist dst n
    readLE m 4 (out+8) = pos ∧
      readLE m 8 (out+160) = readLE mem 8 (out+160) ∧
      (∀ p, f ≤ p → p < f+112 → m p = applyStores (saves r f) mem p) ∧
      readLE m 8 (out+152) = base+pageSlot wordRead tape (pos/2048)*2048 ∧
      readLE m 8 (out+168) = readLE mem 8 (out+168) ∧
      readLE m 4 (out+12) = readLE mem 4 (out+12) := by
  intro m
  have outside (p : Nat) (within : out ≤ p ∧ p < out+184 ∨ f ≤ p ∧ p < f+112) :
      m p = after p := by
    unfold m Physical.filled
    rw [if_neg (by omega), markUse]
    split
    · rfl
    · rename_i enabled
      have a := apart enabled
      have b := stackAway enabled
      exact store_outside _ _ _ _ _ (by omega)
  have same (p : Nat) (within : out ≤ p ∧ p < out+24 ∨ out+160 ≤ p ∧ p < out+184) :
      m p = mem p := by
    rw [outside p (by omega), updated.outside p (by omega)]
    exact saves_outside _ _ _ _ (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (read_same _ _ fun p _ _ => same p (by omega)).trans init.position
  · exact read_same _ _ fun p _ _ => same p (by omega)
  · intro p lower upper
    rw [outside p (by omega), updated.outside p (by omega)]
  · exact (read_same _ _ fun p _ _ => outside p (by omega)).trans updated.2.1
  · exact read_same _ _ fun p _ _ => same p (by omega)
  · exact read_same _ _ fun p _ _ => same p (by omega)

end RegScript.RVPagedMatch
