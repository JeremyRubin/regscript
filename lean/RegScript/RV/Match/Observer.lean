import RegScript.RV.Match.Continue
import RegScript.RV.Match.Frame

namespace RegScript.RVPagedMatch
open RV64 Zstd

/-- Only an enabled visitor requires a valid external target and a size
field matching the logical output. -/
structure Observer (m : RAM) (out size visitor ctx : Nat) : Prop where
  pointer : readLE m 8 (out+160) = visitor
  arg : readLE m 8 (out+168) = ctx
  target : visitor ≠ 0 → ReturnAddress code.length visitor
  sizeField : visitor ≠ 0 → readLE m 4 (out+12) = size

theorem Observer.same {a b : RAM} {out size visitor ctx : Nat}
    (h : Observer a out size visitor ctx)
    (eq : ∀ p, (out+12 ≤ p ∧ p < out+16 ∨ out+160 ≤ p ∧ p < out+176) → b p = a p) :
    Observer b out size visitor ctx := by
  refine ⟨?_, ?_, h.target, ?_⟩
  · exact (read_same _ _ fun p _ _ => eq p (by omega)).trans h.pointer
  · exact (read_same _ _ fun p _ _ => eq p (by omega)).trans h.arg
  · intro active
    exact (read_same _ _ fun p _ _ => eq p (by omega)).trans (h.sizeField active)

/-- The visitor sees the page installed by destination lookup, including
when this fragment ends exactly at the next page boundary. -/
theorem Observer.copied {out base cap dst pos dist last n size visitor ctx : Nat}
    {mem after bytes : RAM} {tape : ByteArray}
    (o : Observer mem out size visitor ctx)
    (updated : RVDestination.post mem after tape out base pos)
    (lo : base ≤ dst) (hi : dst+n ≤ base+cap)
    (outAway : out+184 ≤ base ∨ base+cap ≤ out)
    (apart : last ≠ 0 → last+2*((pos-dist)/2048)+2 ≤ out ∨ out+184 ≤ last+2*((pos-dist)/2048)) :
    let m := Physical.filled (markUse after last pos dist) bytes pos dist dst n
    Observer m out size visitor ctx ∧
      readLE m 8 (out+152) = base + pageSlot wordRead tape (pos/2048)*2048 := by
  intro m
  have record : ∀ p, out ≤ p → p < out+184 → m p = after p :=
    unchanged_region lo hi outAway apart
  refine ⟨o.same ?_, ?_⟩
  · intro p zone
    exact (record p (by omega) (by omega)).trans (updated.outside p (by omega))
  · exact (read_same _ _ fun p _ _ => record p (by omega) (by omega)).trans updated.2.1

theorem Observer.store_position {m : RAM} {out size visitor ctx : Nat}
    (o : Observer m out size visitor ctx) (p : Nat) :
    Observer (storeLE m 4 (out+8) p) out size visitor ctx := by
  apply o.same
  intro q zone
  exact store_outside _ _ _ _ _ (by omega)

end RegScript.RVPagedMatch
