import RegScript.CSource.Value.Sighash

namespace RegScript.CSource.Sighash
open RestrictedC.Verifier ValueOperand

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

/-- The reader accepts an exact handler for every combination of
literals in its grammar. This is separate from release pricing and bounds. -/
theorem decode_iff (tree : Tree) (spec : Value.SighashSpec)
    (first : spec.largeFirst = 129)
    (cost : readLiteral spec.cost = some spec.cost)
    (small : readLiteral spec.smallLast = some spec.smallLast)
    (large : readLiteral spec.largeLast = some spec.largeLast)
    (bias : readLiteral spec.bias = some spec.bias)
    (width : readLiteral spec.width = some spec.width) :
    decode tree = some spec ↔ tree = spec.handler.tree false := by
  apply decodeHandler.exact_iff
  obtain ⟨c,s,f,l,b,w⟩ := spec
  change f = 129 at first
  subst f
  -- Resolve the signature separator before reducing the symbolic body.
  simp only [Value.SighashSpec.handler,Program.tree,
    show (RestrictedC.Verifier.b.toList.getLast? == some '*') = false from rfl,
    Bool.false_eq_true,↓reduceIte]
  change (do
    let amount ← readLiteral c
    let (lo,start,hi,offset) ← (do
      let lo ← readLiteral s
      let hi ← readLiteral l
      let offset ← readLiteral b
      pure (lo,129,hi,offset))
    return (⟨amount,lo,start,hi,offset,← readLiteral w⟩ : Value.SighashSpec)) = some _
  simp only at cost small large bias width
  rw [cost,small,large,bias,width]
  rfl

end RegScript.CSource.Sighash
