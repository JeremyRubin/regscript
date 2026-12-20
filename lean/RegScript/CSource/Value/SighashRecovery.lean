import RegScript.CSource.Value.Sighash
import RegScript.CSource.Dispatch.Switch

namespace RegScript.CSource.Sighash
open RestrictedC.Verifier Clang

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

def readLiteral (n : Nat) := ValueOperand.number ((Expr.num n i).tree .ullong)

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
  refine ⟨rebuild, fun eq => ?_⟩
  subst tree
  rw [decode,Option.filter_eq_some_iff,Tree.same_iff]
  refine ⟨?_,rfl⟩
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

/-- Run the general parser in the kernel. The expected record comes
from the opcode reader, normalized under the shared release ABI. -/
theorem restored : Clang.read Value.importedSighash =
    some (Canonical.program Release.layout.val program.handler) := by
  rw [emitted,Value.sighash_source]
  cases Release.layout.val <;> apply Clang.recover <;> rfl

theorem release_lookup : Dispatch.lookup "sighash" =
    some (Canonical.program Release.layout.val program.handler) := by
  rw [emitted,Dispatch.lookup_eq]
  rfl

/-- The two readers recognize the very same release handler. This
also rules out another tree passing just one of these two tests. -/
theorem release_iff (tree : Tree) :
    decode tree = some program ↔ Clang.read tree = Dispatch.lookup "sighash" := by
  have ok : decode Value.importedSighash = some program := (Option.some_get decoded).symm
  rw [decode_unique ok,release_lookup]
  constructor
  · rintro rfl
    exact restored
  · intro got
    exact (Clang.sound got).trans (Clang.sound restored).symm

end RegScript.CSource.Sighash
