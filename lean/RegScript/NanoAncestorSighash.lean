import RegScript.AncestorSighash
import RegScript.NanoCompiledMerkle
import RegScript.NanoCompiledSighash

namespace RegScript.NanoBase.Ancestor
open Std.Tactic.BVDecide ShaMessage

/-- Sibling and leaf bytes are bit expressions. The admitted immediate
selects the sibling prefix. The existing tagged transaction-preimage
gates commit to the resulting ancestor at SIGHASH_DEFAULT. -/
def evaluate (a : BVExpr.Assignment) (tx : Host.Tx) (idx : UInt32)
    (siblings leaf : List ByteExpr) (annex : Option Bytes) (site depth : Nat) : Option Bytes := do
  guard (1 ≤ depth ∧ depth ≤ 128 ∧ 32 * depth ≤ siblings.length)
  let root := CompiledMerkle.root (siblings.take (32 * depth)) leaf
  CompiledSighash.evaluateWithTag AncestorSighash.tag tx idx (root.map (byte a)) annex site 0

theorem evaluate_eq (a : BVExpr.Assignment) (tx : Host.Tx) (idx : UInt32)
    (siblings leaf : List ByteExpr) (annex : Option Bytes) (site depth : Nat) :
    evaluate a tx idx siblings leaf annex site depth =
      AncestorSighash.digest Hash.sha256 tx idx (siblings.map (byte a)) (leaf.map (byte a)) annex site depth := by
  by_cases valid : 1 ≤ depth ∧ depth ≤ 128 ∧ 32 * depth ≤ siblings.length <;>
    simp [evaluate, AncestorSighash.digest, AncestorSighash.node, valid, guard, failure,
      CompiledMerkle.root_eq, CompiledSighash.evaluateWithTag_eq, List.map_take]

end RegScript.NanoBase.Ancestor
