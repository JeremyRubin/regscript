import RegScript.Compute
import RegScript.HashPricingTrees

/-! Hash work is evaluated in natural numbers at the validated operand
lengths. Clang must recover the same expressions, local bindings and
conversions that the restricted programs specify. -/
namespace RegScript.CSource.Compute
open RestrictedC

set_option maxRecDepth 4096

theorem blocks_source :
    cTree! "hash.c" "blocks" [] = Pricing.blocksProgram.tree := rfl

theorem vector_source :
    cTree! "hash.c" "vector_work" [] = Pricing.vector.tree := rfl

theorem chain_source :
    cTree! "hash.c" "chain_work" [] = Pricing.chain.tree := rfl

theorem declared_chain_source :
    cTree! "hash.c" "declared_chain_work" [] = Pricing.declaredChain.tree := rfl

theorem path_blocks_source :
    cTree! "hash.c" "path_blocks" [] = Pricing.pathBlocks.tree := rfl

theorem path_source :
    cTree! "hash.c" "path_work" [] = Pricing.path.tree := rfl

theorem declared_path_source :
    cTree! "hash.c" "declared_path_work" [] = Pricing.declaredPath.tree := rfl

theorem padded (len : Nat) :
    Pricing.blocksProgram.run Pricing.generated (fun _ => len) = Pricing.padding.run unitsProgram.eval len ∧
    Pricing.padding.run unitsProgram.eval len = RegScript.Compute.blocks len := by
  constructor <;> rfl

private def chainArgs (pre parts width size rounds : Nat) : Pricing.Arg → Nat
  | .pre => pre
  | .parts => parts
  | .width => width
  | .size => size
  | .rounds => rounds
  | _ => 0

def chain (pre parts width size rounds : Nat) :=
  Pricing.declaredChain.run Pricing.generated (chainArgs pre parts width size rounds)

def path (preimage depth leaf : Nat) :=
  Pricing.declaredPath.run Pricing.generated fun
    | .preimage => preimage
    | .depth => depth
    | .leaf => leaf
    | _ => 0

theorem chain_eq (pre parts width size rounds : Nat) :
    chain pre parts width size rounds = RegScript.Compute.chain pre parts width size rounds := by
  cases rounds <;> rfl

theorem path_eq (preimage depth leaf : Nat) :
    path preimage depth leaf = RegScript.Compute.path preimage depth leaf := by
  rfl

end RegScript.CSource.Compute
