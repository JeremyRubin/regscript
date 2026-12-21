import RegScript.CSource.Charge.Arithmetic
import RegScript.CSourceCompute

namespace RegScript.CSource.Price
open RestrictedC RestrictedC.Pricing
open CSource.Compute (code code_eq emitted arguments)

attribute [local irreducible] Compute.code

-- Reduce the safety conditions on the imported tree, keeping each
-- operator's obligation even when its result would be rounded away.
local macro "reducePrice" : tactic => `(tactic|
  (obtain ⟨s₁,s₂,s₃,s₄,s₅,s₆,s₇⟩ := Compute.signatures
   simp only [s₁,s₂,s₃,s₄,s₅,s₆,s₇]
   rw [code_eq]
   simp +decide only [emitted,blocksProgram,vector,chain,declaredChain,pathBlocks,path,declaredPath,
     setup,parent,pathSetup,Program.safe,Expr.safe,Op.safe,Expr.eval,Op.eval,arguments,
     generated,Padding.run,padding,units_eval,↓reduceIte,true_and,and_true]))

theorem blocks_safe (n : Nat) (bound : n + 9 + 64 < 2^31) :
    code.blocks.safe (arguments code.blocks.args [n]) := by
  reducePrice
  omega

theorem vector_safe (n count : Nat) (len : n ≤ 1024) (parts : count ≤ 64) :
    code.vector.safe (arguments code.vector.args [n,count]) := by
  reducePrice
  omega

theorem chain_safe (pre parts width size rounds : Nat) (space : pre + width + size ≤ 1024)
    (table : parts ≤ 62) (limit : rounds ≤ 255) :
    code.chain.safe (arguments code.chain.args [pre,parts,width,size,rounds]) := by
  have work := Nat.mul_le_mul limit
    (show (pre % 64 + width + size + 9 + 64 - 1) / 64 ≤ 17 by omega)
  reducePrice
  split <;> omega

theorem declared_chain_safe (pre parts width size rounds : Nat) (space : pre + width + size ≤ 1024)
    (table : parts ≤ 62) (limit : rounds ≤ 255) :
    code.declaredChain.safe (arguments code.declaredChain.args [pre,parts,width,size,rounds]) := by
  have work := Nat.mul_le_mul limit
    (show (pre + width + size + 9 + 64 - 1) / 64 ≤ 17 by omega)
  have visits := Nat.mul_le_mul (show rounds - 1 ≤ 254 by omega) table
  reducePrice
  by_cases h : rounds = 0 <;> simp only [h,↓reduceIte,and_true,Nat.zero_mul] <;> omega

/-- The path helpers run before the guard on the length of the parent.
Allow an entire block as prefix plus both counters and both nodes. -/
theorem path_blocks_safe (n size depth leaf : Nat) (fits : size ≤ n)
    (space : n ≤ 4000000 + 80) (levels : depth ≤ 127) (flag : leaf ≤ 1) :
    code.pathBlocks.safe (arguments code.pathBlocks.args [n,size,depth,leaf]) := by
  have parents := Nat.mul_le_mul levels (show (n + 9 + 64 - 1) / 64 ≤ 62502 by omega)
  have first := Nat.mul_le_mul flag (show (n - size + 9 + 64 - 1) / 64 ≤ 62502 by omega)
  reducePrice
  omega

theorem path_safe (logical depth leaf : Nat) (count : logical ≤ 128 * 62502)
    (levels : depth ≤ 127) (flag : leaf ≤ 1) :
    code.path.safe (arguments code.path.args [logical,depth,leaf]) := by
  reducePrice
  omega

theorem declared_path_safe (n depth leaf : Nat) (space : n ≤ 4000000 + 80)
    (levels : depth ≤ 127) (flag : leaf ≤ 1) :
    code.declaredPath.safe (arguments code.declaredPath.args [n,depth,leaf]) := by
  have work := Nat.mul_le_mul (show depth + leaf ≤ 128 by omega)
    (show (n + 9 + 64 - 1) / 64 + 1 ≤ 62503 by omega)
  reducePrice
  omega

end RegScript.CSource.Price
