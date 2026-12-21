import RegScript.CSource.Charge.PriceBounds
import RegScript.CSource.Hash.PathBounds

namespace RegScript.CSource.Price
open RestrictedC.Pricing (Program PaddingExact generated)
open Charge (SizeABI)

attribute [local irreducible] Compute.code

/-- The imported blocks body has no recursive calls. -/
def pad (abi : SizeABI) (n : Nat) := Compute.code.blocks.word abi id (Compute.arguments Compute.code.blocks.args [n])

theorem pad_exact (abi : SizeABI) : PaddingExact (pad abi) := by
  intro n room
  have h := (RestrictedC.Pricing.Program.exact Compute.code.blocks abi (pad := generated.blocks)
    (fun _ _ => rfl) _ (blocks_safe n room)).1
  rw [Compute.code_eq] at h
  rw [pad,Compute.code_eq]
  exact h

theorem pad_eq (abi : SizeABI) (n : Nat) (room : n ≤ 1024) :
    pad abi n = VM.blocks n :=
  pad_exact abi n (by omega)

def run (abi : SizeABI) (p : Program) (args : List Nat) :=
  p.word abi (pad abi) (Compute.arguments p.args args)

theorem run_eq (abi : SizeABI) {p : Program} {args : List Nat}
    (safe : p.safe (Compute.arguments p.args args)) :
    run abi p args = p.run Compute.helpers (Compute.arguments p.args args) := by
  rw [Compute.helpers_eq]
  exact (p.exact abi (pad_exact abi) _ safe).1

def vector (abi : SizeABI) (n count : Nat) :=
  run abi Compute.code.vector [n,count]

theorem vector_eq (abi : SizeABI) (n count : Nat) (len : n ≤ 1024) (parts : count ≤ 64) :
    vector abi n count = VM.blocks n + VM.units count :=
  (run_eq abi (vector_safe n count len parts)).trans (Compute.vector_eq n count)

def chain (abi : SizeABI) (pre parts width size rounds : Nat) :=
  run abi Compute.code.declaredChain [pre,parts,width,size,rounds]

theorem chain_eq (abi : SizeABI) (pre parts width size rounds : Nat)
    (space : pre + width + size ≤ 1024) (table : parts ≤ 62) (limit : rounds ≤ 255) :
    chain abi pre parts width size rounds = RegScript.Compute.chain pre parts width size rounds :=
  (run_eq abi (declared_chain_safe _ _ _ _ _ space table limit)).trans
    (Compute.chain_eq pre parts width size rounds)

def logical (abi : SizeABI) (n size depth leaf : Nat) :=
  run abi Compute.code.pathBlocks [n,size,depth,leaf]

theorem logical_eq (abi : SizeABI) (n size depth leaf : Nat) (fits : size ≤ n)
    (space : n ≤ 4000000 + 80) (levels : depth ≤ 127) (flag : leaf ≤ 1) :
    logical abi n size depth leaf = depth * VM.blocks n + leaf * VM.blocks (n-size) :=
  (run_eq abi (path_blocks_safe _ _ _ _ fits space levels flag)).trans
    (Compute.logical_eq n size depth leaf)

def path (abi : SizeABI) (n depth leaf : Nat) :=
  run abi Compute.code.declaredPath [n,depth,leaf]

theorem path_eq (abi : SizeABI) (n depth leaf : Nat) (space : n ≤ 4000000 + 80)
    (levels : depth ≤ 127) (flag : leaf ≤ 1) :
    path abi n depth leaf = RegScript.Compute.path n depth leaf :=
  (run_eq abi (declared_path_safe _ _ _ space levels flag)).trans (Compute.path_eq n depth leaf)

/-- The preimage guard in path follows both price computations. Include
the other pricing branch and its dependence on the first result. -/
theorem before_guard (abi : SizeABI) (pre : Nat) (packed mode : UInt8) (room : pre ≤ 4000000) :
    let size := HashPath.nodeBytes packed
    let n := HashPath.parentBytes pre (HashPath.width packed) size
    let d := HashPath.depth mode
    let f := HashPath.hasLeaf mode
    let blocks := logical abi n size d f
    n < 2^32 ∧ blocks = d * VM.blocks n + f * VM.blocks (n - size) ∧
      blocks < 2^32 ∧ path abi n d f = RegScript.Compute.path n d f ∧
      run abi Compute.code.path [blocks,d,f] =
        1 + (2 + d + 7) / 8 + blocks + d + f := by
  intro size n d f blocks
  have small : size ≤ 32 := by rw [show size = _ from HashPath.size_eq packed]; omega
  have levels : d ≤ 127 := by rw [show d = _ from HashPath.depth_eq mode]; omega
  have flag : f ≤ 1 := by
    have := mode.toNat_lt
    rw [show f = _ from HashPath.leaf_eq mode]
    omega
  have parent : n = pre + 2 * HashPath.width packed + 2 * size := HashPath.parent_eq _ _ _
  have width := (HashPath.width_bounds packed).2.1
  have len : n ≤ 4000000 + 80 := by omega
  have tally := logical_eq abi n size d f (by omega) len levels flag
  have count : blocks ≤ 128 * 62502 := by
    have a := Nat.mul_le_mul levels (show VM.blocks n ≤ 62502 by unfold VM.blocks; omega)
    have b := Nat.mul_le_mul flag (show VM.blocks (n-size) ≤ 62502 by unfold VM.blocks; omega)
    rw [show blocks = _ from tally]
    omega
  refine ⟨by omega,tally,by omega,path_eq abi _ _ _ len levels flag,?_⟩
  rw [run_eq abi (path_safe _ _ _ count levels flag),Compute.code_eq,Compute.helpers_eq]
  rfl

end RegScript.CSource.Price
