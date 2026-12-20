import RegScript.Compute
import RegScript.CSource.Charge.Price
import RegScript.CSourceCharge

namespace RegScript.CSource.Compute
open RestrictedC

set_option maxRecDepth 8192

structure Functions (α : Type) where
  blocks : α
  vector : α
  chain : α
  declaredChain : α
  pathBlocks : α
  path : α
  declaredPath : α

def source : Functions Tree := {
  blocks := cTree! "hash.c" "blocks" []
  vector := cTree! "hash.c" "vector_work" []
  chain := cTree! "hash.c" "chain_work" []
  declaredChain := cTree! "hash.c" "declared_chain_work" []
  pathBlocks := cTree! "hash.c" "path_blocks" []
  path := cTree! "hash.c" "path_work" []
  declaredPath := cTree! "hash.c" "declared_path_work" [] }

def emitted : Functions Pricing.Program :=
  ⟨Pricing.blocksProgram, Pricing.vector, Pricing.chain, Pricing.declaredChain,
    Pricing.pathBlocks, Pricing.path, Pricing.declaredPath⟩

theorem blocks_source : source.blocks = Pricing.blocksProgram.tree := rfl
theorem vector_source : source.vector = Pricing.vector.tree := rfl
theorem chain_source : source.chain = Pricing.chain.tree := rfl
theorem declared_chain_source : source.declaredChain = Pricing.declaredChain.tree := rfl
theorem path_blocks_source : source.pathBlocks = Pricing.pathBlocks.tree := rfl
theorem path_source : source.path = Pricing.path.tree := rfl
theorem declared_path_source : source.declaredPath = Pricing.declaredPath.tree := rfl

def read (t : Functions Tree) : Option (Functions Pricing.Program) := do
  return ⟨← Price.read t.blocks, ← Price.read t.vector, ← Price.read t.chain,
    ← Price.read t.declaredChain, ← Price.read t.pathBlocks, ← Price.read t.path,
    ← Price.read t.declaredPath⟩

theorem recovered : read source = some emitted := by
  rw [read,blocks_source,vector_source,chain_source,declared_chain_source,
    path_blocks_source,path_source,declared_path_source,Price.blocks_round_trip,
    Price.vector_round_trip,Price.chain_round_trip,Price.declared_chain_round_trip,
    Price.path_blocks_round_trip,Price.path_round_trip,Price.declared_path_round_trip]
  rfl

def code := (read source).get (by rw [recovered]; rfl)

theorem code_eq : code = emitted :=
  Option.some.inj ((Option.some_get _).trans recovered)

/-- The padding helper calls only units. Its value cannot depend on
the interpretation supplied for nested calls to blocks. -/
theorem padding_eq (round : Nat → Nat → Nat) (nested : Nat → Nat) (len : Nat) :
    code.blocks.run ⟨round,nested⟩ (fun _ => len) = round (len + 9) 64 := by
  rw [code_eq]
  rfl

def blocks (len : Nat) := code.blocks.run ⟨Charge.sizeCode.eval,id⟩ (fun _ => len)

theorem blocks_eq (len : Nat) : blocks len = RegScript.Compute.blocks len := by
  rw [blocks,padding_eq,Charge.size_code]
  rfl

def helpers : Pricing.Helpers := ⟨Charge.sizeCode.eval,blocks⟩

theorem helpers_eq : helpers = Pricing.generated := by
  have pad : blocks = Pricing.padding.run unitsProgram.eval := funext blocks_eq
  rw [helpers,Charge.size_code,pad]
  rfl

def vectorArgs (len parts : Nat) : Pricing.Arg → Nat
  | .length => len
  | .parts => parts
  | _ => 0

def chainArgs (pre parts width size rounds : Nat) : Pricing.Arg → Nat
  | .pre => pre
  | .parts => parts
  | .width => width
  | .size => size
  | .rounds => rounds
  | _ => 0

def pathArgs (preimage size depth leaf : Nat) : Pricing.Arg → Nat
  | .preimage => preimage
  | .size => size
  | .depth => depth
  | .leaf => leaf
  | _ => 0

def vector (len parts : Nat) := code.vector.run helpers (vectorArgs len parts)

def chain (pre parts width size rounds : Nat) :=
  code.declaredChain.run helpers (chainArgs pre parts width size rounds)

def logical (preimage size depth leaf : Nat) :=
  code.pathBlocks.run helpers (pathArgs preimage size depth leaf)

def path (preimage depth leaf : Nat) :=
  code.declaredPath.run helpers (pathArgs preimage 0 depth leaf)

theorem vector_eq (len parts : Nat) :
    vector len parts = RegScript.Compute.blocks len + (parts + 7) / 8 := by
  rw [vector,code_eq,helpers_eq]
  rfl

theorem chain_eq (pre parts width size rounds : Nat) :
    chain pre parts width size rounds = RegScript.Compute.chain pre parts width size rounds := by
  rw [chain,code_eq,helpers_eq]
  cases rounds <;> rfl

theorem logical_eq (preimage size depth leaf : Nat) :
    logical preimage size depth leaf =
      depth * RegScript.Compute.blocks preimage + leaf * RegScript.Compute.blocks (preimage - size) := by
  rw [logical,code_eq,helpers_eq]
  rfl

theorem path_eq (preimage depth leaf : Nat) :
    path preimage depth leaf = RegScript.Compute.path preimage depth leaf := by
  rw [path,code_eq,helpers_eq]
  rfl

end RegScript.CSource.Compute
