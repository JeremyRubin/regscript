import WalkDescriptorPosition

/-! The tag stores agree on both paths and leave the signature and size
  in distinct cells from the summary words subsequently computed. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

open Native.Scan CSource.ReleaseScan

variable {domain : Nat → Prop} {v r w t u : Registers} {s : Cpu} {m a z : RAM}
  {text bytes : List Nat} {origin len site fuel dest pc reader slot i j n value size : Nat}
  {xs ys tail : ReleaseDirectory.Wire} {b : Compute.Byte}
  {result : Option (Nat × ReleaseDirectory.Wire)} {word byte addr : Nat}
  {program : List UInt8} {dir : ReleaseControl.Directory}
  {field : ReleaseDirectory.Descriptor} {fields : List ReleaseDirectory.Descriptor}
variable {first : Bool} {part : FieldPart}

def writeTag (v : Registers) (m : RAM) (i n : Nat) :=
  storeLE (storeLE (storeLE m 8 (row v i+8) (n/16)) 2 (row v i+24) 0)
    1 (row v i+26) (n%16)

structure DescriptorCells (v : Registers) (m : RAM) (i : Nat)
    (field : ReleaseDirectory.Descriptor) : Prop where
  width : readLE m 8 (row v i+8) = field.size
  mask : readLE m 2 (row v i+24) = field.returns
  arity : readLE m 1 (row v i+26) = field.arity

theorem tagMask (n : Nat) : rv.mask n 15 = n % 16 := Nat.and_two_pow_sub_one_eq_mod n 4

theorem tagShift (n : Nat) : rv.right n 4 = n / 16 := Nat.shiftRight_eq_div_pow n 4

theorem tagStores.run (p : Position v w first i) (bounds : FieldBounds domain v origin len) (n : Nat) :
    Link.Reaches domain (tagStores rv site first w t (n/16) (n%16) 15) m
      ⟨address (tagPC site first (n%16)), t, writeTag v m i n⟩ := by
  obtain ⟨width, mask, arity⟩ := p.slots bounds
  have byte : rv.byte (n%16) = n%16 := Nat.mod_eq_of_lt (by omega)
  rw [tagStores, width, mask, arity, byte, tagPC]
  refine Link.Reaches.store rfl (Link.Reaches.store rfl (Link.Reaches.store rfl ?_))
  split <;> exact Link.Reaches.tail _ _ _ _

theorem writeTag.cells (small : n < 2^32) :
    DescriptorCells v (writeTag v m i n) i ⟨n/16,n%16,0⟩ := by
  constructor
  · unfold writeTag
    iterate 2 rw [read_disjoint _ _ _ _ _ _ (by omega)]
    exact read_store _ _ _ _ (by change n/16 < 2^64; omega)
  · rw [writeTag, read_disjoint _ _ _ _ _ _ (by omega)]
    exact read_store _ _ _ _ (by decide)
  exact read_store _ _ _ _ (by change n%16 < 256; omega)

theorem writeTag.outside (k : Nat) (outside : k < row v i+8 ∨ row v i+27 ≤ k) :
    writeTag v m i n k = m k := by
  unfold writeTag
  iterate 3 rw [store_outside _ _ _ _ _ (by omega)]

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
