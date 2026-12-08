import RegScript.SLHPathBinding

namespace RegScript.SLH128s
open VM (bigEndian unsigned unsigned_bigEndian)

private def treeIndex (digest : Bytes) (i : Nat) : Nat := i * 2^12 + bits digest (12*i) 12

private def leafInput (pre digest sig : Bytes) (i : Nat) : Bytes :=
  pre ++ bigEndian 0 4 ++ bigEndian (treeIndex digest i) 4 ++ element sig (1 + i*13)

private def treeRoot (pre digest sig : Bytes) (i : Nat) : Bytes :=
  pathFrom pre 0 (treeIndex digest i) (hash16 (leafInput pre digest sig i))
    (authPath sig (1+i*13+1) 12)

private def compressInput (pad digest sig : Bytes) (tree leaf : Nat) : Bytes :=
  addressPrefix pad 0 tree 4 leaf ++ List.replicate 8 0 ++
    (List.range 14).flatMap (treeRoot (addressPrefix pad 0 tree 3 leaf) digest sig)

/-- A merge in the two actual FORS verifications with the same signature,
seed and address: root compression, leaf hash, or one authentication path. -/
def ForsMerge (pad left right sig : Bytes) (tree leaf : Nat) : Prop :=
  HashMerge (compressInput pad left sig tree leaf) (compressInput pad right sig tree leaf) ∨
  ∃ i < 14,
    let pre := addressPrefix pad 0 tree 3 leaf
    let x := leafInput pre left sig i
    let y := leafInput pre right sig i
    HashMerge x y ∨ PathMerge pre pre 0 (treeIndex left i) (treeIndex right i)
      (hash16 x) (hash16 y) (authPath sig (1+i*13+1) 12)

private theorem index_fits (d : Bytes) (i : Nat) (hi : i < 14) : treeIndex d i < 256^4 := by
  have field : bits d (12*i) 12 < 2^12 := Nat.mod_lt _ (by decide)
  unfold treeIndex
  omega

/-- With a fixed signature and fixed tree/keypair addresses, recovering the
same FORS key from different selected leaf indices identifies an actual
truncated SHA-256 merge on those two verification traces. -/
theorem fors_indices_eq_or_merge (pad left right sig : Bytes) (tree leaf : Nat)
    (hsig : sig.length = 7856)
    (eq : forsRoot pad left sig tree leaf = forsRoot pad right sig tree leaf) :
    (∀ i < 14, bits left (12*i) 12 = bits right (12*i) 12) ∨
      ForsMerge pad left right sig tree leaf := by
  change hash16 (compressInput pad left sig tree leaf) = hash16 (compressInput pad right sig tree leaf) at eq
  by_cases cin : compressInput pad left sig tree leaf = compressInput pad right sig tree leaf
  · let pre := addressPrefix pad 0 tree 3 leaf
    have roots : (List.range 14).flatMap (treeRoot pre left sig) =
        (List.range 14).flatMap (treeRoot pre right sig) := List.append_cancel_left cin
    have each := flatMap_eq_blocks _ _ _ (fun i _ => by simp [treeRoot]) roots
    by_cases merge : ForsMerge pad left right sig tree leaf
    · exact .inr merge
    left
    intro i hi
    let x := leafInput pre left sig i
    let y := leafInput pre right sig i
    have widths := authPath_widths sig (1+i*13+1) 12 (by omega)
    have path := pathFrom_eq_or_merge pre pre 0 (treeIndex left i) (treeIndex right i)
      (hash16 x) (hash16 y) _ rfl (hash16_length _) (hash16_length _) widths
      (each i (List.mem_range.mpr hi))
    rcases path with nodes | pathCollision
    · by_cases ineq : x = y
      · have enc := List.append_cancel_left (as := pre ++ bigEndian 0 4) (by
          simpa only [x, y, leafInput, List.append_assoc] using ineq :
            (pre ++ bigEndian 0 4) ++ (bigEndian (treeIndex left i) 4 ++ element sig (1 + i*13)) =
            (pre ++ bigEndian 0 4) ++ (bigEndian (treeIndex right i) 4 ++ element sig (1 + i*13)))
        have same := congrArg unsigned ((splitAppend (by simp) enc).1)
        rw [unsigned_bigEndian _ _ (index_fits left i hi), unsigned_bigEndian _ _ (index_fits right i hi)] at same
        exact Nat.add_left_cancel same
      · exact False.elim (merge (.inr ⟨i,hi,.inl ⟨ineq,nodes⟩⟩))
    · exact False.elim (merge (.inr ⟨i,hi,.inr pathCollision⟩))
  · exact .inr (.inl ⟨cin,eq⟩)

end RegScript.SLH128s
