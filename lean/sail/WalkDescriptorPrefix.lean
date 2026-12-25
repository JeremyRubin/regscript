import WalkDescriptorExtensionCode

/-! For each short result count, the RV64 shift of all ones followed by
  a complement yields exactly the parser's low-bit prefix. -/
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

private theorem prefixValue (n : Nat) (small : n < 15) :
    rv.xor (rv.left (2^64-1) (n%64)) (2^64-1) = 2^n-1 ∧ 2^n-1 < 32768 :=
  (show ∀ k : Fin 15, rv.xor (rv.left (2^64-1) (k.val%64)) (2^64-1) = 2^k.val-1 ∧
      2^k.val-1 < 32768 by decide +kernel) ⟨n,small⟩

private theorem prefixFacts (op : Alu) (first : Bool) (w : Registers) :
    let t := prefixRegs op first w
    Restores w t ∧ t 10 = op.xor (op.left
      (if first then op.plus 0 (2^64-1) else w 24) (w (extReg first) % 64)) (2^64-1) := by
  cases first <;> refine ⟨?_, rfl⟩
  all_goals
    intro k ne quiet
    have free : k ≠ 10 := by simp [volatile] at quiet; omega
    simp only [prefixRegs, Bool.false_eq_true, ↓reduceIte, put, free]

theorem ExtensionCode.prefix (code : ExtensionCode (loadLinked text 0) site)
    (image : Link.Image text) (p : Position v w first i)
    (hit : Link.AtPC text domain s fuel (prefixPC site first) w m)
    (count : w (extReg first) = n) (small : n < 15) :
    ∃ steps t, Link.AtPC text domain s steps (maskPC site first) t m ∧
      Restores w t ∧ t 10 = 2^n-1 ∧ 2^n-1 < 32768 := by
  have step := hit.then_tail image (by cases first <;> decide) (code.prefixMask first rv w)
  obtain ⟨same, val⟩ := prefixFacts rv first w
  have left : (if first then rv.plus 0 (2^64-1) else w 24) = 2^64-1 := by
    split
    · decide
    exact (p.later (by simp_all)).2.2.2
  rw [left, count] at val
  exact ⟨_, _, step, same, val.trans (prefixValue n small).1, (prefixValue n small).2⟩

theorem ExtensionCode.storeMask (code : ExtensionCode (loadLinked text 0) site)
    (image : Link.Image text) (bounds : FieldBounds domain v origin len) (p : Position v w first i)
    (hit : Link.AtPC text domain s fuel (maskPC site first) w m)
    (mask : w 10 = n) (small : n < 32768) :
    Link.AtPC text domain s (fuel+1) (descriptorDone site first) w
      (storeLE m 2 (row v i+24) n) := by
  have half : rv.half (w 10) = n := by rw [mask]; exact Nat.mod_eq_of_lt (by omega)
  apply hit.then_segment image (by decide)
  rw [code.store, (p.slots bounds).2.1, half]
  exact Link.Reaches.store rfl (Link.Reaches.tail _ _ _ _)


theorem setMask (stored : DescriptorCells v m i field) (small : n < 32768) :
    let a := storeLE m 2 (row v i+24) n
    DescriptorCells v a i { field with returns := n } ∧ WithinRow v i a m := by
  refine ⟨⟨?_, read_store _ _ _ _ (by change n < 65536; omega), ?_⟩,
    fun k outside => store_outside _ _ _ _ _ (by omega)⟩
  · exact (read_disjoint _ _ _ _ _ _ (by omega)).trans stored.width
  exact (read_disjoint _ _ _ _ _ _ (by omega)).trans stored.arity

theorem setArity (stored : DescriptorCells v m i field) (n : Nat) :
    let a := storeLE m 1 (row v i+26) (n%16)
    DescriptorCells v a i { field with arity := n%16 } ∧ WithinRow v i a m := by
  refine ⟨⟨?_, ?_, read_store _ _ _ _ (by change n%16 < 256; omega)⟩,
    fun k outside => store_outside _ _ _ _ _ (by omega)⟩
  · exact (read_disjoint _ _ _ _ _ _ (by omega)).trans stored.width
  exact (read_disjoint _ _ _ _ _ _ (by omega)).trans stored.mask

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
