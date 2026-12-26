import Zstd.Huffman.LastWeightCode
import ZstdFseWidthBits

/-! Both population counts reuse the proved floor-log implementation.
    For an input below 2048 the final subtraction from 32 computes
    one more than the floor log. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block.LastWeight

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 750000

private def zeros (op : Alu) (x : Nat) :=
  let inv := op.xor (Fse.spreadWord op x) (2^64-1)
  let pair := op.minus inv (op.mask (op.right inv 1) (op.plus 0x55555000 0x555))
  let mask := op.plus 0x33333000 0x333
  let quads := op.plus (op.mask pair mask) (op.mask (op.right pair 2) mask)
  let bytes := op.mask (op.plus quads (op.right quads 4)) (op.plus 0x0f0f1000 (2^64-0xf1))
  op.shift (op.mul bytes (op.plus 0x01010000 0x101)) 24

private theorem depth {x : Nat} (lo : 2 ≤ x) (hi : x < 2048) :
    rv.minus (rv.plus 0 32) (zeros rv x) = x.log2+1 := by
  have base : zeros rv x ^^^ 31 = x.log2 := Fse.widthBits_eq lo (by omega)
  have val := congrArg (fun k => k ^^^ 31) base
  rw [Nat.xor_assoc,Nat.xor_self,Nat.xor_zero] at val
  rw [val]
  have small : x.log2 < 11 := (Nat.log2_lt (by omega : x ≠ 0)).mpr hi
  exact (show ∀ i : Fin 11, rv.minus (rv.plus 0 32) (i.val ^^^ 31) = i.val+1 by
    decide +kernel) ⟨x.log2,small⟩

private def computed (op : Alu) (t : Registers) (src tmp d : Nat) :=
  pop op (pairs op (spread op t src tmp d) d) d

private theorem fields (op : Alu) (t : Registers) (src tmp d : Nat)
    (which : (src = 16 ∧ tmp = 17 ∧ d = 17) ∨ (src = 5 ∧ tmp = 6 ∧ d = 5)) :
    computed op t src tmp d d = op.minus (op.plus 0 32) (zeros op (t src)) ∧
      ∀ j, j ∉ [d,6,7] → computed op t src tmp d j = t j := by
  rcases which with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;> refine ⟨rfl,?_⟩ <;>
    intro j free <;> simp at free <;>
    simp only [computed,pop,pairs,spread,spreadStep,put,free,↓reduceIte]
  simp [free]

theorem LogCode.run {text : List Nat} {domain : Nat → Prop} {s : Cpu}
    {t : Registers} {m : RAM} {fuel pc src tmp d : Nat}
    (code : LogCode (loadLinked text 0) pc src tmp d) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel pc t m)
    (which : (src = 16 ∧ tmp = 17 ∧ d = 17) ∨ (src = 5 ∧ tmp = 6 ∧ d = 5))
    (lo : 2 ≤ t src) (hi : t src < 2048) :
    ∃ r, r d = (t src).log2+1 ∧ (∀ j, j ∉ [d,6,7] → r j = t j) ∧
      Link.AtPC text domain s (fuel+33) (pc+33) r m := by
  obtain ⟨value,keep⟩ := fields rv t src tmp d which
  have a := hit.then_tail image (by decide) (code.lo rv _)
  have b := a.then_tail image (by decide) (code.mid rv _)
  exact ⟨_,value.trans (depth lo hi),keep,b.then_tail image (by decide) (code.high rv _)⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block.LastWeight
