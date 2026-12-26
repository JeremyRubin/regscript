import Zstd.Sequence.ExtraCode

/-! Read out the registers used by the field calculations. The
    aligned word survives both checks for the later offset update. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def extraStart (op : Alu) (w : Registers) :=
  op.left (w 11) (op.mask (op.subWord 0 (w 31)) 7 % 64)

def extraAmount (op : Alu) (base word width : Nat) :=
  op.addWord (op.signed 32 base)
    (op.right (op.right word 1) (op.xor width (2^64-1) % 64))

def literalRegs (op : Alu) (w : Registers) (room base : Nat) :=
  extraLiteral op (extraAlign op w room base)

def matchRegs (op : Alu) (w : Registers) (base : Nat) :=
  extraMatch op (extraLoadML op w base)

theorem literalRegs.values (op : Alu) (w : Registers) (room base : Nat) :
    let a := extraStart op w
    let b := op.left a (w 10 % 64)
    let c := op.left b (w 17 % 64)
    let t := literalRegs op w room base
    t 13 = a ∧ t 11 = b ∧ t 28 = c ∧ t 24 = op.signed 32 room ∧
      t 22 = extraAmount op base c (w 6) ∧
      ∀ i, i ∉ [5,11,13,22,24,28,29,30] → t i = w i := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,?_⟩
  intro i free
  simp at free
  simp only [literalRegs,extraLiteral,extraAlign,put,free,↓reduceIte]

theorem matchRegs.values (op : Alu) (w : Registers) (base : Nat) :
    let t := matchRegs op w base
    t 21 = extraAmount op base (w 11) (w 17) ∧ t 11 = op.plus 0 0 ∧
      ∀ i, i ∉ [5,11,16,17,21] → t i = w i := by
  refine ⟨rfl,rfl,?_⟩
  intro i free
  simp at free
  simp only [matchRegs,extraMatch,extraLoadML,put,free,↓reduceIte]

theorem extraUpdate.values (op : Alu) (w : Registers) :
    let t := extraUpdate op w
    t 26 = op.addWord (w 26) (2^64-1) ∧ t 31 = op.subWord (w 31) (w 7) ∧
      ∀ i, i ≠ 26 → i ≠ 31 → t i = w i := by
  refine ⟨rfl,rfl,?_⟩
  intro i count left
  simp only [extraUpdate,put,count,left,↓reduceIte]

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block
