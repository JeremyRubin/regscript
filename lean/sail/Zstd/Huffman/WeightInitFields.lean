import Zstd.Huffman.WeightInitLook
import Zstd.Sequence.StatesBits

/-! Read both starting states from the same reverse window. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {u : Registers}
  {m : RAM} {start fuel n base : Nat}

structure WeightInitial (u r : Registers) (input : ByteArray) (left log : Nat) : Prop where
  first : Zstd.field Zstd.bitRead input left log = some (r 6,left-log)
  second : Zstd.field Zstd.bitRead input (left-log) log = some (r 16,r 5)
  remaining : r 5 = left-2*log
  data : r 10 = u 10
  index : r 11 = 0
  threshold : r 12 = 63
  table : r 13 = u 2+472
  weights : r 14 = u 2+212
  limit : r 15 = 254
  step : r 17 = 8
  kept : ∀ i, i ∉ [5,6,7,11,12,13,14,15,16,17,28,29] → r i = u i

private theorem fieldRegs (op : Alu) (v : Registers) :
    let r := weightFields op (weightAlign op v)
    let word := op.left (v 17) (op.mask (op.subWord 0 (v 12)) 7 % 64)
    let shift := op.subWord (op.plus 0 63) (v 16) % 64
    r 6 = op.right (op.right word 1) shift ∧
    r 16 = op.right (op.right (op.left word (v 16 % 64)) 1) shift ∧
    r 5 = op.subWord (v 13) (v 14) ∧
    r 11 = op.plus 0 0 ∧ r 12 = op.plus 0 63 ∧
    r 13 = op.plus (v 2) 472 ∧ r 14 = op.plus (v 2) 212 ∧
    r 15 = op.plus 0 254 ∧ r 17 = op.plus 0 8 ∧
    ∀ i, i ∉ [5,6,7,11,12,13,14,15,16,17] → r i = v i := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
  intro i free
  simp at free
  simp only [weightFields,weightAlign,put,free,↓reduceIte]

theorem WeightInitCode.run {left log : Nat} {input : ByteArray}
    (code : WeightInitCode (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+519) u m)
    (data : u 10 = base) (pos : u 13 = left) (width : u 14 = 2*log)
    (depth : u 16 = log) (shift : u 12 = left%8) (enough : 2*log ≤ left)
    (small : log ≤ 6) (bounds : left ≤ 8 * input.size) (size : input.size < 128)
    (fits : base + input.size < 2^64)
    (bytes : ∀ i, i < input.size → (m (base + i)).toNat = Zstd.byteAt input i)
    (src : Mapped domain input.size base) (stack : u 2+472 < 2^64) :
    ∃ k r, WeightInitial u r input left log ∧ Link.AtPC text domain s k (start+704) r m := by
  have len : (left+7)/8 ≤ input.size := by omega
  obtain ⟨k,v,value,same,ready⟩ := code.look image hit data (show (u 13+7)/8 = (left+7)/8 by rw [pos])
    (by omega) (by omega) (fun i lo hi => src i lo (by omega))
  have aligned := ready.then_tail image (by decide) (code.align rv _)
  have done := aligned.then_tail image (by decide) (code.fields rv _)
  have word : rv.left (v 17) (rv.mask (rv.subWord 0 (v 12)) 7 % 64) = window input left 0 := by
    rw [value,same 12 (by decide)]
    exact window.loaded bytes rfl len (by omega) (by omega)
  obtain ⟨one,two,bits,index,threshold,table,weights,limit,step,kept⟩ := fieldRegs rv v
  rw [word,same 16 (by decide),depth,show rv.plus 0 63 = 63 from rfl] at one two
  rw [window.read input (by omega) (by omega), Nat.zero_add] at one
  rw [window.advance input left 0 (by omega), Nat.zero_add,window.read input (by omega) (by omega)]
    at two
  rw [same 13 (by decide),same 14 (by decide),pos,width,wordDifference enough (by omega)] at bits
  rw [same 2 (by decide)] at table weights
  refine ⟨_,_,⟨?_,?_,bits,(kept 10 (by decide)).trans (same 10 (by decide)),index,threshold,
    table.trans (Nat.mod_eq_of_lt stack),weights.trans (Nat.mod_eq_of_lt (by omega)),limit,step,?_⟩,
    done⟩
  · rw [one,Zstd.field,guard,if_pos (by omega)]
    rfl
  · rw [two,bits,Zstd.field,guard,if_pos (by omega),show 2*log = log+log by omega,← Nat.sub_sub]
    rfl
  intro i free
  simp at free
  exact (kept i (by simp [free])).trans (same i (by simp [free]))


end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block
