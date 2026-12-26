import Link.Effects
import Zstd.Huffman.WeightBitsCode
import RegScript.RVZstdLog

/-! The register allocation differs from the sequence marker. The
    spread and population count compute the same log8 expression. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 160000

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {w t : Registers}
  {m : RAM} {fuel start log : Nat}

private def weightLog (op : Alu) (w : Registers) :=
  weightCount op (weightPairs op (weightSpread op w))

private theorem weightLog.result (op : Alu) (w : Registers) :
    weightLog op w 12 = RVZstd.log8 op (w 11) := rfl

private theorem weightLog.keep (op : Alu) (w : Registers) (i : Nat)
    (a : i ≠ 11) (b : i ≠ 12) (c : i ≠ 14) : weightLog op w i = w i := by
  simp only [weightLog,weightSpread,weightPairs,weightCount,put,a,b,c,↓reduceIte]

private theorem WeightBitsCode.marker (code : WeightBitsCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+106) w m)
    (positive : 0 < w 11) (byte : w 11 < 256) :
    ∃ t, t 12 = (w 11).log2 ∧ t 13 = rv.left (w 13) 3 ∧
      (∀ i, i ∉ [11,12,13,14] → t i = w i) ∧
      Link.AtPC text domain s (fuel+31) (start+498) t m := by
  have step := code.index rv w
  rw [show rv.plus 0 1 = 1 from rfl] at step
  let u := weightIndex rv w
  have same (i : Nat) (a : i ≠ 12) (b : i ≠ 13) : u i = w i := by
    simp only [u,weightIndex,put,a,b,↓reduceIte]
  by_cases one : w 11 = 1
  · rw [if_neg (fun ne => ne one)] at step
    have path := (hit.then_tail image (by decide) step).then_tail image (by decide) (code.one rv u)
    have done := path.weaken 26
    rw [show 26+(fuel+3+2) = fuel+31 by omega] at done
    refine ⟨_,?_,rfl,?_,done⟩
    · rw [one]; rfl
    intro i free
    simp at free
    rw [put,if_neg free.2.1,same i free.2.1 free.2.2.1]
  rw [if_pos one] at step
  have spread := (hit.then_tail image (by decide) step).then_tail image (by decide) (code.spread rv u)
  have pairs := spread.then_tail image (by decide) (code.pairs rv _)
  have done := pairs.then_tail image (by decide) (code.count rv _)
  refine ⟨weightLog rv u,(weightLog.result rv u).trans (RVZstd.log8_eq positive byte),
    weightLog.keep rv u 13 (by decide) (by decide) (by decide),?_,done⟩
  intro i free
  simp at free
  exact (weightLog.keep rv u i free.1 free.2.1 free.2.2.2).trans (same i free.2.1 free.2.2.1)

private theorem thresholdValues (op : Alu) (w : Registers) (log : Nat) :
    let r := weightThreshold op w log
    r 13 = op.addWord (w 12) (w 13) ∧ r 14 = op.leftWord (op.signed 32 log) 1 ∧
    r 16 = op.signed 32 log ∧ ∀ i, i ∉ [13,14,16] → r i = w i := by
  refine ⟨rfl,rfl,rfl,?_⟩
  intro i free
  simp at free
  simp only [weightThreshold,put,free,↓reduceIte]

private theorem weightLeft {n b : Nat} (size : n < 128) (small : b < 8) :
    rv.addWord b (rv.left n 3) = 8*n+b := by
  change addw b (slli n 3) = _
  rw [addw,slli,Nat.shiftLeft_eq,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega),
    sx,if_pos (by omega)]
  omega

private theorem weightLogs (small : log ≤ 6) :
    rv.signed 32 log = log ∧ rv.leftWord (rv.signed 32 log) 1 = 2*log :=
  (show ∀ i : Fin 7, rv.signed 32 i.val = i.val ∧
    rv.leftWord (rv.signed 32 i.val) 1 = 2 * i.val by decide +kernel) ⟨log,by omega⟩

theorem WeightBitsCode.run (code : WeightBitsCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+106) w m)
    (positive : 0 < w 11) (byte : w 11 < 256) (size : w 13 < 128)
    (fits : w 2+468 < 2^64) (slot : Mapped domain 4 (w 2+468))
    (read : readLE m 4 (w 2+468) = log) (small : log ≤ 6) :
    let left := 8*w 13+(w 11).log2
    ∃ r, r 13 = left ∧ r 14 = 2*log ∧ r 16 = log ∧
      (∀ i, i ∉ [11,12,13,14,16] → r i = w i) ∧ r 12 = left%8 ∧
      Link.AtPC text domain s (fuel+35)
        (if left < 2*log then start+502 else start+519) r m := by
  intro left
  obtain ⟨v,power,index,same,path⟩ := code.marker image hit positive byte
  obtain ⟨bits,both,value,keep⟩ := thresholdValues rv v log
  have lo : (w 11).log2 < 8 := (Nat.log2_lt (Nat.ne_of_gt positive)).mpr byte
  rw [power,index,weightLeft size lo] at bits
  obtain ⟨exactLog,double⟩ := weightLogs small
  have need := both.trans double
  refine ⟨_,bits,need,value.trans exactLog,?_,?_,?_⟩
  · intro i free
    simp at free
    exact (keep i (by simp; omega)).trans (same i (by simp; omega))
  · rw [keep 12 (by decide),power]; unfold left; omega
  apply path.then_segment image (k := 4) (by decide)
  rw [code.check,same 2 (by decide),show rv.plus (w 2) 468 = w 2+468 from Nat.mod_eq_of_lt fits]
  refine Link.Reaches.load slot read ?_
  dsimp only
  rw [bits,need]
  by_cases bad : left < 2*log
  · rw [if_pos bad,if_neg (Nat.not_le_of_gt bad)]
    exact Link.Reaches.tail _ _ _ _
  rw [if_neg bad,if_pos (Nat.le_of_not_lt bad)]
  exact Link.Reaches.tail _ _ _ _

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block
