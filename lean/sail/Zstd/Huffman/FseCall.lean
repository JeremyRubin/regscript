import VerifierFetch
import Zstd.Huffman.FseCallVerifier

/-! read_fse for Huffman weights uses a six-bit table log and
    twelve symbols. The stack cursor covers only the weight bytes. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 200000

def weightFseRAM (t : Registers) (a : RAM) :=
  let m := storeLE (storeLE a 8 (t 2+88) (t 14)) 8 (t 2+80) (t 10)
  storeLE (storeLE m 8 (t 2+728) (t 22)) 8 (t 2+736) (t 21)

structure WeightFseCall (t r : Registers) (a : RAM) : Prop where
  kept : ∀ i, i ∉ [1,10,11,12,13,14,26] → r i = t i
  stack : r 2 = t 2
  link : r 1 = address (ZstdPC.block+98)
  input : r 10 = t 2+728
  table : r 11 = t 2+472
  log : r 12 = t 2+468
  max : r 13 = 6
  size : r 14 = 12
  out : r 26 = t 13
  limit : readLE (weightFseRAM t a) 8 (t 2+88) = t 14
  frame : readLE (weightFseRAM t a) 8 (t 2+80) = t 10
  src : readLE (weightFseRAM t a) 8 (r 10) = t 22
  len : readLE (weightFseRAM t a) 8 (r 10+8) = t 21

variable {domain : Nat → Prop} {s : Cpu} {w t r : Registers} {a m : RAM} {fuel : Nat}

theorem WeightFseCall.fixed (call : WeightFseCall t r a) (prev : Fixed w t) : Fixed w r := by
  refine ⟨call.stack.trans prev.stack,?_⟩
  intro i quiet other free
  refine (call.kept i ?_).trans (prev.kept i quiet other free)
  simp [volatile] at quiet
  simp [slots] at free
  simp
  omega

theorem weightFseRAM.scratch (prev : Fixed w t) (scratch : Scratch w m a) :
    Scratch w m (weightFseRAM t a) := by
  have := prev.stack
  exact (((scratch.store (by omega) (by omega) _).store (by omega) (by omega) _).store
    (by omega) (by omega) _).store (by omega) (by omega) _

theorem weightFseRAM.outside (i : Nat) (spill : i < t 2+80 ∨ t 2+96 ≤ i)
    (cursor : i < t 2+728 ∨ t 2+744 ≤ i) : weightFseRAM t a i = a i := by
  unfold weightFseRAM
  repeat rw [store_outside _ _ _ _ _ (by omega)]

private theorem weightArgs (op : Alu) (t : Registers) :
    let r := put (weightFseArgs op t) 1 (address (ZstdPC.block+98))
    (∀ i, i ∉ [1,10,11,12,13,14,26] → r i = t i) ∧
    r 1 = address (ZstdPC.block+98) ∧ r 10 = op.plus (t 2) 728 ∧
    r 11 = op.plus (t 2) 472 ∧ r 12 = op.plus (t 2) 468 ∧
    r 13 = op.plus 0 6 ∧ r 14 = op.plus 0 12 ∧ r 26 = op.plus (t 13) 0 := by
  refine ⟨?_,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  intro i free
  simp at free
  simp only [weightFseArgs,put,free,↓reduceIte]

private theorem WeightFseCode.run {text : List Nat}
    (code : WeightFseCode (loadLinked text 0) ZstdPC.block ZstdPC.readFse) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (ZstdPC.block+86) t a) (space : t 2+848 < 2^64) :
    ∃ r, WeightFseCall t r a ∧ Link.AtPC text domain s (fuel+12) ZstdPC.readFse r (weightFseRAM t a) := by
  have fit (i : Nat) (pos : 0 < i) (phys : i < 32) : t i < 2^64 := by
    obtain ⟨_,_,ready,_⟩ := hit
    obtain ⟨v,val,_⟩ := ready.gprs ⟨i-1,by omega⟩
    change v.toNat = t (i-1+1) at val
    rw [Nat.sub_add_cancel pos] at val
    rw [← val]
    exact v.isLt
  have add (k : Nat) (small : k < 848) : rv.plus (t 2) k = t 2+k :=
    Nat.mod_eq_of_lt (by omega)
  have before : Link.AtPC text domain s (fuel+10) (ZstdPC.block+96) (weightFseArgs rv t)
      (weightFseRAM t a) := by
    apply hit.then_segment image (k := 10) (by decide)
    rw [code.args,add 88 (by decide),add 80 (by decide),add 728 (by decide),add 736 (by decide)]
    exact Link.Reaches.store rfl (Link.Reaches.store rfl
      (Link.Reaches.store rfl (Link.Reaches.store rfl (Link.Reaches.tail _ _ _ _))))
  have called := before.then_tail image (by decide) (Replay.direct_call code.call _)
  obtain ⟨kept,link,input,table,log,max,size,out⟩ := weightArgs rv t
  rw [add 728 (by decide)] at input
  rw [add 472 (by decide)] at table
  rw [add 468 (by decide)] at log
  rw [show rv.plus (t 13) 0 = t 13 from Nat.mod_eq_of_lt (fit 13 (by decide) (by decide))] at out
  refine ⟨_,⟨kept,kept 2 (by decide),link,input,table,log,max,size,out,?_,?_,?_,?_⟩,called⟩
  · refine (read_same _ _ ?_).trans
      (read_store a 8 _ _ (fit 14 (by decide) (by decide)))
    intro i lo hi
    unfold weightFseRAM
    repeat rw [store_outside _ _ _ _ _ (by omega)]
  · refine (read_same _ _ ?_).trans (read_store (storeLE a 8 (t 2+88) (t 14))
      8 _ _ (fit 10 (by decide) (by decide)))
    intro i lo hi
    unfold weightFseRAM
    repeat rw [store_outside _ _ _ _ _ (by omega)]
  · rw [input,weightFseRAM]
    let base := storeLE (storeLE a 8 (t 2+88) (t 14)) 8 (t 2+80) (t 10)
    refine (read_same 8 (t 2+728) ?_).trans
      (read_store base 8 _ _ (fit 22 (by decide) (by decide)))
    intro i _ hi
    exact store_outside _ _ _ _ _ (.inl hi)
  rw [input,weightFseRAM]
  exact read_store _ 8 _ _ (fit 21 (by decide) (by decide))

theorem zstdWeightFseCall (hit : Link.AtPC Verifier.text domain s fuel (ZstdPC.block+86) t a)
    (space : t 2+848 < 2^64) :
    ∃ r, WeightFseCall t r a ∧
      Link.AtPC Verifier.text domain s (fuel+12) ZstdPC.readFse r (weightFseRAM t a) :=
  zstd_weight_fse_call.run verifier_image hit space

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block
