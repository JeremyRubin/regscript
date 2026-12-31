import VerifierFetch
import Zstd.Huffman.LastWeightDepthVerifier
import Zstd.Huffman.LastWeightWidthVerifier
import Zstd.Huffman.LastWeightGuardVerifier
import Zstd.Huffman.LastWeightStoreVerifier
import Zstd.Huffman.LastWeightResidual
import Zstd.Huffman.LastWeightStore

/-! The linked decoder accepts the inferred symbol only for a
    power-of-two residual and a positive even rank-one count. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block

open Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 500000

namespace LastWeight

variable {domain : Nat → Prop} {t r u : Registers} {a : RAM} {ws : List Nat}
  {text : List Nat} {start fuel : Nat} {s : Cpu}

theorem StoreCode.finish (code : StoreCode (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+584) u (logged t a ws))
    (h : Input domain t r a ws) (prev : Chosen r u ws) (power : gap ws = 2^(gap ws).log2) :
    Result text domain s start t r a ws := by
  obtain ⟨v,selected,go⟩ := code.bump image hit h prev
  obtain ⟨w,fixed,ready⟩ := code.save image go h selected
  have outside := finished.stable t a ws h.lastBound
  by_cases short : ones ws < 2
  · rw [if_pos short] at ready
    refine ⟨fuel+6+5,w,_,fixed.keep,outside,?_⟩
    rw [if_neg (fun ok => Nat.not_le.mpr short ok.2.1)]
    exact ready
  rw [if_neg short] at ready
  let b := put w 15 (rv.mask (w 6) 1)
  have keep : Keep r b := by
    intro j free
    have ne : j ≠ 15 := by simp at free; omega
    rw [show b j = w j from if_neg ne,fixed.keep j free]
  have bit : b 15 = ones ws%2 := by
    change rv.mask (w 6) 1 = _
    rw [fixed.count]
    exact Nat.and_two_pow_sub_one_eq_mod _ 1
  have branch := code.parity rv w
  dsimp only at branch
  rw [show put w 15 (rv.mask (w 6) 1) 15 = ones ws%2 from bit] at branch
  refine ⟨fuel+6+5+2,b,_,keep,outside,?_⟩
  split
  · next ok =>
    rw [if_neg (fun odd => odd ok.2.2)] at branch
    exact ⟨⟨fixed.depth,fixed.weight,fixed.count,fixed.weights,bit.trans ok.2.2,fixed.two,
      h.finalLog,h.finishedBin,h.finalByte⟩,ready.then_tail image (by decide) branch⟩
  next no =>
    rw [if_pos (fun even => no ⟨power,Nat.le_of_not_lt short,even⟩)] at branch
    exact ready.then_tail image (by decide) branch

end LastWeight

theorem zstdLastWeight {domain : Nat → Prop} {t r : Registers} {m a : RAM} {ws : List Nat}
    {fuel : Nat} {s : Cpu} (hit : Link.AtPC text domain s fuel (ZstdPC.block+339) r a)
    (h : Histogram.Input domain t m ws) (base : Histogram.Base t r)
    (bins : Histogram.Bins t m a ws) (total : r 16 = Histogram.sum ws)
    (valid : Histogram.valid ws) (frameTop : t 10+12 ≤ 2^64) (frameSlot : t 2+520 ≤ t 10) :
    LastWeight.Result text domain s ZstdPC.block t r a ws := by
  have input : LastWeight.Input domain t r a ws :=
    ⟨base.keep 2 (by decide),base.keep 10 (by decide),(base.keep 15 (by decide)).trans h.count,
      h.small,h.top,h.bins,bins.read,total,valid,frameTop,frameSlot⟩
  obtain ⟨k,v,depth,call⟩ := zstd_huffman_last_guard.depth zstd_huffman_last_depth
    verifier_image hit input
  obtain ⟨u,kept,count,stored,left,go⟩ :=
    zstd_huffman_last_guard.check verifier_image call input depth
  split at go
  · next power =>
    obtain ⟨_,w,selected,step⟩ := zstd_huffman_last_guard.choose zstd_huffman_last_width
      verifier_image go input kept count stored left
    exact zstd_huffman_last_store.finish verifier_image step input selected power
  next invalid =>
    refine ⟨k+6,u,_,kept,LastWeight.logged.stable t a ws,?_⟩
    rw [if_neg (fun ok => invalid ok.1)]
    exact go

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block
