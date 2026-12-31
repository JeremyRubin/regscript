import ZstdBlockHeader
import Zstd.Huffman.FseCall
import Zstd.Build.Return

/-! The reader uses the 208 bytes below compressed_block and the builder
    uses the next 112. All outputs are in the block's local frame, so the
    weight bytes lie beyond both the table and the cursor. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block

open Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 200000

def weightInput (t : Registers) (a : RAM) : ByteArray :=
  ⟨Array.ofFn fun i : Fin (t 21) => a (t 22 + i.val)⟩

theorem weightInput.size (t : Registers) (a : RAM) : (weightInput t a).size = t 21 := by
  simp [weightInput,ByteArray.size]

theorem weightInput.byte (t : Registers) (a : RAM) (i : Nat) (inside : i < (weightInput t a).size) :
    Zstd.byteAt (weightInput t a) i = (a (t 22 + i)).toNat := by
  rw [Zstd.byteAt,getElem?_pos _ i inside]
  simp [weightInput,ByteArray.getElem_eq_getElem_data]

structure WeightReader (domain : Nat → Prop) (t r : Registers) (a : RAM) : Prop where
  reader : Fse.ReaderInput domain r (weightFseRAM t a)
  storage : Fse.Storage domain r (weightFseRAM t a)
  nonnull : Fse.size r (weightFseRAM t a) ≠ 0 → Fse.src r (weightFseRAM t a) ≠ 0
  len : Fse.size r (weightFseRAM t a) = (weightInput t a).size
  bytes : ∀ i, i < (weightInput t a).size →
    (weightFseRAM t a (Fse.src r (weightFseRAM t a) + i)).toNat = Zstd.byteAt (weightInput t a) i

variable {domain : Nat → Prop} {s : Cpu} {w t r : Registers} {a : RAM} {fuel : Nat}

private theorem readerFits (h : Input domain w) (fixed : Fixed w r)
    (hit : Link.AtPC text domain s fuel ZstdPC.readFse r a) : ∀ i, r i < 2^64 := by
  obtain ⟨_,_,ready,_⟩ := hit
  intro i
  by_cases physical : 0 < i ∧ i < 32
  · obtain ⟨v,val,_⟩ := ready.gprs ⟨i-1,by omega⟩
    change v.toNat = r (i-1+1) at val
    rw [Nat.sub_add_cancel physical.1] at val
    rw [← val]
    exact v.isLt
  rw [fixed.kept i (by simp [volatile]; omega) (by omega) (by simp [slots]; omega)]
  exact h.fits i

theorem zstdWeightReader (hit : Link.AtPC text domain s fuel (ZstdPC.block+86) t a)
    (h : Input domain w) (fixed : Fixed w t)
    (room : 320 ≤ sp w) (stack : Mapped domain 320 (sp w-320))
    (above : w 2 ≤ w 11) (start : w 11 ≤ t 22) (stop : t 22+t 21 ≤ w 11+w 12) :
    ∃ r, WeightFseCall t r a ∧ WeightReader domain t r a ∧
      Link.AtPC text domain s (fuel+12) ZstdPC.readFse r (weightFseRAM t a) := by
  have := h.top
  have := h.fits 2
  have := h.range
  have := fixed.stack
  obtain ⟨r,call,entry⟩ := zstdWeightFseCall hit (by omega)
  have base := call.stack.trans fixed.stack
  have out := call.log
  have src : Fse.src r (weightFseRAM t a) = t 22 := call.src
  have len : Fse.size r (weightFseRAM t a) = t 21 := call.len
  have input := call.input
  have table := call.table
  have cap : 4 * 2^(r 13) = 256 := by rw [call.max]
  refine ⟨r,call,⟨?_,?_,by omega,len.trans (weightInput.size t a).symm,?_⟩,entry⟩
  · refine ⟨⟨readerFits h (call.fixed fixed) entry,by omega,?_,?_,by omega,by omega⟩,
      by rw [call.max]; decide,by rw [call.size]; decide,by omega,by omega,?_,by omega⟩
    · unfold Fse.sp
      exact fun i lo hi => stack i (by omega) (by omega)
    · exact fun i lo hi => h.mapped i (by omega) (by omega)
    exact fun i lo hi => h.source i (by omega) (by omega)
  · refine ⟨⟨by omega,?_,by omega,?_,by omega,by omega,by omega⟩,
      ?_,by omega,by omega,by omega,by omega,by omega,by omega⟩
    · exact fun i lo hi => stack i (by omega) (by omega)
    · exact fun i lo hi => h.mapped i (by omega) (by omega)
    exact fun i lo hi => h.mapped i (by omega) (by omega)
  intro i inside
  rw [src,weightInput.byte t a i inside,weightFseRAM.outside _ (by omega) (by omega)]

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block
