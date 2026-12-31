import RegScript.Nano.Walk.Bank
import RegScript.Nano.Walk.Equal
import RegScript.SLHFields

namespace RegScript.NanoBase.WalkBank
open OperandFrame CandidateProbe

/-- A register age selector reads its eight bytes in little-endian order.
Every bit of the physical 64-bit index belongs to the selected row. -/
theorem wordPins_value (r : Layout Width m) (f : Frame m) (len : (valueOf r f).length=8) :
    number f (wordPins r)=VM.unsigned (valueOf r f).reverse := by
  let value := number f (wordPins r)
  have bytes : valueOf r f=(VM.bigEndian value 8).reverse := by
    apply List.ext_getElem
    · simp [VM.bigEndian,len]
    · intro j within _
      have small : j<8 := len ▸ within
      apply UInt8.toBitVec_inj.mp
      apply BitVec.eq_of_getLsbD_eq
      intro k bit
      rw [WalkEqual.row_byte r f j within ⟨k,bit⟩ (by omega)]
      have digit : (VM.bigEndian value 8).reverse[j]'(by simp [VM.bigEndian];omega) = UInt8.ofNat (value >>> (8*j)) := by
        simp [VM.bigEndian,List.map_reverse]
      rw [digit]
      change _=(BitVec.ofNat 8 (value >>> (8*j))).getLsbD k
      rw [BitVec.getLsbD_ofNat,Nat.testBit_shiftRight]
      simp only [bit,decide_true,Bool.true_and]
      let ix : Fin 64 := ⟨8*j+k,by omega⟩
      have read : value.testBit ix.val=f (wordPins r ix) := bits_at (fun i => f (wordPins r i)) ix
      rw [show value.testBit (8*j+k)=f (wordPins r ix) from read]
      apply congrArg f;apply congrArg r.pin;apply Fin.ext
      change 11+8*j+k=11+(8*j+k)
      omega
  rw [bytes,List.reverse_reverse,VM.unsigned_bigEndian]
  exact (bits fun i => f (wordPins r i)).isLt

end RegScript.NanoBase.WalkBank
