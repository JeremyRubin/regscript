import Zstd.Paged.HeaderState
import Zstd.Paged.Wire
import Zstd.Paged.DecodeWireBytes

/-! The literal parser's RAM view is the compressed chunk selected by
    the outer block cursor. The original header and later blocks are
    excluded at both ends. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged.Header

open Verifier Block
open Coded (bytes)

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {domain : Nat → Prop} {s : Cpu} {u t v j : Registers} {m a z : RAM}
  {fuel work pc base n : Nat} {prior tree : Option Zstd.Huffman}



variable {o : Output} {start count x bound : Nat} {input : ByteArray} {aux : Decode.Carry}
  {seed : RAM} {c : Zstd.Cursor} {out : Zstd.Bytes} {w : Registers}

theorem chunkBytes (act : Decode.Active o start input aux seed m c out)
    (ok : Decode.Valid x (input.size-c.offset) count) (coded : Decode.kind x = 2)
    (call : Decode.Nested w u (start+c.offset) (input.size-c.offset) count x bound) :
    bytes m (u 11) (u 12) = Decode.chunkBytes input c x := by
  obtain ⟨ptr,len,_,_⟩ := call.block coded
  have size : Decode.payload x = u 12 := by rw [Decode.payload,if_neg (by omega),len]
  have total : (bytes m (u 11) (u 12)).size = (Decode.chunkBytes input c x).size := by
    rw [bytes.size,ok.length,size]
  apply ByteArray.ext
  apply Array.ext
  · exact total
  intro i lt hi
  rw [← ByteArray.getElem_eq_getElem_data,← ByteArray.getElem_eq_getElem_data]
  have enough : i < Decode.payload x := by
    change i < (Decode.chunkBytes input c x).size at hi
    rw [ok.length] at hi
    exact hi
  have := ok.endPtr
  have head := ok.byte i enough
  rw [Zstd.byteAt,getElem?_pos _ _ (by rw [ok.length]; exact enough)] at head
  apply UInt8.toNat_inj.mp
  rw [readByte,ptr,Nat.add_assoc,Nat.add_assoc,act.bytes _ (by omega)]
  rw [Nat.add_assoc] at head
  exact head.symm

theorem chunk (act : Decode.Active o start input aux seed m c out)
    (ok : Decode.Valid x (input.size-c.offset) count) (coded : Decode.kind x = 2)
    (call : Decode.Nested w u (start+c.offset) (input.size-c.offset) count x bound) :
    wire u m c.tree = Zstd.wireReadLiterals Zstd.bitRead (Decode.chunkBytes input c x)
      bound c.tree := by
  rw [wire,chunkBytes act ok coded call,(call.block coded).2.2.2]
end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Header
