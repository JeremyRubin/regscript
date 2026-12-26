import Zstd.Paged.DecodeWireHeader

/-! Byte correspondence of the raw and repeated-byte payloads, including
    the unchanged entropy cursor and the exact wire output append. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged.Decode

open Verifier
open WordEncoding (Byte)

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {domain : Nat → Prop} {s : Cpu} {m a z : RAM} {mode : Mode}
  {v w t u : Registers} {fuel pc : Nat} {body : List Byte}
variable {o : Output} {start count x : Nat} {input : ByteArray} {aux : Carry}
  {seed b : RAM} {c : Zstd.Cursor} {out made : Zstd.Bytes} {block : Zstd.Decoded}

structure PlainBlock (input : ByteArray) (c : Zstd.Cursor) (x : Nat)
    (b : Zstd.Decoded) : Prop where
  next : b.next = { c with offset := c.offset+3+payload x }
  steps : b.steps = []
  length : b.literals.size = size x
  bytes : ∀ i, i < size x → (b.literals[i]?.getD 0).toNat =
    Zstd.byteAt input (c.offset+3 + Literal.sourceStep (kind x) i)

theorem Valid.endPtr (ok : Valid x (input.size-c.offset) count) :
    c.offset+3+payload x ≤ input.size := by
  have := ok.2.1
  have := ok.bytes
  omega

theorem Valid.length (ok : Valid x (input.size-c.offset) count) :
    (chunkBytes input c x).size = payload x := by
  have := ok.endPtr
  rw [chunkBytes,ByteArray.size_extract]
  omega

theorem Valid.byte (ok : Valid x (input.size-c.offset) count)
    (i : Nat) (hi : i < payload x) :
    Zstd.byteAt (chunkBytes input c x) i = Zstd.byteAt input (c.offset+3 + i) := by
  have := ok.endPtr
  rw [Zstd.byteAt,Zstd.byteAt,getElem?_pos (chunkBytes input c x) i (by rw [ok.length]; omega),
    getElem?_pos input _ (by omega)]
  exact congrArg (fun b : UInt8 => b.toNat) (ByteArray.getElem_extract ..)

private theorem plainRead (act : Active o start input aux seed z c out)
    (eq : x = readLE z 3 (start+c.offset))
    (ok : Accepted x (input.size-c.offset) count (limit o.size out.size)) (plain : kind x ≠ 2) :
    ∃ b, Zstd.readBlock Zstd.wire true input c (limit o.size out.size) = some b ∧
      PlainBlock input c x b := by
  rw [act.parse eq ok.1]
  simp only [if_neg plain,guard,if_pos (ok.2 plain),bind,pure,Option.bind]
  have len := ok.1.length
  by_cases rle : kind x = 1
  · have bytes : payload x = 1 := if_pos rle
    have first : 0 < (chunkBytes input c x).size := by omega
    rw [if_pos rle,getElem?_pos (chunkBytes input c x) 0 first]
    refine ⟨_,rfl,rfl,rfl,Array.size_replicate,?_⟩
    intro i hi
    have one := ok.1.byte 0 (by omega)
    simp [Zstd.byteAt,getElem?_pos (chunkBytes input c x) 0 first] at one
    simp [rle,Literal.sourceStep,Zstd.byteAt,hi,one]
  have raw : kind x = 0 := by
    have := ok.1.2.2.1
    have : kind x < 4 := Nat.mod_lt _ (by decide)
    omega
  have bytes : payload x = size x := if_neg rle
  rw [if_neg rle]
  refine ⟨_,rfl,rfl,rfl,len.trans bytes,?_⟩
  intro i hi
  rw [show Literal.sourceStep (kind x) i = i from if_pos raw]
  exact ok.1.byte i (by omega)

theorem plainOne (act : Active o start input aux seed z c out)
    (eq : x = readLE z 3 (start+c.offset))
    (ok : Accepted x (input.size-c.offset) count (limit o.size out.size)) (plain : kind x ≠ 2) :
    ∃ b, one o input c out = some (b,out ++ b.literals) ∧ PlainBlock input c x b := by
  obtain ⟨b,parsed,lit⟩ := plainRead act eq ok plain
  have complete : (ZstdBounds.block 16384 out.size (limit o.size out.size) b.trace).complete := by
    have := ok.2 plain
    have := ok.1.2.2.2.1
    simp [ZstdBounds.block,Zstd.Decoded.trace,lit.steps,lit.length,ZstdBounds.sequences,
      show ¬ size x > limit o.size out.size by omega,show size x ≠ 0 by omega]
  refine ⟨b,?_,lit⟩
  simp [one,parsed,complete,lit.steps,Zstd.render,guard]

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Decode
