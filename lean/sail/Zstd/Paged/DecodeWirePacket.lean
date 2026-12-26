import Zstd.Paged.DecodeWireLoop

/-! The payload uses exactly the packet's six-bit slot tape.
    The machine performs a byte read or a two-byte read depending
    on whether that field crosses a byte boundary. -/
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
variable {p : Zstd.Prefix}

def pack (xs : List Byte) : ByteArray := ⟨(xs.map UInt8.ofBitVec).toArray⟩

theorem pack.size (xs : List Byte) : (pack xs).size = xs.length := by
  simp [pack,ByteArray.size]

theorem slot (o : Output) : o.slot = Zstd.pageSlot Zstd.bitRead o.tape := by
  rw [← Zstd.wordRead_eq]
  funext i
  simp only [Output.slot,RVSlot.optimized,Zstd.pageSlot,RVSlot.offset_eq,RVSlot.shift_eq]
  by_cases direct : i < 64
  · rw [if_pos direct,if_pos direct]
  have shift : i*6%8 = (i-64)*6%8 := by
    rw [show i*6 = (i-64)*6+8*48 by omega,Nat.add_mul_mod_self_left]
  rw [if_neg direct,if_neg direct,shift,Zstd.wordRead]
  rw [show 63 = 2^6 - 1 by decide,Nat.and_two_pow_sub_one_eq_mod]
  split
  · rw [show ((i-64)*6%8+6+7)/8 = 1 by omega]
    simp [Zstd.little]
  rw [show ((i-64)*6%8+6+7)/8 = 2 by omega,Nat.or_comm,
    ← Nat.shiftLeft_add_eq_or_of_lt (i := 8)
      (show Zstd.byteAt o.tape ((i-64)*6/8) < 256 from UInt8.toNat_lt _)]
  simp [Zstd.little,Nat.shiftLeft_eq,Nat.add_comm,Nat.mul_comm]

theorem Packet.run (pkt : Packet body (v 14) p) (cap : Capacity (v 14))
    (mode : Mode) (w : Registers) :
    run (output mode v w p) (pack p.payload) {} #[] (blocks (v 14)) =
      Zstd.payload Zstd.wire p := by
  have many := cap.1
  have tape : p.tape.isEmpty = false := by
    have length := pkt.tape
    rw [RVPrefix.big_bits many] at length
    cases h : p.tape with
    | nil => rw [h,List.length_nil] at length; omega
    | cons => rfl
  rw [Decode.run,slot,Zstd.payload,tape,pkt.size,ZstdBounds.blockLimit,if_neg (by decide : ¬ false = true),if_neg (by omega),
    if_neg (by omega),Nat.add_comm 1,blocks]
  rfl

theorem Packet.space (pkt : Packet body (v 14) p) (ctx : Context domain mode v w)
    (call : Call domain mode v m w a) (source : Input domain mode v m body)
    (buf : Buffer domain mode v) (nz : v 11 ≠ 0)
    (visit : mode = .visit → v 15 ≠ 0 → ∃ pc, v 15 = address pc)
    (room : 112 ≤ base w) (stack : Mapped domain 112 (base w-112)) :
    Space domain v w (output mode v w p) (dataPtr v p) (pack p.payload) := by
  have := source.above nz
  have := source.len
  have := pkt.length
  have := buf.input
  refine ⟨output.layout ctx call source buf pkt nz,rfl,rfl,?_,?_,buf.above,?_,?_,room,stack,?_,?_,?_⟩
  · change v 11+5 ≠ 0; omega
  · change v 2 ≤ v 11+5; omega
  · cases mode
    · simp [output]
    exact fun _ => (call.table rfl).above
  · cases mode
    · exact visit rfl
    simp [output]
  · unfold dataPtr; omega
  · rw [pack.size]
    exact pkt.span source nz
  rw [pack.size,dataPtr]
  change _ ≤ v 13 ∨ v 13+131072 ≤ _
  omega

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Decode
