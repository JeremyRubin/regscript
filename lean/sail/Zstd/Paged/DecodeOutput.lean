import Zstd.Paged.DecodeInit
import Zstd.Paged.MatchOutput

/-! Recover the paged output invariant from the public arguments, the
    initialized descriptor, and the in-place prefix parse. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged.Decode

open Verifier
open WordEncoding (Byte)

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def output (mode : Mode) (v w : Registers) (p : Zstd.Prefix) : Output where
  ptr := w 13
  base := v 13
  start := v 11+5
  size := v 14
  last := if mode = .plan then v 15 else 0
  visit := if mode = .visit then v 15 else 0
  arg := if mode = .visit then v 16 else 0
  tape := ⟨(p.tape.map UInt8.ofBitVec).toArray⟩

structure Buffer (domain : Nat → Prop) (mode : Mode) (v : Registers) : Prop where
  top : v 13+131072 ≤ 2^64
  above : v 2 ≤ v 13
  mapped : Mapped domain 131072 (v 13)
  input : v 13+131072 ≤ v 11 ∨ v 11+v 12 ≤ v 13
  last : mode = .plan → v 13+131072 ≤ v 15 ∨ v 15+2*pages (v 14) ≤ v 13

variable {domain : Nat → Prop} {s : Cpu} {m a z : RAM} {mode : Mode}
  {v w t u : Registers} {fuel pc : Nat} {body : List Byte}
variable {p : Zstd.Prefix}

theorem output.tapeLength (mode : Mode) (v w : Registers) (p : Zstd.Prefix) :
    (output mode v w p).tape.size = p.tape.length := by
  simp [output,ByteArray.size]

theorem Packet.room (pkt : Packet body (v 14) p) (cap : Capacity (v 14))
    (i : Nat) (inRange : i*2048 < v 14) :
    RVSlot.offset i + RVSlot.width i ≤ p.tape.length := by
  rw [pkt.tape,RVPrefix.big_bits cap.1,RVSlot.offset_eq,RVSlot.width,RVSlot.shift_eq]
  split
  · omega
  have next : (i-64)*6+6 ≤ 6*((v 14+2047)/2048-64) := by omega
  have rem : (i-64)*6%8 = i*6%8 := by
    rw [show i*6 = (i-64)*6+8*48 by omega,Nat.add_mul_mod_self_left]
  have := Nat.mod_add_div ((i-64)*6) 8
  rw [← rem]
  split <;> omega

theorem output.layout (ctx : Context domain mode v w) (call : Call domain mode v m w a)
    (source : Input domain mode v m body) (buffer : Buffer domain mode v)
    (pkt : Packet body (v 14) p) (nz : v 11 ≠ 0) : (output mode v w p).Layout domain := by
  have := ctx.bounds
  have := source.endPtr
  have := source.len
  have := source.above nz
  have := pkt.length
  have := buffer.above
  have := buffer.input
  have table : (output mode v w p).last ≠ 0 →
      mode = .plan ∧ (output mode v w p).last = v 15 ∧ Table domain v := by
    cases mode
    · simp [output]
    exact fun _ => ⟨rfl,rfl,call.table rfl⟩
  refine ⟨ctx.cap.2, ?_, buffer.top, ?_, ?_, ctx.output, buffer.mapped,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change w 13+184 ≤ _; omega
  · rw [output.tapeLength]; change v 11+5+p.tape.length ≤ _; omega
  · intro live
    obtain ⟨_,eq,valid⟩ := table live
    rw [eq]
    exact Nat.le_of_lt valid.room
  · rw [output.tapeLength]
    change Mapped domain _ (v 11+5)
    exact fun i lo hi => source.mapped nz i (by omega) (by omega)
  · intro live
    obtain ⟨_,eq,valid⟩ := table live
    rw [eq]
    exact valid.mapped
  · rw [output.tapeLength]
    exact pkt.room ctx.cap
  · exact .inl (Nat.le_trans ctx.bounds.2.1 buffer.above)
  · exact .inl (show w 13+184 ≤ v 11+5 by omega)
  · intro live
    obtain ⟨_,eq,valid⟩ := table live
    rw [eq]
    exact .inl (Nat.le_trans ctx.bounds.2.1 valid.above)
  · rw [output.tapeLength]
    change v 13+131072 ≤ v 11+5 ∨ v 11+5+p.tape.length ≤ v 13
    omega
  · intro live
    obtain ⟨plan,eq,_⟩ := table live
    rw [eq]
    exact buffer.last plan
  intro live
  obtain ⟨plan,eq,_⟩ := table live
  rw [eq,output.tapeLength]
  have := source.apart nz plan
  change v 11+5+p.tape.length ≤ v 15 ∨ v 15+2*pages (v 14) ≤ v 11+5
  omega

theorem output.stored (ctx : Context domain mode v w) (call : Call domain mode v m w a)
    (source : Input domain mode v m body) (ok : Parsed v w a body)
    (pkt : Packet body (v 14) p) (nz : v 11 ≠ 0) :
    (output mode v w p).Stored (startRAM v w a body) := by
  have := ctx.bounds
  have := ctx.top
  have bytes := pkt.bytes call source nz (z := startRAM v w a body)
    (fun i lo => startRAM.keep ctx ok (by omega) (by omega))
  have keep (n addr : Nat) (below : w 2 ≤ addr) (far : addr+n ≤ w 13+16 ∨ w 13+24 ≤ addr) :
      readLE (startRAM v w a body) n addr = readLE a n addr :=
    read_same _ _ (fun i lo hi => startRAM.keep ctx ok (by omega) (by omega))
  refine ⟨(keep 8 (w 13) (by omega) (by omega)).trans call.fields.base,
    (startRAM.position ctx ok call).size, ?_,
    (keep 8 (w 13+160) (by omega) (by omega)).trans call.fields.visit,
    (keep 8 (w 13+168) (by omega) (by omega)).trans call.fields.arg,
    (keep 8 (w 13+176) (by omega) (by omega)).trans call.fields.last, ?_⟩
  · change readLE (startRAM v w a body) 8 (w 13+16) = v 11+5
    exact (read_same _ _ (fun i lo hi => initial.keep (.inr (by omega)))).trans
      (pkt.cursor ctx source nz a).1
  intro i small
  have lt : i < p.tape.length := by rwa [output.tapeLength] at small
  have mem : (p.tape ++ p.payload)[i]? = some p.tape[i] := by
    rw [List.getElem?_append_left lt, List.getElem?_eq_getElem lt]
  rw [Zstd.byteAt,getElem?_pos (output mode v w p).tape i small]
  change (startRAM v w a body (v 11+5 + i)).toNat = _
  rw [bytes i _ mem]
  simp [output,ByteArray.getElem_eq_getElem_data]

theorem output.atZero (ctx : Context domain mode v w) (call : Call domain mode v m w a)
    (ok : Parsed v w a body) (p : Zstd.Prefix) :
    (output mode v w p).At (startRAM v w a body) 0 :=
  ⟨(startRAM.position ctx ok call).position,by simp,by simp⟩

theorem output.lastUse (ctx : Context domain mode v w) (call : Call domain mode v m w a)
    (ok : Parsed v w a body) (plan : mode = .plan) (i : Nat) (live : i < pages (v 14)) :
    readLE (startRAM v w a body) 2 (v 15+2 * i) = i := by
  have := ctx.bounds
  have := (call.table plan).above
  exact (read_same _ _ (fun i lo hi => startRAM.keep ctx ok (by omega) (by omega))).trans
    (call.indices plan i live)

theorem Packet.payloadBytes (pkt : Packet body (v 14) p) (ctx : Context domain mode v w)
    (call : Call domain mode v m w a) (source : Input domain mode v m body)
    (ok : Parsed v w a body) (nz : v 11 ≠ 0) (i : Nat) (b : Byte)
    (mem : p.payload[i]? = some b) :
    (startRAM v w a body (dataPtr v p + i)).toNat = b.toNat := by
  have := ctx.bounds
  rw [dataPtr, Nat.add_assoc]
  apply pkt.bytes call source nz (fun i lo => startRAM.keep ctx ok (by omega) (by omega))
  rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,mem]

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Decode
