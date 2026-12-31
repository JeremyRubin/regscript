import Zstd.Paged.DecodeWirePacket

/-! The exact result of running a decoded P2 prefix through both
    epilogues. Visitor snapshots and the planner's last-use array are
    projections of the same reconstructed bytes and sequence trace. -/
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

def seedBytes (v : Registers) (m : RAM) : RAM := fun i => m (v 13 + i)

theorem Packet.active (pkt : Packet body (v 14) p) (ctx : Context domain mode v w)
    (call : Call domain mode v m w a) (source : Input domain mode v m body)
    (buf : Buffer domain mode v) (ok : Parsed v w a body) (nz : v 11 ≠ 0)
    (init : aux (startRAM v w a body) none Zstd.initialSeq) :
    Active (output mode v w p) (dataPtr v p) (pack p.payload) aux
      (seedBytes v m) (startRAM v w a body) {} #[] := by
  have := ctx.bounds
  have := buf.above
  refine ⟨Nat.zero_le _,Nat.zero_le _,
    ⟨output.stored ctx call source ok pkt nz,output.atZero ctx call ok p,
      fun i hi => False.elim (Nat.not_lt_zero i hi),?_⟩,?_,init⟩
  · intro i hi
    change startRAM v w a body (v 13 + i) = m (v 13 + i)
    rw [startRAM.keep ctx ok (by omega) (by omega)]
    exact call.outside _ (.inr (by omega)) (fun plan => by have := buf.last plan; omega)
  intro i hi
  have lt : i < p.payload.length := by rwa [pack.size] at hi
  rw [pkt.payloadBytes ctx call source ok nz i _ (List.getElem?_eq_getElem lt),
    Zstd.byteAt,getElem?_pos (pack p.payload) i hi]
  simp [pack,ByteArray.getElem_eq_getElem_data]

theorem Marked.lastUse {trace : List ZstdBounds.Block}
    (marked : Marked (output mode v w p) (startRAM v w a body) b 0 trace)
    (ctx : Context domain mode v w) (call : Call domain mode v m w a)
    (ok : Parsed v w a body) (plan : mode = .plan) (i : Nat) (live : i*2048 < v 14) :
    readLE b 2 (v 15+2 * i) = Zstd.Native.lastUse trace i := by
  have cap := call.valid.2 plan
  have effect := marked (by simp [output,plan,cap]) i live
  simp only [output,if_pos plan] at effect
  rw [output.lastUse ctx call ok plan i (by unfold pages; omega)] at effect
  exact effect

def WireReturn (domain : Nat → Prop) (mode : Mode) (v : Registers) (m : RAM)
    (pc : Nat) (o : Output) (result : Option Zstd.Result) (s : Cpu) (ds : List Delivery) :=
  match result with
  | none => ∃ b, Returned text domain v pc 0 b s
  | some r => ∃ b, Returned text domain v pc 1 b s ∧ r.output.size = v 14 ∧
    o.History b (seedBytes v m) (Zstd.memory r.output) r.output.size ∧
    ds = o.stream (Zstd.memory r.output) r.output.size ∧
    (mode = Mode.plan → ∀ i, i*2048 < v 14 →
      readLE b 2 (v 15+2 * i) = Zstd.Native.lastUse r.trace i)

theorem wirePacket (link : v 1 = address pc) (ctx : Context domain mode v w)
    (call : Call domain mode v m w a) (source : Input domain mode v m body)
    (buf : Buffer domain mode v) (ok : Parsed v w a body) (nz : v 11 ≠ 0)
    (pkt : Packet body (v 14) p)
    (space : Space domain v w (output mode v w p) (dataPtr v p) (pack p.payload))
    (init : aux (startRAM v w a body) none Zstd.initialSeq)
    (stable : Stable w (output mode v w p) aux)
    (exec : RunsCompressed domain v w (output mode v w p) (dataPtr v p) (pack p.payload)
      aux (seedBytes v m) a)
    (loop : Loop w t (dataPtr v p) p.payload.length (blocks (v 14)))
    (hit : Link.AtPC text domain s fuel (ZstdPC.decode+64) t (startRAM v w a body)) :
    let o := output mode v w p
    ThroughPages domain o.visit o.arg
      (WireReturn domain mode v m pc o (Zstd.payload Zstd.wire p)) s := by
  intro o
  have act := pkt.active ctx call source buf ok nz init (aux := aux)
  rw [← pack.size] at loop
  have proof := wireLoop ctx space stable exec (startRAM.frame ctx ok) act loop
    (blocks.bound ctx.cap).2 hit (aux := aux)
  rw [pkt.run ctx.cap] at proof
  apply proof.map
  intro back ds res
  cases r : Zstd.payload Zstd.wire p <;> rw [r] at res
  · exact Back.finish res ctx call link
  obtain ⟨b,ret,len,hist,stream,marked⟩ := res
  obtain ⟨k,u,hold,status,slots,ready⟩ := ret
  refine ⟨b,?_,len,hist,?_,marked.lastUse ctx call ok⟩
  · rw [← status]
    exact call.finish ctx.outer link ready hold slots
  have empty : (output mode v w p).stream (Zstd.memory #[]) (Array.size (#[] : Zstd.Bytes)) = [] := by
    have pos : 0 ≠ (output mode v w p).size := Nat.ne_of_lt (Nat.lt_trans (by decide) ctx.cap.1)
    simp [Output.stream,Output.finished,pos]
  rw [empty,List.nil_append] at stream
  exact stream

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Decode
