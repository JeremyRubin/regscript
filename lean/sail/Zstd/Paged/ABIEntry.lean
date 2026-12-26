import Zstd.Paged.ABIInitial

/-! The entry guards run before reading a payload. In particular a
    rejected capacity does not require any external buffers, and a
    null pointer does not need a backed input argument. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged

open Verifier Decode
open WordEncoding (Byte)

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

structure Memory (domain : Nat → Prop) (mode : Mode) (v : Registers) (m : RAM)
    (body : List Byte) : Prop where
  entry : Entry domain mode v
  table : mode = .plan → mode.Admit v → Table domain v
  room : mode.Admit v → 256 ≤ mode.stack v
  stack : mode.Admit v → Mapped domain 256 (mode.stack v-256)
  source : mode.Admit v → v 10 ≠ 0 → v 11 ≠ 0 → v 13 ≠ 0 → Input domain mode v m body
  storage : Admitted mode v body → Storage domain mode v m

variable {domain : Nat → Prop} {s : Cpu} {m a z : RAM} {mode : Mode}
  {v w t u : Registers} {fuel pc : Nat} {body : List Byte}
variable {p : Zstd.Prefix} {frame work : Nat} {o : Output}
  {prior : Zstd.SeqState} {tree : Option Zstd.Huffman}


open Classical in
def response (mode : Mode) (v : Registers) (body : List Byte) : Option Zstd.Result :=
  if Admitted mode v body then (Zstd.Native.readPrefix body).bind (Zstd.payload Zstd.wire)
  else none

def Ended (domain : Nat → Prop) (mode : Mode) (v : Registers) (m : RAM) (pc : Nat)
    (body : List Byte) (result : Option Zstd.Result) (s : Cpu) (ds : List Delivery) :=
  match result with
  | none => ∃ z, Returned text domain v pc 0 z s
  | some r => ∃ w p, Zstd.Native.readPrefix body = some p ∧
    WireReturn domain mode v m pc (output mode v w p) (some r) s ds

theorem Memory.execute (h : Memory domain mode v m body) (exec : Executes domain mode v m body)
    (entry : Ready s v (ptr mode.start)) (ram : Covers s m domain) (link : v 1 = address pc) :
    ThroughPages domain (if mode = .visit then v 15 else 0) (if mode = .visit then v 16 else 0)
      (Ended domain mode v m pc body (response mode v body)) s := by
  apply ThroughPages.memory
    (Decode.fromEntry entry ram link h.entry h.table h.room h.stack h.source).memory
  rintro back (⟨bad,ret⟩ | ⟨w,a,p,k,t,ctx,call,ok,nz,pkt,loop,hit⟩)
  · rw [response,if_neg bad]
    exact .done ret
  have good : Admitted mode v body := ⟨call.valid,ok.work,ok.output,ok.result⟩
  have store := h.storage good
  have source := h.source call.valid ok.work nz ok.output
  have space := store.space ctx call source nz pkt
  have run := wirePacket link ctx call source store.buffer ok nz pkt space
    (store.initial ctx call source nz) (store.stable ctx p)
    (exec ctx call source ok nz pkt store space) loop hit (aux := Entropy domain (base w+96) (v 10))
  rw [response,if_pos good,pkt.accepted,Option.bind_some]
  apply run.map
  intro final ds result
  cases eq : Zstd.payload Zstd.wire p <;> rw [eq] at result
  · exact result
  exact ⟨w,p,pkt.accepted,result⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged
