import Zstd.Paged.Area

/-! A final literal call consumes the entire remaining descriptor
    and checks the last bits of every pending Huffman stream. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged.Drain

open Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 500000

open Zstd.LiteralSource

variable {domain : Nat → Prop} {sp frame work lo hi n tag src : Nat}
  {m a : RAM} {data buf : ByteArray} {p rest : Pending}
variable {o : Output} {s : Cpu} {w t v : Registers} {k pc pos len dist : Nat}
  {initial z : RAM} {old made : Zstd.Bytes}

def Effect (domain : Nat → Prop) (o : Output) (w : Registers) (m initial : RAM)
    (p : Pending) (old : Zstd.Bytes) (pc : Nat) (back : Cpu) (pages : List Delivery) :=
  ∃ k t a, Preserved w t ∧ Link.AtPC text domain back k pc t a ∧ Literal.Outside w o m a ∧
    match p.drain with
    | none => t 10 = 0
    | some b =>
      let made := old ++ b.data
      t 10 = 1 ∧ made.size = old.size+p.count ∧
      o.History a initial (Zstd.memory made) made.size ∧
      o.stream (Zstd.memory old) old.size ++ pages = o.stream (Zstd.memory made) made.size

def Runs :=
  ∀ {domain o} {w : Registers} {m initial work lo hi sp p old s k pc},
    Area domain o sp (w 10) work lo hi →
    Pending.Stored domain sp (w 10) work lo hi m p →
    o.History m initial (Zstd.memory old) old.size →
    old.size+p.count ≤ o.size →
    (∀ i, w i < 2^64) → w 2 = sp → w 1 = address pc → w 11 = o.ptr →
    w 12 = sp+96 → w 13 = p.count → Link.AtPC text domain s k ZstdPC.emit w m →
    ThroughPages domain o.visit o.arg (Effect domain o w m initial p old pc) s

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Drain
