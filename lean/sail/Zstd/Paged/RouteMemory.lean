import Zstd.Paged.RouteEffect

/-! Neither match path changes the unconsumed descriptor, frame
    header, Huffman codes or compressed bytes. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged.Route

open Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 500000

open Zstd.LiteralSource

variable {domain : Nat → Prop} {sp frame work lo hi n tag src : Nat}
  {m a : RAM} {data buf : ByteArray} {p rest : Pending}
variable {o : Output} {s : Cpu} {w t v : Registers} {k pc pos len dist : Nat}
  {initial z : RAM} {old made : Zstd.Bytes}
variable {step : ZstdBounds.Sequence}

def MatchChanges (sp : Nat) (o : Output) (m a : RAM) :=
  ∀ i, (i < sp-112 ∨ sp ≤ i) → (i < sp+32 ∨ sp+40 ≤ i) →
    (i < o.ptr+8 ∨ o.ptr+12 ≤ i) → (i < o.ptr+24 ∨ o.ptr+160 ≤ i) →
    (i < o.base ∨ o.base+131072 ≤ i) →
    (o.last ≠ 0 → i < o.last ∨ o.last+o.lastBytes ≤ i) → a i = m i

theorem MatchChanges.pending (same : MatchChanges sp o m a)
    (area : Area domain o sp frame work lo hi)
    (q : p.Stored domain sp frame work lo hi m) :
    p.Stored domain sp frame work lo hi a := by
  have := area.state
  have := area.record
  have := area.buffer
  have := area.workspace
  have := area.input
  have := area.srcBuffer
  have := area.workBuffer
  apply q.same
  · intro i l b
    exact same i (by omega) (by omega) (by omega) (by omega) (by omega)
      (fun enabled => by have := area.last enabled; omega)
  · intro i l b
    exact same i (by omega) (by omega) (by omega) (by omega) (by omega)
      (fun enabled => by have := area.last enabled; omega)
  · intro i l b
    exact same i (by omega) (by omega) (by omega) (by omega) (by omega)
      (fun enabled => by have := area.workLast enabled; omega)
  intro i l b
  exact same i (by omega) (by omega) (by omega) (by omega) (by omega)
    (fun enabled => by have := area.srcLast enabled; omega)

theorem Changes.after (first : Changes sp o m a) (next : MatchChanges sp o a z) :
    Changes sp o m z := by
  intro i nested low spill desc pos owner buf last
  exact (next i nested (by omega) pos owner buf last).trans
    (first i nested low spill desc pos owner buf last)

theorem priorBytes (old : Zstd.Bytes) (data : ByteArray) :
    ∀ i, i < old.size → Zstd.memory old i = Zstd.memory (old ++ data.data) i := by
  intro i lt
  rw [Zstd.memory,Zstd.memory,Array.getElem?_append_left lt]

theorem priorStream (o : Output) (old : Zstd.Bytes) (data : ByteArray) :
    o.stream (Zstd.memory old) old.size =
      o.stream (Zstd.memory (old ++ data.data)) old.size :=
  o.stream_congr (priorBytes old data)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Route
