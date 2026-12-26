import Zstd.Paged.HeaderChunk
import Zstd.Paged.LoopState
import Zstd.Paged.Tables

/-! The two parsing stages may replace the Huffman and FSE tables, but
    do not change the previous offsets, caller memory or output history. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged.Header

open Verifier Block
open Coded (bytes)

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 90000

variable {domain : Nat → Prop} {s : Cpu} {u t v j : Registers} {m a z : RAM}
  {fuel work pc base n : Nat} {prior tree : Option Zstd.Huffman}


variable {o : Output} {seed b e : RAM} {tail : ByteArray} {p : Pending} {out : Zstd.Bytes}
  {recent : Zstd.Recent} {seq : Zstd.SeqState} {stream : Zstd.SeqStream}


def Prefix (u : Registers) (work : Nat) (m z : RAM) :=
  ∀ i, (i < Block.sp u-320 ∨ u 2 ≤ i) →
    (i < u 10+8 ∨ u 10+24 ≤ i) → i ≠ u 10+36 →
    (i < work ∨ work+9216 ≤ i) → z i = m i

theorem fromHeader (ctx : Compressed domain u m work) (same : Coded.Outside u work m a)
    (kept : Sequences.Retained u work a z) : Prefix u work m z := by
  intro i stack frame flag rows
  have := ctx.input.top
  rw [kept i (by omega) (by omega) (by omega) (by omega) (by omega) flag (by omega)]
  exact same i stack (by omega) (by omega)

theorem Prefix.offsets (same : Prefix u work m z) (ctx : Compressed domain u m work)
    (r : RecentAt domain m (u 10) recent.first recent.second recent.third) :
    RecentAt domain z (u 10) recent.first recent.second recent.third := by
  have := ctx.frame
  have := ctx.above
  refine { r with
    one := (read_same _ _ ?_).trans r.one
    two := (read_same _ _ ?_).trans r.two
    three := (read_same _ _ ?_).trans r.three } <;>
    exact fun i l b => same i (by omega) (by omega) (by omega) (by omega)

theorem Prefix.history (same : Prefix u work m z) (ctx : Compressed domain u m work)
    (area : Area domain o (Block.sp u) (u 10) work (u 11) (u 11+u 12))
    (tape : o.start+o.tape.size ≤ work ∨ work+9216 ≤ o.start)
    (h : o.History m seed (Zstd.memory out) out.size) :
    o.History z seed (Zstd.memory out) out.size := by
  have := ctx.frame
  have := area.record
  have := area.tape
  have := area.buffer
  have := area.workspace
  have := area.workBuffer
  apply h.same <;> exact fun i l b => same i (by omega) (by omega) (by omega) (by omega)

theorem Prefix.rom {addr : Nat} {data : List Nat} (same : Prefix u work m z) (ctx : Compressed domain u m work)
    (below : addr+data.length ≤ Block.sp u-320)
    (rom : Link.Rodata domain addr data m) :
    Link.Rodata domain addr data z := by
  have := ctx.frame
  have := ctx.input.top
  have := ctx.above
  exact ⟨rom.mapped,fun i hi => (same _ (by omega) (by omega) (by omega) (by omega)).trans
    (rom.bytes i hi)⟩

private theorem keepSpills (ctx : Compressed domain u m work) (keep : Sequences.Retained u work a z)
    (same : ∀ i, Block.sp u+744 ≤ i → i < u 2 → a i = b i) :
    ∀ i, Block.sp u+744 ≤ i → i < u 2 → z i = b i := by
  have := ctx.frame
  have := ctx.above
  intro i lo hi
  rw [keep i (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
  exact same i lo hi

theorem Success.spills (h : Success domain u m work prior t a base tail p tree)
    (ctx : Compressed domain u m work) (keep : Sequences.Retained u work a z) :
    Loop.Spills u m z := keepSpills (b := Block.saved u m) ctx keep h.saved

theorem Success.pending (h : Success domain u m work prior t a base tail p tree)
    (ctx : Compressed domain u m work) (keep : Sequences.Retained u work a z) :
    p.Stored domain (Block.sp u) (u 10) work (u 11) (u 11+u 12) z := by
  have := ctx.input.top
  have := ctx.frame
  have := ctx.above
  have := ctx.data
  have := ctx.separate
  apply h.stored.same <;>
    exact fun i l b => keep i (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Header
