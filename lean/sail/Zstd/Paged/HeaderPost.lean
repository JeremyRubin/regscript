import Zstd.Paged.HeaderMemory
import Zstd.Paged.ABIState

/-! Once the block has returned, the caller still has its saves and
    input bytes. The only external writes were to the table workspace,
    output record, physical buffer, and optional planner array. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged.Header

open Verifier Block
open Coded (bytes)

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 125000

variable {domain : Nat → Prop} {s : Cpu} {u t v j : Registers} {m a z : RAM}
  {fuel work pc base n : Nat} {prior tree : Option Zstd.Huffman}


variable {o : Output} {seed b e : RAM} {tail : ByteArray} {p : Pending} {out : Zstd.Bytes}
  {recent : Zstd.Recent} {seq : Zstd.SeqState} {stream : Zstd.SeqStream}


def Untouched (u : Registers) (work : Nat) (o : Output) (m e : RAM) :=
  ∀ i, u 10+37 ≤ i → (i < work ∨ work+9216 ≤ i) →
    (i < o.ptr ∨ o.ptr+184 ≤ i) → (i < o.base ∨ o.base+131072 ≤ i) →
    (o.last ≠ 0 → i < o.last ∨ o.last+o.lastBytes ≤ i) → e i = m i

theorem Prefix.unchanged (same : Prefix u work m z) (ctx : Compressed domain u m work)
    (outside : Loop.Outside u o z e) : Untouched u work o m e := by
  intro i frame rows record buf last
  have := ctx.frame
  have := ctx.input.top
  rw [outside i (by omega) (by omega) (by omega) (by omega) buf last]
  exact same i (by omega) (by omega) (by omega) rows

theorem Untouched.frame {mode : Mode} {w : Registers} {input : ByteArray} {start : Nat}
    (same : Untouched u work o m e) (ctx : Decode.Context domain mode v w)
    (space : Decode.Space domain v w o start input) (above : v 2 ≤ work)
    (state : u 10 = Decode.base w+96) (call : Decode.Frame v w a m) :
    Decode.Frame v w a e := by
  have := ctx.bounds
  have := ctx.top
  have := space.ptr
  have := space.buffer
  apply call.keep _ _ ctx.room <;>
    exact fun i l b => same i (by omega) (by omega) (by omega) (by omega)
      (fun on => by have := space.last on; omega)

theorem Untouched.input {w : Registers} {input : ByteArray} {start : Nat}
    (same : Untouched u work o m e) (space : Decode.Space domain v w o start input)
    (record : u 10+37 ≤ o.ptr) (above : o.ptr+184 ≤ v 2)
    (src : start + input.size ≤ work ∨ work+9216 ≤ start)
    (last : o.last ≠ 0 → start + input.size ≤ o.last ∨ o.last+o.lastBytes ≤ start)
    (data : ∀ i, i < input.size → (m (start + i)).toNat = Zstd.byteAt input i) :
    ∀ i, i < input.size → (e (start + i)).toNat = Zstd.byteAt input i := by
  have := space.above
  have := space.apart
  intro i hi
  rw [same _ (by omega) (by omega) (by omega) (by omega)
    (fun on => by have := last on; omega),data _ hi]

theorem Prefix.marked {steps : List ZstdBounds.Sequence} {left pos : Nat}
    (same : Prefix u work m z) (ctx : Compressed domain u m work)
    (area : Area domain o (Block.sp u) (u 10) work (u 11) (u 11+u 12))
    (marked : Loop.Marked o z e pos left steps) : Loop.Marked o m e pos left steps := by
  intro on i hi
  have := ctx.frame
  have := area.record
  have := area.last on
  have sep := area.workLast on
  unfold Output.lastBytes at sep
  rw [marked on i hi]
  have eq : readLE z 2 (o.last+2 * i) = readLE m 2 (o.last+2 * i) :=
    read_same _ _ fun j l r => same j (by omega) (by omega) (by omega) (by omega)
  rw [eq]

theorem keptTable (ctx : Compressed domain u m work)
    (area : Area domain o (Block.sp u) (u 10) work (u 11) (u 11+u 12))
    (keep : Sequences.Retained u work a z) (outside : Loop.Outside u o z e)
    (i : Nat) (l : u 10 ≤ i ∧ i < u 10+12 ∨ work+5120 ≤ i ∧ i < work+9216) :
    e i = a i := by
  have := ctx.frame
  have := ctx.input.top
  have := area.record
  have := area.workspace
  have := area.buffer
  have := area.workBuffer
  rw [outside i (by omega) (by omega) (by omega) (by omega) (by omega)
    (fun on => by have := area.last on; have := area.workLast on; omega)]
  exact keep i (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

private theorem romAfter {addr : Nat} {data : List Nat}
    (ctx : Compressed domain u m work)
    (area : Area domain o (Block.sp u) (u 10) work (u 11) (u 11+u 12))
    (outside : Loop.Outside u o z e) (below : addr+data.length ≤ Block.sp u-320)
    (rom : Link.Rodata domain addr data z) : Link.Rodata domain addr data e := by
  have := ctx.input.top
  have := ctx.frame
  have := area.record
  have := area.buffer
  exact ⟨rom.mapped,fun i hi => (outside (addr + i) (by omega) (by omega) (by omega)
    (by omega) (by omega) (fun on => by have := area.last on; omega)).trans (rom.bytes i hi)⟩

theorem Success.after {frame : Nat} (h : Success domain u m work prior t a base tail p tree)
    (ctx : Compressed domain u m work)
    (area : Area domain o (Block.sp u) (u 10) work (u 11) (u 11+u 12))
    (keep : Sequences.Retained u work a z) (outside : Loop.Outside u o z e)
    (state : u 10 = frame) (below : dataAddress+rodata.length ≤ Block.sp u-320)
    (rom : Link.Rodata domain dataAddress rodata m)
    (valid : seq.Valid) (updated : Loop.Entropy domain u work e seq) :
    Entropy domain frame work e tree seq := by
  have still := keptTable ctx area keep outside
  have held := fromHeader ctx h.outside keep
  have keepRom := romAfter ctx area outside below (held.rom ctx below rom)
  clear below
  have top : ∀ i, u 10 ≤ i → i < u 10+12 → e i = a i := fun i l r => still i (.inl ⟨l,r⟩)
  refine Entropy.ofCaller state ((read_same _ _ (fun i l r => top i l (by omega))).trans
    (h.context ctx).base) keepRom ?_
    updated.1 valid updated.2.2 updated.2.1
  have stored := h.table
  cases tree with
  | none =>
    simp only [Coded.Previous] at stored ⊢
    exact (read_same 4 (u 10+8) (fun i l r => top i (by omega) (by omega))).trans stored
  | some tree =>
    simp only [Coded.Previous] at stored ⊢
    exact stored.same top fun i l r => still i (.inr ⟨l,r⟩)
end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Header
