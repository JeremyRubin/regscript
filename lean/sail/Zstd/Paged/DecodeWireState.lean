import Zstd.Paged.Decode
import Zstd.Paged.DecodeWirePlan
import Zstd.Paged.LiteralPlainRun

/-! The loop invariant keeps the wire cursor and the logical prefix
    together with the concrete page history. The compressed callee
    determines how entropy state is represented between calls. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged.Decode

open Verifier
open WordEncoding (Byte)

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

abbrev Carry := RAM → Option Zstd.Huffman → Zstd.SeqState → Prop

def Keeps (w : Registers) (o : Output) (m a : RAM) :=
  ∀ i, (i < base w-112 ∨ base w+96 ≤ i) →
    (i < o.ptr+8 ∨ o.ptr+12 ≤ i) → (i < o.ptr+24 ∨ o.ptr+160 ≤ i) →
    (i < o.base ∨ o.base+131072 ≤ i) → a i = m i

def Stable (w : Registers) (o : Output) (aux : Carry) :=
  ∀ {m a tree state}, aux m tree state → Keeps w o m a → aux a tree state

structure Space (domain : Nat → Prop) (v w : Registers) (o : Output) (start : Nat)
    (input : ByteArray) : Prop where
  layout : o.Layout domain
  ptr : o.ptr = w 13
  size : o.size = v 14
  paged : o.start ≠ 0
  tape : v 2 ≤ o.start
  buffer : v 2 ≤ o.base
  last : o.last ≠ 0 → v 2 ≤ o.last
  visit : o.visit ≠ 0 → ∃ pc, o.visit = address pc
  room : 112 ≤ base w
  stack : Mapped domain 112 (base w-112)
  above : v 2 ≤ start
  inputSpan : Span domain start input.size
  apart : start + input.size ≤ o.base ∨ o.base+131072 ≤ start

structure Active (o : Output) (start : Nat) (input : ByteArray) (aux : Carry)
    (seed z : RAM) (c : Zstd.Cursor) (out : Zstd.Bytes) : Prop where
  offset : c.offset ≤ input.size
  size : out.size ≤ o.size
  history : o.History z seed (Zstd.memory out) out.size
  bytes : ∀ i, i < input.size → (z (start + i)).toNat = Zstd.byteAt input i
  entropy : aux z c.tree c.state

def one (o : Output) (input : ByteArray) (c : Zstd.Cursor) (out : Zstd.Bytes) :
    Option (Zstd.Decoded × Zstd.Bytes) := do
  let bound := limit o.size out.size
  let b ← Zstd.readBlock Zstd.wire true input c bound
  guard (ZstdBounds.block 16384 out.size bound b.trace).complete
  let made ← Zstd.render Zstd.wireCopy (some o.slot) b.literals out 0 b.steps
  return (b,made)

def WireEffect (o : Output) (start : Nat) (input : ByteArray) (aux : Carry)
    (seed z : RAM) (c : Zstd.Cursor) (out : Zstd.Bytes) : Effect :=
  fun a status pos ds => match one o input c out with
  | none => status = 0
  | some (b,made) =>
    status = 1 ∧ pos = made.size ∧ Active o start input aux seed a b.next made ∧
      o.stream (Zstd.memory out) out.size ++ ds = o.stream (Zstd.memory made) made.size ∧
      Marked o z a out.size [b.trace]

def RunsCompressed (domain : Nat → Prop) (v w : Registers) (o : Output) (start : Nat)
    (input : ByteArray) (aux : Carry) (seed a : RAM) :=
  ∀ {s k r z c out count}, Frame v w a z → Active o start input aux seed z c out →
    let data := start+c.offset
    let len := input.size-c.offset
    let x := readLE z 3 data
    let bound := limit (v 14) out.size
    Accepted x len count bound → kind x = 2 → Nested w r data len count x bound →
    Link.AtPC text domain s k ZstdPC.block r z →
    ThroughPages domain o.visit o.arg
      (NestedReturn domain v w r a x (WireEffect o start input aux seed z c out)) s

variable {domain : Nat → Prop} {s : Cpu} {m a z : RAM} {mode : Mode}
  {v w t u : Registers} {fuel pc : Nat} {body : List Byte}
variable {o : Output} {start count x : Nat} {input : ByteArray} {aux : Carry}
  {seed b : RAM} {c : Zstd.Cursor} {out made : Zstd.Bytes} {block : Zstd.Decoded}

theorem Active.position (active : Active o start input aux seed z c out)
    (space : Space domain v w o start input) : Position w z (v 14) out.size := by
  rw [← space.size]
  exact ⟨space.ptr ▸ active.history.stored.size,
    space.ptr ▸ active.history.atPos.position,active.size⟩

theorem Active.span (active : Active o start input aux seed z c out)
    (space : Space domain v w o start input) :
    Span domain (start+c.offset) (input.size-c.offset) := by
  have := active.offset
  have := space.inputSpan.ptr
  have := space.inputSpan.fits
  exact ⟨by omega,by omega,fun i lo hi => space.inputSpan.mapped i (by omega) (by omega)⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Decode
