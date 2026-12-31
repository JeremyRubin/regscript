import Zstd.Paged.Iter
import Zstd.Paged.RouteZero
import Zstd.Paged.DrainEffect
import Zstd.Paged.WireCursor
import Zstd.Sequence.Final

/-! At each head the reverse bitstream, pending literal descriptor
    and entropy history describe a single wire state. A visitor may
    receive completed pages before the next sequence is attempted. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged.Loop

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 700000


open Verifier Block

structure Space (domain : Nat → Prop) (u : Registers) (work : Nat)
    (o : Output) (initial : RAM) (pc : Nat) : Prop where
  region : Region domain u initial work
  area : Area domain o (sp u) (u 10) work (u 11) (u 11+u 12)
  ptr : u 13 = o.ptr
  link : u 1 = address pc

def Spills (u : Registers) (base z : RAM) :=
  ∀ i, sp u+744 ≤ i → i < u 2 → z i = Block.saved u base i

def Outside (u : Registers) (o : Output) (m z : RAM) :=
  ∀ i, (i < sp u-112 ∨ sp u+188 ≤ i) → (i < u 10+24 ∨ u 10+36 ≤ i) →
    (i < o.ptr+8 ∨ o.ptr+12 ≤ i) → (i < o.ptr+24 ∨ o.ptr+160 ≤ i) →
    (i < o.base ∨ o.base+131072 ≤ i) →
    (o.last ≠ 0 → i < o.last ∨ o.last+o.lastBytes ≤ i) → z i = m i

def Marked (o : Output) (m z : RAM) (pos left : Nat) (steps : List ZstdBounds.Sequence) :=
  o.last ≠ 0 → ∀ i, i*2048 < o.size →
    readLE z 2 (o.last+2 * i) =
      (Zstd.Native.locate pos left (fun _ => []) steps).foldl
        (Zstd.Native.record i) (readLE m 2 (o.last+2 * i))

def Entropy (domain : Nat → Prop) (u : Registers) (work : Nat)
    (m : RAM) (state : Zstd.SeqState) :=
  Tables.Prior u work m state ∧
    RecentAt domain m (u 10) state.recent.first state.recent.second state.recent.third ∧
    0 < state.recent.first

def Result (domain : Nat → Prop) (u : Registers) (work : Nat) (o : Output) (pc : Nat)
    (seed m : RAM) (out : Zstd.Bytes) (left : Nat)
    (decoded : Option (Zstd.Bytes × Zstd.SeqState × List ZstdBounds.Sequence))
    (s : Cpu) (pages : List Delivery) :=
  ∃ k r z, Preserved u r ∧ Link.AtPC text domain s k pc r z ∧ Outside u o m z ∧
    match decoded with
    | none => r 10 = 0
    | some (made,state,steps) => r 10 = 1 ∧ made.size ≤ o.size ∧
        o.History z seed (Zstd.memory made) made.size ∧ Entropy domain u work z state ∧
        o.stream (Zstd.memory out) out.size ++ pages = o.stream (Zstd.memory made) made.size ∧
        Marked o m z out.size left steps

def dest (count : Nat) := if count = 0 then ZstdPC.block+1480 else ZstdPC.block+958

structure Active (domain : Nat → Prop) (u : Registers) (work : Nat)
    (o : Output) (base seed m : RAM) (stream : Zstd.SeqStream) (p : Pending) (out : Zstd.Bytes)
    (room : Nat) (recent : Zstd.Recent) : Prop where
  spills : Spills u base m
  valid : stream.tables.Valid
  indices : stream.states.InRange stream.tables
  bounds : (Tables.project stream).Bounds
  size : stream.input.size ≤ 131072
  count : stream.count ≤ 131072
  positive : 0 < recent.first
  fit : p.count+room ≤ 16384
  cap : out.size+p.count+room ≤ o.size
  slots : Iter.Slots domain u work m (Tables.project stream) recent p.count
  flag : readLE m 1 (u 10+36) = 1
  stored : p.Stored domain (sp u) (u 10) work (u 11) (u 11+u 12) m
  history : o.History m seed (Zstd.memory out) out.size

def decode (o : Output) (stream : Zstd.SeqStream) (p : Pending)
    (out : Zstd.Bytes) (room : Nat) (recent : Zstd.Recent) :=
  cursorLoop o stream.input stream.tables stream.states stream.left p out room recent stream.count

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Loop
