import Zstd.Paged.Area
import Zstd.Paged.RouteCalls
import Zstd.Sequence.CopyMatchState
import Zstd.Huffman.IterRuns

/-! Observable sequence effects from distance selection through the
    match, before the remaining room and sequence count are updated. -/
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

structure Input (domain : Nat → Prop) (o : Output) (w : Registers) (m initial : RAM)
    (work lo hi : Nat) (p : Pending) (old : Zstd.Bytes) (step : ZstdBounds.Sequence) : Prop where
  regs : ∀ i, w i < 2^64
  area : Area domain o (w 2) (w 18) work lo hi
  history : o.History m initial (Zstd.memory old) old.size
  stored : p.Stored domain (w 2) (w 18) work lo hi m
  fits : step.literals ≤ p.count
  live : 0 < step.length
  bound : step.length ≤ 16384
  size : old.size+step.literals+step.length ≤ o.size
  ptr : w 8 = o.ptr
  available : w 24 = p.count
  literals : w 22 = step.literals
  length : w 21 = step.length
  distance : w 23 = step.distance
  page : w 20 = 4096
  width : w 25 = 64

def Changes (sp : Nat) (o : Output) (m a : RAM) :=
  ∀ i, (i < sp-112 ∨ sp ≤ i) → (i < sp+8 ∨ sp+16 ≤ i) →
    (i < sp+24 ∨ sp+40 ≤ i) → (i < sp+96 ∨ sp+188 ≤ i) →
    (i < o.ptr+8 ∨ o.ptr+12 ≤ i) → (i < o.ptr+24 ∨ o.ptr+160 ≤ i) →
    (i < o.base ∨ o.base+131072 ≤ i) →
    (o.last ≠ 0 → i < o.last ∨ o.last+o.lastBytes ≤ i) → a i = m i

def Written (o : Output) (m a : RAM) (pos : Nat) (step : ZstdBounds.Sequence) :=
  o.last ≠ 0 → ∀ i, i*2048 < o.size →
    readLE a 2 (o.last+2 * i) =
      Zstd.Native.record i (readLE m 2 (o.last+2 * i)) ⟨pos,step⟩

def run (o : Output) (p : Pending) (old : Zstd.Bytes) (step : ZstdBounds.Sequence) :
    Option (Zstd.Bytes × Pending) := do
  let (b,q) ← p.take step.literals
  let made ← Zstd.wireCopy (some o.slot) (old ++ b.data) step.distance step.length
  return (made,q)

def Effect (domain : Nat → Prop) (o : Output) (w : Registers) (m initial : RAM)
    (work lo hi : Nat) (p : Pending) (old : Zstd.Bytes) (step : ZstdBounds.Sequence)
    (back : Cpu) (pages : List Delivery) :=
  ∃ t a, Block.CopyMatch.Held w t ∧ Changes (w 2) o m a ∧
    match run o p old step with
    | none => ∃ k, Link.AtPC text domain back k (ZstdPC.block+502) t a
    | some (made,q) =>
      Resume domain back (ZstdPC.block+954) t a ∧ made.size = old.size+step.literals+step.length ∧
      q.Stored domain (w 2) (w 18) work lo hi a ∧
      o.History a initial (Zstd.memory made) made.size ∧
      o.stream (Zstd.memory old) old.size ++ pages = o.stream (Zstd.memory made) made.size ∧
      Written o m a old.size step

def Runs :=
  ∀ {domain o w m initial work lo hi p old step s k},
    Input domain o w m initial work lo hi p old step →
    Link.AtPC text domain s k (ZstdPC.block+1182) w m →
    ThroughPages domain o.visit o.arg (Effect domain o w m initial work lo hi p old step) s

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Route
