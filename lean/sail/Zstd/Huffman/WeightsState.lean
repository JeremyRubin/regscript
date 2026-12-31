import Zstd.Huffman.WeightsCode
import Zstd.Huffman.HistogramClear
import Zstd.Huffman.FseReadState

/-! The current and pending FSE states alternate after each suffix.
    Only the current weight has been written when the code discovers
    there are too few bits left for another state transition. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block.Weights

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 250000

def Valid (table : Zstd.Table) :=
  ∀ i, i < 2^table.log → ∃ e, table.entries[i]? = some e ∧ e.symbol < 12 ∧
    e.bits ≤ table.log ∧ e.base+2^e.bits ≤ 2^table.log

def source (t : Registers) (input : ByteArray) := t 22+t 21 - input.size

structure Layout (domain : Nat → Prop) (w t : Registers) (a : RAM)
    (input : ByteArray) (table : Zstd.Table) : Prop where
  block : Input domain w
  frame : readLE a 8 (sp w+80) = t 10
  limit : readLE a 8 (sp w+88) = t 14
  out : t 13 < 2^64
  work : t 20+5120 < 2^64
  above : w 2 ≤ w 11
  start : w 11 ≤ t 22
  stop : t 22+t 23 ≤ w 11+w 12
  enough : t 21 ≤ t 23
  size : t 21 < 128
  short : input.size < t 21
  bytes : ∀ i, i < input.size → (a (source t input + i)).toNat = Zstd.byteAt input i
  rows : Build.TableAt (sp w+472) a table
  depth : table.log ≤ 6
  valid : Valid table

def Live (i : Nat) := i ∉ [1,5,6,7,10,11,12,13,14,15,16,17,24,25,27,28,29,30,31]

structure Saved (w t u : Registers) : Prop extends Fixed w u where
  same : ∀ i, Live i → i ≠ 26 → u i = t i
  out : u 26 = t 13

structure Common (w t u : Registers) (input : ByteArray) (left second n : Nat) : Prop
    extends Saved w t u where
  data : u 10 = source t input
  remaining : u 5 = left
  secondIdx : u 16 = second
  index : u 11 = n
  limit : u 12 = 63
  table : u 13 = sp w+472
  dest : u 14 = sp w+212
  cap : u 15 = 254
  step : u 17 = 8

structure State (w t u : Registers) (input : ByteArray) (left first second n : Nat) : Prop
    extends Common w t u input left second n where
  current : u 6 = first

structure Read (w t u : Registers) (input : ByteArray) (left second n : Nat)
    (e : Zstd.Entry) : Prop extends Common w t u input left second n where
  base : u 6 = e.base
  width : u 7 = e.bits
  address : u 28 = sp w+212+n

structure Written (w : Registers) (a m : RAM) (done : List Nat) : Prop where
  data : ∀ i x, done[i]? = some x → (m (sp w+212 + i)).toNat = x
  outside : ∀ i, i < sp w+212 ∨ sp w+212+done.length ≤ i → m i = a i

structure Finished (domain : Nat → Prop) (w t u : Registers) (a b : RAM) (ws : List Nat) : Prop
    extends Saved w t u where
  frame : u 10 = t 10
  output : u 13 = t 13
  limit : u 14 = t 14
  count : u 11 = ws.length
  histogram : Histogram.Input domain u b ws
  cleared : ∀ x, x ≤ 11 → readLE b 4 (Histogram.slot u x) = 0
  outside : ∀ i, (i < sp w+212 ∨ sp w+212+ws.length ≤ i) →
    (i < sp w+472 ∨ sp w+520 ≤ i) → b i = a i

def Result (domain : Nat → Prop) (w t : Registers) (a : RAM) (s : Cpu)
    (result : Option (List Nat)) : Prop :=
  match result with
  | none => ∃ n v b, Saved w t v ∧ (∀ i, i < sp w+212 ∨ sp w+466 ≤ i → b i = a i) ∧
      Link.AtPC Verifier.text domain s n (ZstdPC.block+502) v b
  | some ws => ∃ n v b, Finished domain w t v a b ws ∧
      Link.AtPC Verifier.text domain s n (ZstdPC.block+309) v b

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block.Weights
