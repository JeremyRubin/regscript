import Zstd.Huffman.FseReadInput

/-! Visible state after returning from the weight reader. The nested
    reader and builder may overwrite 320 bytes below the current
    stack pointer. The block's callee saves are above all scratch. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block

open Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 200000

structure WeightKept (w t : Registers) (a : RAM) (v : Registers) (b : RAM) : Prop
    extends Fixed w v where
  keptRegs : ∀ i, volatile i = false → i ≠ 1 → i ≠ 26 → v i = t i
  link : v 1 = address (ZstdPC.block+98)
  out : v 26 = t 13
  limit : readLE b 8 (sp w+88) = t 14
  frame : readLE b 8 (sp w+80) = t 10
  outside : ∀ i, (i < sp w-320 ∨ sp w ≤ i) → (i < sp w+80 ∨ sp w+96 ≤ i) →
    (i < sp w+468 ∨ sp w+744 ≤ i) → b i = a i

structure WeightTable (w t : Registers) (a b : RAM) (table : Zstd.Table)
    (rest : ByteArray) : Prop where
  rows : Build.TableAt (sp w+472) b table
  depth : readLE b 4 (sp w+468) = table.log
  small : table.log ≤ 6
  short : rest.size < t 21
  cursor : readLE b 8 (sp w+728) = t 22+t 21-rest.size
  length : readLE b 8 (sp w+736) = rest.size
  tail : rest = (weightInput t a).extract (t 21-rest.size) (t 21)
  bytes : ∀ i, i < rest.size → (b (t 22+t 21-rest.size + i)).toNat = Zstd.byteAt rest i

structure WeightStream (t v : Registers) (rest : ByteArray) : Prop where
  data : v 10 = t 22+t 21-rest.size
  marker : v 11 = Zstd.byteAt rest (rest.size-1)
  before : v 13 = rest.size-1
  live : 0 < rest.size
  positive : 0 < v 11
  byte : v 11 < 256

def WeightReturn (domain : Nat → Prop) (w t : Registers) (a : RAM)
    (decoded : Option (Zstd.Table × ByteArray)) (s : Cpu) : Prop :=
  ∃ n v b, WeightKept w t a v b ∧
    match decoded with
    | none => Link.AtPC text domain s n (ZstdPC.block+502) v b
    | some (table,rest) =>
      WeightTable w t a b table rest ∧
      if rest.size = 0 ∨ Zstd.byteAt rest (rest.size-1) = 0 then
        Link.AtPC text domain s n (ZstdPC.block+502) v b
      else WeightStream t v rest ∧ Link.AtPC text domain s n (ZstdPC.block+106) v b

variable {domain : Nat → Prop} {w t r u v : Registers} {a b m : RAM}
  {table : Zstd.Table} {rest : ByteArray}

theorem WeightKept.keep (ready : WeightKept w t a v b) (same : Preserved v u) :
    WeightKept w t a u b :=
  ⟨ready.toFixed.keep same,fun i quiet link out => (same i quiet).trans
    (ready.keptRegs i quiet link out),(same 1 rfl).trans ready.link,
    (same 26 rfl).trans ready.out,ready.limit,ready.frame,ready.outside⟩

theorem WeightKept.above (ready : WeightKept w t a v b) (i : Nat) (hi : sp w+744 ≤ i) :
    b i = a i :=
  ready.outside i (by omega) (by omega) (.inr hi)

theorem WeightKept.saved (ready : WeightKept w t a v b) (scratch : Scratch w m a)
    (i : Nat) (lo : sp w+744 ≤ i) : b i = Block.saved w m i :=
  (ready.above i lo).trans (scratch i (.inr lo))

theorem WeightFseCall.keptAfter (call : WeightFseCall t r a) (fixed : Fixed w t)
    (same : Preserved r v)
    (hold : ∀ i, (i < sp w-320 ∨ sp w ≤ i) → (i < sp w+468 ∨ sp w+744 ≤ i) →
      b i = weightFseRAM t a i) :
    WeightKept w t a v b := by
  have frame := call.frame
  have limit := call.limit
  rw [fixed.stack] at frame limit
  refine ⟨(call.fixed fixed).keep same,?_,(same 1 rfl).trans call.link,
    (same 26 rfl).trans call.out,?_,?_,?_⟩
  · intro i quiet link out
    refine (same i quiet).trans (call.kept i ?_)
    simp [volatile] at quiet
    simp
    omega
  · exact (read_same _ _ (fun i lo hi => hold i (by omega) (by omega))).trans limit
  · exact (read_same _ _ (fun i lo hi => hold i (by omega) (by omega))).trans frame
  intro i stack spill area
  have := fixed.stack
  exact (hold i stack area).trans (weightFseRAM.outside i (by omega) (by omega))

theorem WeightKept.bytes (ready : WeightKept w t a v b)
    (above : sp w+744 ≤ t 22) (short : rest.size < t 21)
    (tail : rest = (weightInput t a).extract (t 21-rest.size) (t 21))
    (i : Nat) (inside : i < rest.size) :
    (b (t 22+t 21-rest.size + i)).toNat = Zstd.byteAt rest i := by
  have ix : t 21-rest.size + i < (weightInput t a).size := by rw [weightInput.size]; omega
  have val : Zstd.byteAt rest i = Zstd.byteAt (weightInput t a) (t 21-rest.size + i) := by
    conv => lhs; rw [tail]
    rw [Zstd.byteAt,Zstd.byteAt,getElem?_pos _ i
      (by rw [ByteArray.size_extract,weightInput.size]; omega),
      ByteArray.getElem_extract,getElem?_pos (weightInput t a) _ ix]
  rw [val,weightInput.byte _ _ _ ix,ready.above _ (by omega),
    show t 22 + (t 21-rest.size + i) = t 22+t 21-rest.size + i by omega]

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block
